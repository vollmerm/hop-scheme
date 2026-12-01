(define-library (hop pass sccp)
  ;;; Pass 5.5: the cons analysis, sparse conditional propagation over SSA
  ;;;
  ;;; Wegman-Zadeck propagation over the SSA form of one procedure (see
  ;;; (hop pass ssa)), or over all the procedures of a unit with sccp-program.
  ;;; The lattice (see "Lattice" below) describes constants, proper lists, and
  ;;; pairs whose car and cdr are described in turn, to a depth bound k.
  ;;;
  ;;; Values flow along executable edges only, so a branch on a known value
  ;;; makes the other arm dead and keeps its values out of joins.
  ;;;
  ;;; Before the analysis, refinement nodes record what is known about a
  ;;; variable x at a point in the program:
  ;;;
  ;;;   (pi kind x)           at the head of an arm of (if (pair? x) ...) or
  ;;;                         (if (null? x) ...); kind is pair or non-pair,
  ;;;                         null or non-null. On a list, non-pair gives '()
  ;;;                         and non-null gives a list pair. Only arms with a
  ;;;                         single predecessor get one, so the refinement is
  ;;;                         not lost to a join.
  ;;;   (pi-field which x a)  after (assign a (primop car x)) succeeds (or the
  ;;;                         cdr equivalent, with which = cdr): x is a pair
  ;;;                         whose car is a. A repeated accessor of x becomes
  ;;;                         a copy of a.
  ;;;
  ;;; Each one binds a fresh name for x, and the uses of x it dominates read
  ;;; that name. After the analysis they become plain copies of x.
  ;;;
  ;;; The rewrite replaces constant definitions with literals, makes car/cdr of
  ;;; a known pair unsafe or a copy of a known component, turns decided
  ;;; branches into jumps, drops dead edges and blocks, and removes definitions
  ;;; nobody reads. Scalar replacement can then split a loop-carried pair into
  ;;; its fields.
  ;;;
  ;;; The pass is split into (hop pass sccp domain), the lattice;
  ;;; (hop pass sccp refinement), threading and pi nodes;
  ;;; (hop pass sccp interprocedural), the summaries sccp-program solves for;
  ;;; (hop pass sccp analysis), the propagation itself; and
  ;;; (hop pass sccp transforms), the rewrite and cleanups. This library runs
  ;;; them in order.
  (export sccp-cfg
          sccp-ssa
          sccp-program
          set-shape-depth!
          set-remove-dead-allocation!
          set-scalar-replacement!
          set-sccp-stats!
          analyze            ; exported for the unit tests
          scalar-replace!    ; exported for the unit tests
          value-table-size
          control-cfg
          control-ssa)
  (import (scheme base)
          (hop compat)
          (only (srfi 1) filter filter-map)
          (scheme time)
          (scheme write)
          (srfi 69)
          (hop match)
          (hop utils)
          (hop pass cfg)
          (hop ir)
          (hop pass ssa)
          (hop pass sccp domain)
          (hop pass sccp refinement)
          (hop pass sccp interprocedural)
          (hop pass sccp analysis)
          (hop pass sccp transforms))
  (begin

;; Split pairs carried by phis into their fields (see scalar-replace!).
(define scalar-replacement #f)
(define (set-scalar-replacement! flag) (set! scalar-replacement flag))

;; Delete cons cells nobody reads, in every procedure.
(define remove-dead-allocation #f)
(define (set-remove-dead-allocation! flag) (set! remove-dead-allocation flag))

;; Optimizes an SSA procedure (with pi nodes inserted and removed inside).
;; remove-allocation? also deletes unread cons cells.
;; entry? marks the program's entry procedure: what it stores in hoisted quote
;; cells is recorded for the procedures processed after it.
(define (sccp-ssa ssa . options)
  (match-let (((remove-allocation? entry? . _) (append options '(#f #f))))
    (run-sccp ssa (or remove-allocation? remove-dead-allocation) entry? #f #f)))

;; name: the procedure's label when its parameters have interprocedural seeds;
;; pis-done?: insert-pis! and the quote cells were handled by sccp-program.
(define (run-sccp ssa remove-allocation? entry? name pis-done?)
  (let* ((ssa (if pis-done? ssa (thread-constant-branches-ssa ssa)))
         (blocks (ssa-proc-blocks ssa)))
    (unless pis-done? (insert-pis! blocks #t))
    (when (and entry? (not pis-done?))
      (reset-quote-cells!)
      (harvest-quote-cells! (analyze ssa) blocks))
    (let* ((start (current-jiffy))
           (ops-before (and sccp-stats? (count-ops blocks)))
           (analysis (analyze ssa name)))
      (for-each-index
       (lambda (b block)
         (set-ssa-block-instrs!
          block
          (map (lambda (instr) (rewrite-instr analysis instr))
               (ssa-block-instrs block))))
       blocks)
      (materialize-constant-phis! analysis blocks)
      (let ((pruned (prune-dead-code! analysis blocks)))
        (propagate-copies! pruned)
        (when (and scalar-replacement remove-allocation?)
          (remove-dead-definitions! pruned remove-allocation?)
          (scalar-replace! analysis pruned)
          (propagate-copies! pruned))
        (remove-dead-definitions! pruned remove-allocation?)
        (when sccp-stats?
          (report-stats name analysis ops-before (count-ops pruned)
                        (- (current-jiffy) start)))
        (make-ssa-proc (ssa-proc-params ssa) pruned)))))

;;; --- Static statistics (HOP_SSA_STATS=1) ---
;;;
;;; One line per analyzed procedure on stderr: analysis iterations, how the
;;; analysis values of its SSA names split (unknown / constant / pair of unknown
;;; contents / structured cons), the number of each shape-related operation
;;; before and after the rewrite (before:after), analysis plus rewrite time in
;;; microseconds, and the size of the interned value table so far.

(define sccp-stats? #f)
(define (set-sccp-stats! flag) (set! sccp-stats? flag))

(define stat-ops '(car cdr cons pair? null?))

;; counts for car, cdr, cons, pair?, null? (unsafe accessors count as car/cdr)
(define (count-ops blocks)
  (define (instr-op instr)
    (match (instr-rhs instr)
      (('primop op . _) (or (accessor-kind op) op))
      (_ #f)))
  (let ((ops (append-map (lambda (block) (filter-map instr-op (ssa-block-instrs block)))
                         (vector->list blocks))))
    (map (lambda (op) (length (filter (lambda (o) (eq? o op)) ops)))
         stat-ops)))

(define (report-stats name analysis before after jiffies)
  (let ((unknowns 0) (consts 0) (pairs 0) (structs 0))
    (hash-table-walk
     (analysis-values analysis)
     (lambda (var v)
       (cond ((eq? v unknown) (set! unknowns (+ unknowns 1)))
             ((const? v) (set! consts (+ consts 1)))
             ((eq? v pair-value) (set! pairs (+ pairs 1)))
             ((cons? v) (set! structs (+ structs 1))))))
    (let ((out (current-error-port)))
      (display "hop-ssa-stats" out)
      (display " proc=" out) (display (or name "-") out)
      (display " iters=" out) (display (analysis-iterations analysis) out)
      (display " unknown=" out) (display unknowns out)
      (display " const=" out) (display consts out)
      (display " pair=" out) (display pairs out)
      (display " struct=" out) (display structs out)
      (for-each (lambda (op b a)
                  (display " " out) (display op out) (display "=" out)
                  (display b out) (display ":" out) (display a out))
                stat-ops before after)
      (display " us=" out)
      (display (quotient (* jiffies 1000000) (jiffies-per-second)) out)
      (display " values=" out) (display (value-table-size) out)
      (newline out))))

;; Optimizes a whole unit at once. specs: a list of (name params cfg) for the
;; non-entry procedures; closed: (name . parameter-count) of those whose every
;; reference is a direct call. Returns the entry CFG and the other CFGs in the
;; order of specs.
(define (sccp-program entry-cfg specs closed)
  (define (collect! name ssa analysis)
    (ipa-collect! name (ssa-proc-blocks ssa) (analysis-visited analysis)
                  (lambda (operand) (analysis-value analysis operand))))
  (let* ((entry-ssa (thread-constant-branches-ssa (check-ssa (cfg->ssa '() entry-cfg))))
         (ssas (map (match-lambda
                      ((_ params cfg)
                       (thread-constant-branches-ssa (check-ssa (cfg->ssa params cfg)))))
                    specs))
         (names (map (match-lambda ((name _ _) name)) specs)))
    (ipa-reset! closed names)
    (for-each (lambda (ssa) (insert-pis! (ssa-proc-blocks ssa) #t)) (cons entry-ssa ssas))
    (reset-quote-cells!)
    ;; the quote cells are written first and do not depend on any call result
    (harvest-quote-cells! (analyze entry-ssa) (ssa-proc-blocks entry-ssa))
    (ipa-solve!
     (lambda ()
       (let ((analysis (analyze entry-ssa)))
         (harvest-quote-cells! analysis (ssa-proc-blocks entry-ssa))
         (collect! #f entry-ssa analysis))
       (for-each (lambda (name ssa) (collect! name ssa (analyze ssa name)))
                 names ssas)))
    (let* ((entry-out (run-sccp entry-ssa remove-dead-allocation #f #f #t))
           (outs (map (lambda (name ssa)
                        (run-sccp ssa remove-dead-allocation #f name #t))
                      names ssas)))
      (ipa-clear!)
      (values (ssa->cfg (check-ssa entry-out))
              (map (lambda (out) (ssa->cfg (check-ssa out))) outs)))))

(define (sccp-cfg params cfg . maybe-entry?)
  (let ((entry? (match maybe-entry? ((entry?) entry?) (() #f))))
    (ssa->cfg (check-ssa (sccp-ssa (check-ssa (cfg->ssa params cfg)) #f entry?)))))

;; The control for measurements: the same SSA round trip and cleanup (pi nodes,
;; copy propagation, dead definition removal) with the analysis switched off,
;; so nothing is learned about values and no branch or block is removed.
(define (control-ssa ssa)
  (let ((blocks (ssa-proc-blocks ssa)))
    (insert-pis! blocks #f)
    (for-each-index
     (lambda (b block)
       (set-ssa-block-instrs!
        block
        (map (lambda (instr)
               (match instr
                 (('assign dst (= refinement-subject (? symbol? subject)))
                  `(assign ,dst ,subject))
                 (_ instr)))
             (ssa-block-instrs block))))
     blocks)
    (propagate-copies! blocks)
    (remove-dead-definitions! blocks #f)
    ssa))

(define (control-cfg params cfg)
  (ssa->cfg (check-ssa (control-ssa (check-ssa (cfg->ssa params cfg))))))

))
