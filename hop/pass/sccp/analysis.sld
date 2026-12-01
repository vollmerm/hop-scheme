(define-library (hop pass sccp analysis)
  ;;; The cons analysis of one SSA procedure: sparse conditional propagation
  ;;; of lattice values (see (hop pass sccp domain)) along executable edges.
  ;;; Direct calls and parameters read the interprocedural summaries, when
  ;;; there are any.
  (export analyze
          analysis?
          analysis-values
          analysis-visited
          analysis-edges
          analysis-iterations
          analysis-value
          edge-key
          reset-quote-cells!
          harvest-quote-cells!)
  (import (scheme base)
          (hop compat)
          (only (srfi 1) find fold iota last)
          (srfi 69)
          (hop match)
          (hop utils)
          (hop ir)
          (hop pass ssa)
          (hop pass sccp domain)
          (hop pass sccp interprocedural))
  (begin

;; Result of the analysis: the value of each name, and which blocks and edges
;; can execute. Edges are keyed by (from . to) block indices.
(define-record-type <analysis>
  (make-analysis values visited edges iterations)
  analysis?
  (values analysis-values)
  (visited analysis-visited)
  (edges analysis-edges)
  (iterations analysis-iterations))

(define (edge-key from to) (cons from to))

(define (ends-in-branch? instrs)
  (match (and (pair? instrs) (last instrs))
    (('if . _) #t)
    (_ #f)))

;; name, when given, is the procedure's label, for its interprocedural seeds.
(define (analyze ssa . maybe-name)
  (let* ((name (match maybe-name ((name) name) (() #f)))
         (blocks (ssa-proc-blocks ssa))
         (values (make-hash-table))
         (visited (make-slots (vector-length blocks) #f))
         (edges (make-hash-table))
         (use-sites (make-hash-table))
         (flow-list '())
         (ssa-list '())
         (iterations 0))
    (define (value-of operand)
      (cond
       ((symbol? operand) (hash-table-ref/default values operand bot))
       (else (literal-value operand))))
    (define (operand-name operand) (and (symbol? operand) operand))
    (define (update! var new)
      (let* ((old (hash-table-ref/default values var bot))
             (merged (join old new)))
        (unless (eq? old merged)
          (hash-table-set! values var merged)
          (set! ssa-list (append (hash-table-ref/default use-sites var '())
                                 ssa-list)))))
    (define (mark-edge! from to)
      (let ((key (edge-key from to)))
        (unless (hash-table-ref/default edges key #f)
          (hash-table-set! edges key #t)
          (set! flow-list (cons key flow-list)))))
    (define (executable? from to)
      (hash-table-ref/default edges (edge-key from to) #f))
    (define (eval-rhs rhs)
      (match rhs
        ((? symbol?) (value-of rhs))
        ((? literal-expr?) (const rhs))
        (('primop op . args)
         (eval-primop op (map value-of args) (map operand-name args)))
        (('global label)
         (hash-table-ref/default quote-cell-values label unknown))
        (('direct-call callee . _) (ipa-call-value callee))
        (('pi-field which x field)
         (eval-accessor-pi which (value-of x) field (value-of field)))
        (('pi kind x)
         (eval-pi kind (value-of x)))
        (_ unknown)))
    (define (visit-phi! b phi)
      (update! (phi-dst phi)
               (fold (lambda (pred arg acc)
                       (if (executable? pred b)
                           (join acc (value-of arg))
                           acc))
                     bot
                     (ssa-block-preds (vector-ref blocks b))
                     (vector->list (phi-args phi)))))
    (define (visit-instr! b instr)
      (set! iterations (+ iterations 1))
      (match instr
        (('assign dst rhs) (update! dst (eval-rhs rhs)))
        (('if test _ _)
         (let ((v (value-of test))
               (succs (ssa-block-succs (vector-ref blocks b))))
           (match-let (((then-block else-block) succs))
             (cond
              ((bot? v) #f)
              ((truthy? v) (mark-edge! b then-block))
              (else (mark-edge! b else-block))))
           (when (eq? v unknown)
             (for-each (lambda (s) (mark-edge! b s)) succs))))
        (_ #f)))
    (define (visit-item! b item)
      (if (phi? item) (visit-phi! b item) (visit-instr! b item)))
    (define (visit-block! b)
      (let* ((block (vector-ref blocks b))
             (instrs (ssa-block-instrs block)))
        (vector-set! visited b #t)
        (for-each (lambda (phi) (visit-phi! b phi)) (ssa-block-phis block))
        (for-each (lambda (instr) (visit-instr! b instr)) instrs)
        (unless (ends-in-branch? instrs)
          (for-each (lambda (s) (mark-edge! b s)) (ssa-block-succs block)))))
    (define (note-use! var site)
      (when (symbol? var)
        (hash-table-update!/default use-sites var (lambda (l) (cons site l)) '())))
    (for-each-index
     (lambda (b block)
       (for-each (lambda (phi)
                   (let ((site (cons b phi)))
                     (for-each (lambda (arg) (note-use! arg site))
                               (vector->list (phi-args phi)))))
                 (ssa-block-phis block))
       (for-each (lambda (instr)
                   (let ((site (cons b instr)))
                     (for-each (lambda (var) (note-use! var site))
                               (instr-uses instr))))
                 (ssa-block-instrs block)))
     blocks)
    (let ((seed (ipa-parameter-seeds name))
          (params (ssa-proc-param-names ssa)))
      (for-each (lambda (param i)
                  (hash-table-set! values param
                                   (if (and seed (< i (vector-length seed)))
                                       (vector-ref seed i)
                                       unknown)))
                params
                (iota (length params))))
    (visit-block! 0)
    ;; Flow edges first; then SSA use sites, each a (block . phi-or-instr).
    (let loop ()
      (match flow-list
        (((_ . to) . rest)
         (set! flow-list rest)
         (if (vector-ref visited to)
             (for-each (lambda (phi) (visit-phi! to phi))
                       (ssa-block-phis (vector-ref blocks to)))
             (visit-block! to))
         (loop))
        (()
         (match ssa-list
           (((b . item) . rest)
            (set! ssa-list rest)
            (when (vector-ref visited b)
              (visit-item! b item))
            (loop))
           (() #f)))))
    ;; An executed branch with no live edge (its test never got a value) keeps
    ;; both edges rather than leaving the block without successors.
    (for-each-index
     (lambda (b block)
       (when (and (vector-ref visited b)
                  (pair? (ssa-block-succs block))
                  (not (find (lambda (s) (executable? b s)) (ssa-block-succs block))))
         (for-each (lambda (s) (mark-edge! b s)) (ssa-block-succs block))))
     blocks)
    (make-analysis values visited edges iterations)))

;; Records what the entry code stored in each hoisted quote cell, without
;; component names (they belong to the entry procedure). The values of all
;; stores to one cell in this analysis are joined, so a cell written on several
;; paths is described soundly; a later pass replaces the recorded value (it may
;; be more precise once the interprocedural values have settled).
(define (harvest-quote-cells! analysis blocks)
  (let ((stored (make-hash-table)))
    (for-each-index
     (lambda (b block)
       (when (vector-ref (analysis-visited analysis) b)
         (for-each
          (lambda (instr)
            (match instr
              (('set-global! (? quote-cell? cell) operand)
               (let ((v (analysis-value analysis operand)))
                 (hash-table-update!/default
                  stored cell
                  (lambda (old) (join old (strip-names (if (bot? v) unknown v))))
                  bot)))
              (_ #f)))
          (ssa-block-instrs block))))
     blocks)
    (hash-table-walk
     stored
     (lambda (cell new)
       (unless (eq? new (hash-table-ref/default quote-cell-values cell #f))
         (hash-table-set! quote-cell-values cell new)
         (ipa-note-change!))))))

(define (ssa-proc-param-names ssa)
  (params-names (ssa-proc-params ssa)))

;; The value of an operand: a name's analysis value (bot when never computed),
;; or the constant of a literal.
(define (analysis-value analysis operand)
  (if (symbol? operand)
      (hash-table-ref/default (analysis-values analysis) operand bot)
      (literal-value operand)))

;; Values the pass has learned for hoisted quote cells (hop_q_...), which are
;; written once, by the program's entry code, before any procedure runs. Cleared
;; when a new entry procedure is processed.
(define quote-cell-values (make-hash-table))
(define (reset-quote-cells!) (set! quote-cell-values (make-hash-table)))
(define (quote-cell? label)
  (and (symbol? label)
       (let ((name (symbol->string label)))
         (and (> (string-length name) 6)
              (string=? (substring name 0 6) "hop_q_")))))

)) ; end define-library
