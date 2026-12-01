(define-library (hop pass sccp transforms)
  ;;; Rewriting an SSA procedure with what the cons analysis learned, and the
  ;;; cleanups after it: constant phis, dead code and definitions, copies, and
  ;;; scalar replacement of loop-carried pairs.
  (export rewrite-instr
          materialize-constant-phis!
          prune-dead-code!
          propagate-copies!
          remove-dead-definitions!
          scalar-replace!)
  (import (scheme base)
          (hop compat)
          (only (srfi 1) any drop-right filter fold fold-right last map-in-order)
          (srfi 69)
          (hop match)
          (hop utils)
          (hop ir)
          (hop pass ssa)
          (hop pass sccp domain)
          (hop pass sccp analysis)
          (only (hop pass sccp refinement) refinement-subject))
  (begin

;;; --- Rewriting ---


(define (rewrite-instr analysis instr)
  (define (value-of var) (analysis-value analysis var))
  (define (foldable-rhs? rhs)
    (match rhs
      ((? symbol?) #t)
      (('primop op . _) (and (memq op foldable-primops) #t))
      (_ #f)))
  ;; For a car or cdr of a known pair: a copy of the component's name when
  ;; the analysis knows one, else the unchecked accessor. #f otherwise.
  (define (known-pair-read rhs)
    (match (accessor-read rhs)
      ((which . x)
       (and (cons? (value-of x))
            (let-values (((value name) (component (value-of x) which)))
              (or name `(primop ,(unsafe-accessor which) ,x)))))
      (#f #f)))
  (match instr
    (('assign dst rhs)
     (cond
      ((refinement-subject rhs)
       => (lambda (subject) `(assign ,dst ,subject)))
      ((literal-expr? rhs) instr)
      ((and (const? (value-of dst)) (foldable-rhs? rhs))
       `(assign ,dst ,(const-value (value-of dst))))
      ((known-pair-read rhs)
       => (lambda (new-rhs) `(assign ,dst ,new-rhs)))
      (else instr)))
    (_ instr)))

;; Drops blocks that cannot execute and edges that are never taken, keeping the
;; layout order of the rest, and turns decided branches into jumps.
(define (prune-dead-code! analysis blocks)
  (let* ((count (vector-length blocks))
         (new-index (make-slots count #f))
         (kept '()))
    (define (live-edge? from to)
      (and (vector-ref (analysis-visited analysis) from)
           (hash-table-ref/default (analysis-edges analysis)
                                   (edge-key from to) #f)))
    (for-each-index
     (lambda (b block)
       (when (vector-ref (analysis-visited analysis) b)
         (vector-set! new-index b (length kept))
         (set! kept (cons b kept))))
     blocks)
    (set! kept (reverse kept))
    (for-each
     (lambda (b)
       (let* ((block (vector-ref blocks b))
              (old-succs (ssa-block-succs block))
              (live-succs (filter (lambda (s) (live-edge? b s)) old-succs))
              (instrs (ssa-block-instrs block)))
         ;; a branch with one live arm becomes a jump to it
         (match (list (and (pair? instrs) (last instrs)) live-succs old-succs)
           ((('if _ then-label else-label) (live) (then-block _))
            (set-ssa-block-instrs!
             block
             (append (drop-right instrs 1)
                     (list `(goto ,(if (eqv? live then-block) then-label else-label))))))
           (_ #f))
         (let ((old-preds (ssa-block-preds block)))
           (for-each
            (lambda (phi)
              (let ((filtered
                     (fold-right (lambda (p arg acc)
                                   (if (live-edge? p b) (cons arg acc) acc))
                                 '()
                                 old-preds
                                 (vector->list (phi-args phi)))))
                (set-ssa-block-phis!
                 block
                 (map (lambda (p)
                        (if (eq? p phi)
                            (make-phi (phi-dst p) (phi-var p) (list->vector filtered))
                            p))
                      (ssa-block-phis block)))))
            (ssa-block-phis block))
           (set-ssa-block-preds!
            block
            (map (lambda (p) (vector-ref new-index p))
                 (filter (lambda (p) (live-edge? p b)) old-preds))))
         (set-ssa-block-succs!
          block
          (map (lambda (s) (vector-ref new-index s)) live-succs))))
     kept)
    (list->vector (map (lambda (b) (vector-ref blocks b)) kept))))

;;; --- Dead definitions ---

(define pure-primops
  '(+ - * = < > eq? null? pair? symbol? vector? unsafe-car unsafe-cdr))

;; Primops whose result the analysis can compute, so that a definition it finds
;; constant may be replaced by the literal.
(define foldable-primops
  '(+ - * = < > eq? null? pair? symbol? car cdr unsafe-car unsafe-cdr))

(define (removable-rhs? rhs remove-allocation?)
  (match rhs
    ((? symbol?) #t)
    ((? literal-expr?) #t)
    (((or 'pi 'pi-field 'global 'closure-env-ref 'unbox) . _) #t)
    (('primop op . _)
     (or (and (memq op pure-primops) #t)
         (and remove-allocation? (eq? op 'cons))))
    (_ #f)))

(define (remove-dead-definitions! blocks remove-allocation?)
  ;; Mark what essential instructions need, through phis as well, so that
  ;; loop-carried values nobody reads (cycles of phis) die too.
  (let ((live (make-hash-table))
        (phi-of (make-hash-table))
        (instr-of (make-hash-table))
        (work '()))
    (define (removable? instr)
      (match instr
        (('assign _ rhs) (removable-rhs? rhs remove-allocation?))
        (_ #f)))
    (define (mark! var)
      (when (and (symbol? var) (not (hash-table-exists? live var)))
        (hash-table-set! live var #t)
        (set! work (cons var work))))
    (for-each-index
     (lambda (b block)
       (for-each (lambda (phi) (hash-table-set! phi-of (phi-dst phi) phi))
                 (ssa-block-phis block))
       (for-each (lambda (instr)
                   (if (removable? instr)
                       (hash-table-set! instr-of (instr-def instr) instr)
                       (for-each mark! (instr-uses instr))))
                 (ssa-block-instrs block)))
     blocks)
    (let loop ()
      (match work
        (() #f)
        ((var . rest)
         (set! work rest)
         (cond
          ((hash-table-ref/default phi-of var #f)
           => (lambda (phi) (for-each mark! (vector->list (phi-args phi)))))
          ((hash-table-ref/default instr-of var #f)
           => (lambda (instr) (for-each mark! (instr-uses instr)))))
         (loop))))
    (for-each-index
     (lambda (b block)
       (set-ssa-block-phis!
        block
        (filter (lambda (phi) (hash-table-exists? live (phi-dst phi)))
                (ssa-block-phis block)))
       (set-ssa-block-instrs!
        block
        (filter (lambda (instr)
                  (not (and (removable? instr)
                            (not (hash-table-exists? live (instr-def instr))))))
                (ssa-block-instrs block))))
     blocks)))

;;; --- Copy propagation ---

;; Replaces every read of x in (assign x y) by y. SSA makes this valid
;; everywhere; the copies themselves are left for dead definition removal.
(define (propagate-copies! blocks)
  (let ((source (make-hash-table)))
    (define (resolve var)
      (let ((next (hash-table-ref/default source var #f)))
        (if next (resolve next) var)))
    (for-each-index
     (lambda (b block)
       (for-each (lambda (instr)
                   (match instr
                     (('assign dst (? symbol? from)) (hash-table-set! source dst from))
                     (_ #f)))
                 (ssa-block-instrs block)))
     blocks)
    (for-each-index
     (lambda (b block)
       (for-each (lambda (phi)
                   (let ((args (phi-args phi)))
                     (for-each-index
                      (lambda (slot arg)
                        (when (symbol? arg) (vector-set! args slot (resolve arg))))
                      args)))
                 (ssa-block-phis block))
       (set-ssa-block-instrs!
        block
        (map (lambda (instr) (map-instr-uses resolve instr))
             (ssa-block-instrs block))))
     blocks)))


;; Phis whose value is a known constant become assignments at the block head.
(define (materialize-constant-phis! analysis blocks)
  (for-each-index
   (lambda (b block)
     (let ((constant-phis
            (filter (lambda (phi)
                      (const? (analysis-value analysis (phi-dst phi))))
                    (ssa-block-phis block))))
       (unless (null? constant-phis)
         (set-ssa-block-phis!
          block
          (filter (lambda (phi) (not (memq phi constant-phis)))
                  (ssa-block-phis block)))
         (set-ssa-block-instrs!
          block
          (append
           (map (lambda (phi)
                  `(assign ,(phi-dst phi)
                           ,(const-value (analysis-value analysis (phi-dst phi)))))
                constant-phis)
           (ssa-block-instrs block))))))
   blocks))

;;; --- Scalar replacement of pairs carried by phis ---
;;;
;;; A phi p whose value is a known cons (a loop-carried record) is split into
;;; one phi per field, a tree of phis for nested conses. A field the analysis
;;; knows to be a constant becomes that literal. Each incoming pair
;;; contributes its operands when it is a cons instruction, and otherwise a
;;; pair of loads (unsafe-car/cdr) at the end of the predecessor; pairs are
;;; immutable, so the loads may run early. Reads of p become copies of the
;;; field phis. Uses of p as a whole get one fresh cons chain, built at the
;;; nearest block that dominates all of them, and only when that block is
;;; outside the loops of p's block; otherwise nothing changes. One chain for
;;; all whole uses keeps eq? on them as before. Nothing is done when a
;;; component pair would be used as a whole, or in a procedure with
;;; irreducible loops.


(define sroa-count 0)
(define (fresh-sroa-name)
  (set! sroa-count (+ sroa-count 1))
  (string->symbol (string-append "sr." (number->string sroa-count) "~1")))

(define (append-before-terminator! block instr)
  (let ((instrs (ssa-block-instrs block)))
    (set-ssa-block-instrs!
     block
     (if (and (pair? instrs) (terminator? (last instrs)))
         (append (drop-right instrs 1) (list instr (last instrs)))
         (append instrs (list instr))))))

(define (dominates? idom a b)
  (let walk ((x b))
    (cond ((not x) #f) ((= x a) #t) ((= x 0) #f) (else (walk (vector-ref idom x))))))

;; Number of natural loops containing each block, or #f when removing the back
;; edges leaves a cycle (an irreducible loop).
(define (loop-depths blocks idom)
  (let* ((n (vector-length blocks))
         (depth (make-slots n 0))
         (headers (make-hash-table))
         (color (make-slots n 0)))
    (define (back-edge? a b) (dominates? idom b a))
    (define (cyclic? x)
      (vector-set! color x 1)
      (let ((found (any (lambda (y)
                          (and (not (back-edge? x y))
                               (or (= (vector-ref color y) 1)
                                   (and (= (vector-ref color y) 0) (cyclic? y)))))
                        (ssa-block-succs (vector-ref blocks x)))))
        (vector-set! color x 2)
        found))
    ;; The blocks of the natural loop with header h, as a table.
    (define (loop-body h)
      (let ((body (make-hash-table)))
        (hash-table-set! body h #t)
        (let walk ((stack (hash-table-ref headers h)))
          (match stack
            (() body)
            ((x . rest)
             (if (hash-table-exists? body x)
                 (walk rest)
                 (begin
                   (hash-table-set! body x #t)
                   (walk (append (ssa-block-preds (vector-ref blocks x)) rest)))))))))
    (for-each-index
     (lambda (a block)
       (for-each (lambda (b)
                   (when (back-edge? a b)
                     (hash-table-update!/default headers b (lambda (l) (cons a l)) '())))
                 (ssa-block-succs block)))
     blocks)
    (and (not (cyclic? 0))
         (begin
           (for-each
            (lambda (h)
              (for-each (lambda (x) (vector-set! depth x (+ 1 (vector-ref depth x))))
                        (hash-table-keys (loop-body h))))
            (hash-table-keys headers))
           depth))))

(define (scalar-replace! analysis blocks)
  (let* ((idom (immediate-dominators blocks))
         (depth (loop-depths blocks idom))
         (dom-depth (make-slots (vector-length blocks) #f))
         (defs (make-hash-table))       ; name -> its right-hand side
         (phi-defs (make-hash-table))   ; name -> (phi . block index)
         (fields (make-hash-table equal?))
         (loads (make-hash-table equal?)))
    (define (value-of name) (analysis-value analysis name))
    (define (dom-depth-of x)
      (or (vector-ref dom-depth x)
          (let ((d (if (= x 0) 0 (+ 1 (dom-depth-of (vector-ref idom x))))))
            (vector-set! dom-depth x d)
            d)))
    (define (common-dominator a b)
      (cond ((= a b) a)
            ((> (dom-depth-of a) (dom-depth-of b)) (common-dominator (vector-ref idom a) b))
            (else (common-dominator a (vector-ref idom b)))))
    (define (refresh-defs!)
      (set! defs (make-hash-table))
      (set! phi-defs (make-hash-table))
      (for-each-index
       (lambda (b block)
         (for-each (lambda (phi) (hash-table-set! phi-defs (phi-dst phi) (cons phi b)))
                   (ssa-block-phis block))
         (for-each (lambda (instr)
                     (match instr
                       (('assign dst rhs) (hash-table-set! defs dst rhs))
                       (_ #f)))
                   (ssa-block-instrs block)))
       blocks))
    ;; (car-operand . cdr-operand) when name is defined by a cons, else #f
    (define (operands-of name)
      (match (and (symbol? name) (hash-table-ref/default defs name #f))
        (('primop 'cons a d) (cons a d))
        (_ #f)))
    ;; Does a cons instruction feed name, possibly through phis?
    (define (web-has-fresh? name)
      (let ((seen (make-hash-table)))
        (let visit ((x name))
          (and (symbol? x)
               (not (hash-table-exists? seen x))
               (begin
                 (hash-table-set! seen x #t)
                 (or (and (operands-of x) #t)
                     (match (hash-table-ref/default phi-defs x #f)
                       ((phi . _) (any visit (vector->list (phi-args phi))))
                       (#f #f))))))))
    ;; car or cdr when instr reads that field of base, else #f
    (define (read-of instr base)
      (match (accessor-read (instr-rhs instr))
        ((which . x) (and (eq? x base) which))
        (#f #f)))
    (define (component-value value which)
      (if (eq? which 'car) (cons-car value) (cons-cdr value)))
    ;; Reads of name as (dst base which), a base before its readers, and the
    ;; blocks of its whole uses; #f when a component pair (a read of a cons
    ;; valued field) is used as a whole.
    (define (classify name value)
      (let ((reads '()) (escapes '()))
        (for-each-index
         (lambda (b block)
           (for-each
            (lambda (phi)
              (for-each-phi-arg
               (lambda (slot arg pred)
                 (when (eq? arg name) (set! escapes (cons pred escapes))))
               block phi))
            (ssa-block-phis block))
           (for-each
            (lambda (instr)
              (when (memq name (instr-uses instr))
                (let ((which (read-of instr name)))
                  (if which
                      (set! reads (cons (list (instr-def instr) name which) reads))
                      (set! escapes (cons b escapes))))))
            (ssa-block-instrs block)))
         blocks)
        (let loop ((rs (reverse reads)) (nested '()))
          (match rs
            (() (cons (append (reverse reads) nested) escapes))
            (((dst _ which) . rest)
             (let ((child (component-value value which)))
               (if (cons? child)
                   (match (classify dst child)
                     ((child-reads) (loop rest (append nested child-reads)))
                     (_ #f))
                   (loop rest nested))))))))
    ;; The name holding the field at path (a list of car/cdr) of the pair name.
    ;; where: block index at whose end loads may be placed.
    (define (field name path where)
      (match path
        (() name)
        ((step . deeper)
         (cond
          ((not (symbol? name)) (raise 'scalar-replacement-abort))
          ((operands-of name)
           => (match-lambda
                ((a . d) (field (if (eq? step 'car) a d) deeper where))))
          ((hash-table-ref/default phi-defs name #f)
           => (match-lambda
                ((phi . block-index) (phi-field name path phi block-index))))
          (else (load-field name path where))))))
    ;; The field at path of the pair phi defines, as a new phi of the fields
    ;; at path of its arguments.
    (define (phi-field name path phi block-index)
      (let ((key (cons name path)))
        (or (hash-table-ref/default fields key #f)
            (let ((dst (fresh-sroa-name)))
              (hash-table-set! fields key dst)
              (let* ((block (vector-ref blocks block-index))
                     ;; in predecessor order, so fresh names do not depend on
                     ;; the order the host's map happens to use
                     (args (map-in-order (lambda (arg pred) (field arg path pred))
                                         (vector->list (phi-args phi))
                                         (ssa-block-preds block))))
                (set-ssa-block-phis!
                 block
                 (append (ssa-block-phis block)
                         (list (make-phi dst dst (list->vector args))))))
              dst))))
    ;; The field at path of the pair name, loaded at the end of block where.
    (define (load-field name path where)
      (let ((key (list name path where)))
        (or (hash-table-ref/default loads key #f)
            (let ((result
                   (let chain ((from name) (steps path))
                     (match steps
                       (() from)
                       ((step . more)
                        (let ((t (fresh-sroa-name)))
                          (append-before-terminator!
                           (vector-ref blocks where)
                           `(assign ,t (primop ,(unsafe-accessor step) ,from)))
                          (chain t more)))))))
              (hash-table-set! loads key result)
              result))))
    ;; The leaf at path: its literal when the analysis knows it, else a field.
    (define (leaf root value path)
      (if (const? value) (const-value value) (field root path #f)))
    ;; (instructions . name) building the pair of value at path from fields
    (define (materialize root value path)
      (if (cons? value)
          (let ((a (materialize root (cons-car value) (append path '(car))))
                (d (materialize root (cons-cdr value) (append path '(cdr))))
                (name (fresh-sroa-name)))
            (match-let (((a-instrs . a-name) a)
                        ((d-instrs . d-name) d))
              (cons (append a-instrs d-instrs
                            (list `(assign ,name (primop cons ,a-name ,d-name))))
                    name)))
          (cons '() (leaf root value path))))
    ;; A copy of every block's phis and instructions, and putting it back.
    (define (snapshot-blocks)
      (vector-map (lambda (block) (cons (ssa-block-phis block) (ssa-block-instrs block)))
                  blocks))
    (define (restore-blocks! saved)
      (for-each-index
       (lambda (i block)
         (match (vector-ref saved i)
           ((phis . instrs)
            (set-ssa-block-phis! block phis)
            (set-ssa-block-instrs! block instrs))))
       blocks))
    ;; Splits the phi name, whose analysis value is the cons value, into
    ;; field phis. reads are its component reads (see classify); target is
    ;; the block that rebuilds the pair for its whole uses, or #f when it has
    ;; none.
    (define (replace-phi! name value reads target)
      (let ((virtual (make-hash-table))   ; name -> (value . path)
            (copies (make-hash-table))    ; read -> the field or literal it becomes
            (gone (make-hash-table)))     ; reads of component pairs
        (hash-table-set! virtual name (cons value '()))
        (for-each
         (match-lambda
           ((dst base which)
            (match-let* (((base-value . base-path) (hash-table-ref virtual base))
                         (child (component-value base-value which))
                         (path (append base-path (list which))))
              (if (cons? child)
                  (begin (hash-table-set! virtual dst (cons child path))
                         (hash-table-set! gone dst #t))
                  (hash-table-set! copies dst (leaf name child path))))))
         reads)
        (match-let (((built . whole) (if target (materialize name value '()) (cons '() #f))))
          (define (rewrite instr)
            (let ((dst (instr-def instr)))
              (cond
               ((and dst (hash-table-exists? gone dst)) '())
               ((and dst (hash-table-exists? copies dst))
                (list `(assign ,dst ,(hash-table-ref copies dst))))
               (target
                (list (map-instr-uses (lambda (v) (if (eq? v name) whole v)) instr)))
               (else (list instr)))))
          (for-each-index
           (lambda (i block)
             (set-ssa-block-phis!
              block
              (filter (lambda (p) (not (eq? (phi-dst p) name))) (ssa-block-phis block)))
             (set-ssa-block-instrs!
              block
              (append (if (and target (= i target)) built '())
                      (append-map rewrite (ssa-block-instrs block)))))
           blocks)
          (when target
            (for-each-index
             (lambda (i block)
               (for-each
                (lambda (phi)
                  (for-each-phi-arg
                   (lambda (slot arg pred)
                     (when (eq? arg name)
                       (vector-set! (phi-args phi) slot whole)))
                   block phi))
                (ssa-block-phis block)))
             blocks)))))
    (define (try-phi! b phi)
      (let* ((name (phi-dst phi))
             (value (value-of name))
             (found (and (cons? value)
                         (> (vector-ref depth b) 0)
                         (web-has-fresh? name)
                         (classify name value))))
        (match found
          (#f #f)
          ((reads . escapes)
           (let ((target (match escapes
                           (() #f)
                           ((first . more) (fold common-dominator first more)))))
             (when (or (not target) (< (vector-ref depth target) (vector-ref depth b)))
               (set! fields (make-hash-table equal?))
               (set! loads (make-hash-table equal?))
               ;; Building the fields adds phis and loads before anything is
               ;; rewritten; if that finds a shape it cannot handle (a literal
               ;; where a pair should flow), put the blocks back and skip this
               ;; phi.
               (let ((saved (snapshot-blocks)))
                 (guard (e ((eq? e 'scalar-replacement-abort)
                            (restore-blocks! saved)
                            (refresh-defs!)))
                   (replace-phi! name value reads target)
                   (refresh-defs!)))))))))
    (when depth
      (refresh-defs!)
      (for-each-index
       (lambda (b block)
         (for-each (lambda (phi) (try-phi! b phi)) (ssa-block-phis block)))
       blocks))))

)) ; end define-library
