(define-library (hop pass sccp refinement)
  ;;; Preparing SSA for the cons analysis: threading branches on constant phis,
  ;;; and inserting the refinement nodes (pi and pi-field) that record what a
  ;;; test or an accessor has established about a variable.
  (export thread-constant-branches-ssa
          insert-pis!
          refinement-subject)
  (import (scheme base)
          (hop compat)
          (only (srfi 1) any drop-right filter find last list-index)
          (srfi 69)
          (hop match)
          (hop utils)
          (hop ir)
          (hop pass ssa)
          (only (hop pass sccp domain) accessor-read))
  (begin

(define (symbol-append . parts)
  (string->symbol
   (apply string-append
          (map (lambda (part) (if (symbol? part) (symbol->string part) part))
               parts))))

;;; --- Threading branches on constant phis ---
;;;
;;; (not e), (and a b) and (or a b) become a join block whose phi t collects
;;; constants and test results, followed by (if t ...). A predecessor that
;;; passes a constant into t already decides the branch, so its edge is moved
;;; to the arm the constant selects. Then the then-arm of a pair? or null?
;;; test reaches the code it guards without a join, and gets its pi node.
;;;
;;; Only a join block that holds nothing but the branch and the phi t, with t
;;; read by nothing else, is threaded: it defines no value any moved edge
;;; could miss. A join left with no predecessors is removed.

(define (remove-slot vec slot)
  (let loop ((i (- (vector-length vec) 1)) (acc '()))
    (cond ((< i 0) (list->vector acc))
          ((= i slot) (loop (- i 1) acc))
          (else (loop (- i 1) (cons (vector-ref vec i) acc))))))

(define (remove-index lst index)
  (let loop ((lst lst) (i 0))
    (match lst
      (() '())
      ((x . rest) (if (= i index) rest (cons x (loop rest (+ i 1))))))))

(define (replace-phi-args! block phi args)
  (set-ssa-block-phis!
   block
   (map (lambda (p) (if (eq? p phi) (make-phi (phi-dst p) (phi-var p) args) p))
        (ssa-block-phis block))))

;; Removes the edge from block p (at slot of b's predecessors) into block b.
(define (drop-pred-slot! block slot)
  (for-each (lambda (phi) (replace-phi-args! block phi (remove-slot (phi-args phi) slot)))
            (ssa-block-phis block))
  (set-ssa-block-preds! block (remove-index (ssa-block-preds block) slot)))

;; Returns the blocks, possibly a new vector.
(define (thread-constant-branches blocks)
  (let ((defs (make-hash-table))
        (uses (make-hash-table))
        (dead (make-slots (vector-length blocks) #f)))
    (define (note-use! v)
      (when (symbol? v)
        (hash-table-update!/default uses v (lambda (n) (+ n 1)) 0)))
    (for-each-index
     (lambda (b block)
       (for-each (lambda (phi) (for-each note-use! (vector->list (phi-args phi))))
                 (ssa-block-phis block))
       (for-each (lambda (instr)
                   (for-each note-use! (instr-uses instr))
                   (match instr
                     (('assign dst rhs) (hash-table-set! defs dst rhs))
                     (_ #f)))
                 (ssa-block-instrs block)))
     blocks)
    ;; (literal) when operand is a literal or a name defined as one, else #f
    (define (constant-of operand)
      (cond ((literal-expr? operand) (list operand))
            ((and (symbol? operand)
                  (literal-expr? (hash-table-ref/default defs operand '(none))))
             (list (hash-table-ref defs operand)))
            (else #f)))
    ;; (then else) block indices when block j is a join to thread
    (define (join-branch j)
      (let ((block (vector-ref blocks j)))
        (and (> j 0)
             (not (vector-ref dead j))
             (match (list (ssa-block-phis block)
                          (ssa-block-instrs block)
                          (ssa-block-succs block))
               (((phi) (('if test _ _)) (and succs (then-block else-block)))
                (and (eq? test (phi-dst phi))
                     (= 1 (hash-table-ref/default uses test 0))
                     (not (= then-block else-block))
                     (not (memv j succs))
                     succs))
               (_ #f)))))
    ;; Points the end of block p, which goes to block from, at block to.
    (define (retarget! p from to)
      (let* ((block (vector-ref blocks p))
             (instrs (ssa-block-instrs block))
             (from-label (ssa-block-label (vector-ref blocks from)))
             (to-label (ssa-block-label (vector-ref blocks to))))
        (define (relabel l) (if (eq? l from-label) to-label l))
        (define (replace-terminator term)
          (append (drop-right instrs 1) (list term)))
        (set-ssa-block-instrs!
         block
         (match (and (pair? instrs) (last instrs))
           (('goto _) (replace-terminator `(goto ,to-label)))
           (('if test then-label else-label)
            (replace-terminator `(if ,test ,(relabel then-label) ,(relabel else-label))))
           ;; falls through into from
           (_ (append instrs (list `(goto ,to-label))))))
        (set-ssa-block-succs! block (map (lambda (s) (if (= s from) to s))
                                         (ssa-block-succs block)))))
    ;; The arm of targets, a (then else) pair of block indices, that the
    ;; phi argument arg selects; #f when arg is not a constant.
    (define (selected-arm arg targets)
      (match (list (constant-of arg) targets)
        (((value) (then-block else-block)) (if value then-block else-block))
        (_ #f)))
    ;; Gives block p an edge to block to that carries what its edge into join
    ;; j carried into to's phis.
    (define (add-edge-from-join! p j to)
      (let* ((target (vector-ref blocks to))
             (j-slot (list-index (lambda (q) (= q j)) (ssa-block-preds target))))
        (for-each
         (lambda (tphi)
           (replace-phi-args!
            target tphi
            (vector-append (phi-args tphi)
                           (vector (vector-ref (phi-args tphi) j-slot)))))
         (ssa-block-phis target))
        (set-ssa-block-preds! target (append (ssa-block-preds target) (list p)))))
    ;; Moves one constant-passing edge into join j; #f when there is none.
    (define (thread-one! j targets)
      (match-let* ((block (vector-ref blocks j))
                   ((phi) (ssa-block-phis block)))
        (let loop ((slot 0) (preds (ssa-block-preds block)))
          (match preds
            (() #f)
            ((p . rest)
             (let* ((to (selected-arm (vector-ref (phi-args phi) slot) targets))
                    (p-succs (ssa-block-succs (vector-ref blocks p))))
               (if (and to
                        (not (= p j))
                        (not (memv to p-succs))
                        (= 1 (length (filter (lambda (s) (= s j)) p-succs))))
                   (begin
                     (add-edge-from-join! p j to)
                     (retarget! p j to)
                     (drop-pred-slot! block slot)
                     #t)
                   (loop (+ slot 1) rest))))))))
    (define (kill-if-unreached! j)
      (when (null? (ssa-block-preds (vector-ref blocks j)))
        (vector-set! dead j #t)
        (for-each
         (lambda (s)
           (let ((succ (vector-ref blocks s)))
             (drop-pred-slot! succ (list-index (lambda (q) (= q j)) (ssa-block-preds succ)))))
         (ssa-block-succs (vector-ref blocks j)))
        (set-ssa-block-succs! (vector-ref blocks j) '())))
    (let loop ()
      (let ((changed #f))
        (for-each-index
         (lambda (j block)
           (let ((targets (join-branch j)))
             (when targets
               (let thread ()
                 (when (and (join-branch j) (thread-one! j targets))
                   (set! changed #t)
                   (thread)))
               (kill-if-unreached! j))))
         blocks)
        (when changed (loop))))
    (if (not (any (lambda (x) x) (vector->list dead)))
        blocks
        (let ((new-index (make-slots (vector-length blocks) #f))
              (kept '()))
          (for-each-index
           (lambda (b block)
             (unless (vector-ref dead b)
               (vector-set! new-index b (length kept))
               (set! kept (cons block kept))))
           blocks)
          (for-each
           (lambda (block)
             (set-ssa-block-preds! block (map (lambda (p) (vector-ref new-index p))
                                              (ssa-block-preds block)))
             (set-ssa-block-succs! block (map (lambda (s) (vector-ref new-index s))
                                              (ssa-block-succs block))))
           kept)
          (list->vector (reverse kept))))))

(define (thread-constant-branches-ssa ssa)
  (make-ssa-proc (ssa-proc-params ssa) (thread-constant-branches (ssa-proc-blocks ssa))))

;;; --- Pi nodes ---

;; (kind subject) when block b ends in a branch on a pair? or null? test of a
;; variable. The test may be computed in any block and reach the branch
;; through copies and one-argument phis (what threading leaves of a join).
;; defs maps each name to the block defining it, or a one-argument phi to the
;; phi; the right-hand side is read as it is now, after earlier renaming.
(define (branch-test blocks b defs)
  ;; The right-hand side that defines v, or #f when there is none to follow.
  (define (defining-rhs v)
    (match (hash-table-ref/default defs v #f)
      (#f #f)
      ((? phi? phi) (vector-ref (phi-args phi) 0))
      (site (let ((def (find (lambda (i) (eq? (instr-def i) v))
                             (ssa-block-instrs (vector-ref blocks site)))))
              (and def (instr-rhs def))))))
  (match (ssa-block-instrs (vector-ref blocks b))
    (() #f)
    (instrs
     (match (last instrs)
       (('if test _ _)
        (let follow ((v test) (steps 0))
          (match (and (symbol? v) (< steps 64) (defining-rhs v))
            ((? symbol? source) (follow source (+ steps 1)))
            (('primop (and op (or 'pair? 'null?)) (? symbol? subject))
             (list op subject))
            (_ #f))))
       (_ #f)))))

(define (branch-test-defs blocks)
  (let ((defs (make-hash-table)))
    (for-each-index
     (lambda (b block)
       (for-each (lambda (phi)
                   (when (= (vector-length (phi-args phi)) 1)
                     (hash-table-set! defs (phi-dst phi) phi)))
                 (ssa-block-phis block))
       (for-each (lambda (instr)
                   (let ((dst (instr-def instr)))
                     (when dst (hash-table-set! defs dst b))))
                 (ssa-block-instrs block)))
     blocks)
    defs))

;; accessors? also adds the pis of car and cdr (see insert-accessor-pis!);
;; the control leaves them out.
(define (insert-pis! blocks accessors?)
  (let* ((children (dominator-children (immediate-dominators blocks)))
         (defs (branch-test-defs blocks))
         (counter 0))
    (define (fresh-name subject)
      (set! counter (+ counter 1))
      (symbol-append subject "%pi" (number->string counter)))
    (define (subtree b)
      (cons b (append-map subtree (vector-ref children b))))
    (define (rename-uses! members from to)
      (define (rename v) (if (eq? v from) to v))
      (for-each
       (lambda (m)
         (let ((block (vector-ref blocks m)))
           (set-ssa-block-instrs!
            block
            (map (lambda (instr) (map-instr-uses rename instr))
                 (ssa-block-instrs block)))))
       members)
      (for-each-index
       (lambda (j block)
         (for-each
          (lambda (phi)
            (for-each-phi-arg
             (lambda (slot arg pred)
               (when (and (memv pred members) (eq? arg from))
                 (vector-set! (phi-args phi) slot to)))
             block phi))
          (ssa-block-phis block)))
       blocks))
    (for-each-index
     (lambda (b block)
       (match (list (branch-test blocks b defs) (ssa-block-succs block))
         (((test-op subject) (_ _))
          (for-each
           (lambda (arm kind)
             (let ((target (vector-ref blocks arm)))
               (when (= (length (ssa-block-preds target)) 1)
                 (let ((fresh (fresh-name subject)))
                   (rename-uses! (subtree arm) subject fresh)
                   (set-ssa-block-instrs!
                    target
                    (cons `(assign ,fresh (pi ,kind ,subject))
                          (ssa-block-instrs target)))))))
           (ssa-block-succs block)
           (if (eq? test-op 'pair?) '(pair non-pair) '(null non-null))))
         (_ #f)))
     blocks)
    (when accessors?
      (insert-accessor-pis! blocks children fresh-name))))

;; After (assign a (primop car x)) succeeds, x is a pair whose car is a (a
;; failed accessor does not return). The instruction is followed by
;; (assign x' (pi-field car x a)), and the uses of x it dominates read x': the rest
;; of the block, the blocks it dominates, and phi arguments on edges leaving
;; the block. A later (cdr x') is then unsafe.
;;
;; Pairs are immutable, so a later (car y) of the same value as x, where y is
;; x or a pi or copy of it, becomes a copy of a, and its uses read a's newest
;; name, so they see what has been learned about a since (car x) ran.
;;
;; Walks the dominator tree, so what a block learns is seen only below it.
(define (insert-accessor-pis! blocks children fresh-name)
  (let ((renames (make-hash-table))     ; name -> the name its uses read now
        (roots (make-hash-table))       ; pi or copy -> the name it copies
        (available (make-hash-table equal?)))  ; (car . root) -> its result
    (define (current v)
      (let ((next (hash-table-ref/default renames v #f)))
        (if next (current next) v)))
    (define (root v)
      (let ((next (hash-table-ref/default roots v #f)))
        (if next (root next) v)))
    (define (visit! b)
      (let ((block (vector-ref blocks b))
            (renamed '())
            (made-available '()))
        (define (rename! from to)
          (hash-table-set! renames from to)
          (set! renamed (cons from renamed)))
        ;; in order: each rename applies to the instructions after it
        (set-ssa-block-instrs!
         block
         (let loop ((instrs (ssa-block-instrs block)) (acc '()))
           (match instrs
             (() (reverse acc))
             ((next . rest)
              (let ((instr (map-instr-uses current next)))
                (match instr
                  (('assign dst (= accessor-read (which . subject)))
                   (let* ((key (cons which (root subject)))
                          (earlier (hash-table-ref/default available key #f)))
                     (if earlier
                         (begin
                           (rename! dst earlier)
                           (loop rest (cons `(assign ,dst ,(current earlier)) acc)))
                         (let ((fresh (fresh-name subject)))
                           (hash-table-set! available key dst)
                           (set! made-available (cons key made-available))
                           (hash-table-set! roots fresh subject)
                           (rename! subject fresh)
                           (loop rest
                                 (cons `(assign ,fresh (pi-field ,which ,subject ,dst))
                                       (cons instr acc)))))))
                  (('assign dst (? symbol? source))
                   (hash-table-set! roots dst source)
                   (loop rest (cons instr acc)))
                  (('assign dst ('pi _ (? symbol? subject)))
                   ;; a branch's pi: the uses below already read dst, and so
                   ;; do reused results that are copies of its subject
                   (hash-table-set! roots dst subject)
                   (rename! subject dst)
                   (loop rest (cons instr acc)))
                  (_ (loop rest (cons instr acc)))))))))
        (for-each
         (lambda (s)
           (let ((succ (vector-ref blocks s)))
             (for-each
              (lambda (phi)
                (for-each-phi-arg
                 (lambda (slot arg pred)
                   (when (and (= pred b) (symbol? arg))
                     (vector-set! (phi-args phi) slot (current arg))))
                 succ phi))
              (ssa-block-phis succ))))
         (ssa-block-succs block))
        (for-each visit! (vector-ref children b))
        (for-each (lambda (name) (hash-table-delete! renames name)) renamed)
        (for-each (lambda (key) (hash-table-delete! available key)) made-available)))
    (visit! 0)))

;; x when rhs is a refinement node (pi kind x) or (pi-field which x a).
(define (refinement-subject rhs)
  (match rhs
    (('pi _ subject) subject)
    (('pi-field _ subject _) subject)
    (_ #f)))

)) ; end define-library
