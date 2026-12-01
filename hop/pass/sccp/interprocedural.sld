(define-library (hop pass sccp interprocedural)
  ;;; Interprocedural summaries for the cons analysis.
  ;;;
  ;;; With sccp-program the procedures of a unit are analyzed together. A
  ;;; procedure that is closed (every reference to it is a direct call, so it
  ;;; has no unknown callers) starts with the join of its call sites' arguments
  ;;; as the values of its parameters, and the value of a direct call is the join
  ;;; of what the callee returns. Everything crossing a procedure boundary loses
  ;;; its component names (they are SSA names of the other procedure). Start
  ;;; optimistic (bot) and iterate whole rounds until no table changes; values
  ;;; only grow and the lattice is finite, so this terminates.
  ;;;
  ;;; The summaries live here between ipa-reset! and ipa-clear!. Outside that
  ;;; window every call is unknown and no parameter has a seed, which is what
  ;;; analyzing a single procedure needs.
  (export ipa-reset!
          ipa-clear!
          ipa-solve!
          ipa-collect!
          ipa-call-value
          ipa-parameter-seeds
          ipa-note-change!)
  (import (scheme base)
          (hop compat)
          (only (srfi 1) iota)
          (srfi 69)
          (hop match)
          (hop utils)
          (hop pass ssa)
          (hop pass sccp domain))
  (begin

(define ipa-seeds (make-hash-table))     ; closed procedure -> vector of values
(define ipa-called (make-hash-table))    ; closed procedure -> seen at a live call
(define ipa-returns (make-hash-table))   ; procedure -> joined return value
(define ipa-changed #f)
(define ipa-active #f)
(define ipa-solving #f)  ; while solving, a procedure not yet called is all bot

(define (ipa-join! table key new)
  (let* ((old (hash-table-ref/default table key bot))
         (merged (join old new)))
    (unless (eq? old merged)
      (hash-table-set! table key merged)
      (set! ipa-changed #t))))

;; Starts summaries for a unit. closed: (name . parameter-count) of the closed
;; procedures; all: the names of every non-entry procedure.
(define (ipa-reset! closed all)
  (set! ipa-seeds (make-hash-table))
  (set! ipa-called (make-hash-table))
  (set! ipa-returns (make-hash-table))
  (set! ipa-active #t)
  (for-each (lambda (name) (hash-table-set! ipa-returns name bot)) all)
  (for-each (match-lambda
              ((name . arity) (hash-table-set! ipa-seeds name (make-slots arity bot))))
            closed))

(define (ipa-clear!)
  (set! ipa-seeds (make-hash-table))
  (set! ipa-called (make-hash-table))
  (set! ipa-returns (make-hash-table))
  (set! ipa-solving #f)
  (set! ipa-active #f))

;; Runs (round), which analyzes every procedure and collects what each
;; contributes, until a round changes no summary. While solving, a closed
;; procedure no live call has reached yet has bot parameters.
(define (ipa-solve! round)
  (set! ipa-solving #t)
  (let loop ()
    (set! ipa-changed #f)
    (round)
    (when ipa-changed (loop)))
  (set! ipa-solving #f))

;; Something a summary depends on changed: run another round.
(define (ipa-note-change!)
  (when ipa-active (set! ipa-changed #t)))

;; The value of a direct call to callee.
(define (ipa-call-value callee)
  (if ipa-active
      (hash-table-ref/default ipa-returns callee unknown)
      unknown))

;; The values of the parameters of the procedure labeled name, as a vector, or
;; #f when they are unknown. name is #f for the entry code.
(define (ipa-parameter-seeds name)
  (and ipa-active name
       (or ipa-solving (hash-table-ref/default ipa-called name #f))
       (hash-table-ref/default ipa-seeds name #f)))

;; Reads off what an analyzed procedure contributes: arguments at its live
;; direct calls, and its return values. name is #f for the entry code;
;; visited marks the blocks the analysis reached, and value-of gives an
;; operand's analysis value.
(define (ipa-collect! name blocks visited value-of)
  (define (summary-value operand)
    (strip-names (value-of operand)))
  (define (note-call! callee args)
    (let ((seed (hash-table-ref/default ipa-seeds callee #f)))
      (when seed
        (unless (hash-table-ref/default ipa-called callee #f)
          (hash-table-set! ipa-called callee #t)
          (set! ipa-changed #t))
        (for-each (lambda (i arg)
                    (let* ((old (vector-ref seed i))
                           (merged (join old (summary-value arg))))
                      (unless (eq? old merged)
                        (vector-set! seed i merged)
                        (set! ipa-changed #t))))
                  (iota (min (vector-length seed) (length args)))
                  args))))
  (define (note-return! v) (when name (ipa-join! ipa-returns name v)))
  (for-each-index
   (lambda (b block)
     (when (vector-ref visited b)
       (for-each
        (lambda (instr)
          (match instr
            (('assign _ ('direct-call callee . args))
             (note-call! callee args))
            (('direct-tail-call callee . args)
             (note-call! callee args)
             (note-return! (hash-table-ref/default ipa-returns callee unknown)))
            (('return v)
             (note-return! (summary-value v)))
            (((or 'tail-call 'tail-apply-call 'tail-callcc-call) . _)
             (note-return! unknown))
            (_ #f)))
        (ssa-block-instrs block))))
   blocks))

)) ; end define-library
