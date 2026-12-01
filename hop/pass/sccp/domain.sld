(define-library (hop pass sccp domain)
  ;;; The lattice of the cons analysis, and what primops and refinement nodes
  ;;; compute in it.
  (export set-shape-depth!
          value-table-size
          unknown
          bot
          bot?
          const
          const?
          const-value
          cons?
          cons-car
          cons-cdr
          pair-value
          join
          strip-names
          literal-value
          truthy?
          component
          eval-primop
          eval-accessor-pi
          eval-pi
          accessor-kind
          accessor-read
          unsafe-accessor)
  (import (scheme base)
          (hop compat)
          (only (srfi 1) any)
          (srfi 69)
          (hop match)
          (hop utils))
  (begin

;;; --- Lattice ---
;;;
;;; Values are interned, so equal values are eq?.
;;;
;;;   bot       nothing yet (unreachable)
;;;   unknown   anything
;;;   const     a literal: number, boolean, '(), or (quote sym)
;;;   cons      a pair whose car and cdr are described by values, each with an
;;;             optional SSA name that is known to hold exactly that component
;;;   list      a proper list of unknown elements: '() or list-pair, the cons
;;;             whose car is unknown and whose cdr is list
;;;
;;; A join of '() or list with a cons whose cdrs end in '() or list is list,
;;; so a loop walking down a list keeps knowing it has a list, and the
;;; else-arm of its null? test knows it has a pair.
;;;
;;; The depth bound k limits how much structure a cons keeps: a cons keeps its
;;; children only while the nesting below it is at most k deep, and a cons
;;; beyond that is crushed to list-pair when it is a list, and otherwise to
;;; pair-value (a pair of unknown contents). The
;;; depth counts nesting along any path, through car or cdr alike. k = 0 keeps
;;; only "this is a pair", which is what the old unsafe-car/cdr pass knew.
;;; Component names are dropped at k = 0.
;;;
;;; A component name is only valid where the name is in scope. It is: the name
;;; was an operand of the cons that built the pair, so it dominates the pair,
;;; and joins keep a name only when every incoming pair has it.

(define shape-depth 0)
(define (set-shape-depth! k) (set! shape-depth k))

(define unknown 'unknown)
(define bot 'bot)
(define (bot? v) (eq? v bot))
(define list-value 'list)

(define node-count 0)
(define (next-id!) (set! node-count (+ node-count 1)) node-count)
(define const-table (make-hash-table))
(define cons-table (make-hash-table))
(define (value-table-size) node-count)

(define-record-type <const-value>
  (make-const-value literal id)
  const?
  (literal const-value)
  (id const-id))

;; A pair whose car and cdr are described by values. car-name and cdr-name are
;; SSA names known to hold the components, or #f. depth is the nesting depth
;; of cons values below and including this one.
(define-record-type <cons-value>
  (make-cons-node car car-name cdr cdr-name depth id)
  cons?
  (car cons-car)
  (car-name cons-car-name)
  (cdr cons-cdr)
  (cdr-name cons-cdr-name)
  (depth cons-depth)
  (id cons-id))

(define (const c)
  (or (hash-table-ref/default const-table c #f)
      (let ((node (make-const-value c (next-id!))))
        (hash-table-set! const-table c node)
        node)))
(define nil-value (const '()))
(define (nil? v) (and (const? v) (null? (const-value v))))

(define (value-depth v) (if (cons? v) (cons-depth v) 0))
(define (value-id v)
  (cond ((eq? v unknown) 0)
        ((eq? v bot) -1)
        ((eq? v list-value) -2)
        ((const? v) (const-id v))
        (else (cons-id v))))

(define (make-cons-value a an d dn)
  (let ((key (list (value-id a) an (value-id d) dn)))
    (or (hash-table-ref/default cons-table key #f)
        (let ((node (make-cons-node a an d dn
                                    (+ 1 (max (value-depth a) (value-depth d)))
                                    (next-id!))))
          (hash-table-set! cons-table key node)
          node))))

(define pair-value (make-cons-value unknown #f unknown #f))
(define list-pair (make-cons-value unknown #f list-value #f))

;; Is v '() or a pair whose cdrs end in '() or list (or nothing yet)?
(define (list-shaped? v)
  (or (bot? v) (nil? v) (eq? v list-value)
      (and (cons? v) (list-shaped? (cons-cdr v)))))

(define (limit v k)
  (cond
   ((not (cons? v)) v)
   ((or (eq? v pair-value) (eq? v list-pair) (<= (cons-depth v) k)) v)
   ((<= k 0) (if (list-shaped? v) list-pair pair-value))
   (else
    (make-cons-value (limit (cons-car v) (- k 1)) (cons-car-name v)
                     (limit (cons-cdr v) (- k 1)) (cons-cdr-name v)))))

(define (join a b)
  (cond
   ((bot? a) b)
   ((bot? b) a)
   ((eq? a b) a)
   ((and (cons? a) (cons? b))
    (make-cons-value (join (cons-car a) (cons-car b))
                     (and (eq? (cons-car-name a) (cons-car-name b)) (cons-car-name a))
                     (join (cons-cdr a) (cons-cdr b))
                     (and (eq? (cons-cdr-name a) (cons-cdr-name b)) (cons-cdr-name a))))
   ((and (or (nil? a) (eq? a list-value) (cons? a))
         (or (nil? b) (eq? b list-value) (cons? b))
         (list-shaped? a) (list-shaped? b))
    list-value)
   (else unknown)))

(define (strip-names v)
  (if (cons? v)
      (make-cons-value (strip-names (cons-car v)) #f (strip-names (cons-cdr v)) #f)
      v))

;; The constant for a literal expression, or unknown for other operands.
(define (literal-value expr)
  (if (literal-expr? expr) (const expr) unknown))

(define (truthy? v) (not (eq? v (const #f))))

(define (bool-value b) (const (if b #t #f)))

;; The host procedure that folds the arithmetic primop op, or #f.
(define (arithmetic-procedure op)
  (match (assq op `((+ . ,+) (- . ,-) (* . ,*) (= . ,=) (< . ,<) (> . ,>)))
    ((_ . proc) proc)
    (#f #f)))

;; The car or cdr (which) of a pair value, as two values: the component's
;; value and the SSA name known to hold it, or #f.
(define (component v which)
  (cond
   ((bot? v) (values bot #f))
   ((cons? v) (if (eq? which 'car)
                  (values (cons-car v) (cons-car-name v))
                  (values (cons-cdr v) (cons-cdr-name v))))
   ;; an accessor on '() fails, so a cdr that returns is the cdr of a list pair
   ((and (eq? v list-value) (eq? which 'cdr)) (values list-value #f))
   (else (values unknown #f))))

(define (number-const? v)
  (and (const? v) (number? (const-value v))))

;; names holds each operand's variable name, or #f for a literal.
(define (eval-primop op args names)
  (if (any bot? args)
      bot
      (match (list op args names)
        (('cons (a d) (a-name d-name))
         (limit (make-cons-value a (and (not (const? a)) a-name)
                                 d (and (not (const? d)) d-name))
                shape-depth))
        (((= accessor-kind (? symbol? which)) (v) _)
         (let-values (((value name) (component v which)))
           value))
        (((= arithmetic-procedure (? procedure? proc)) (a b) _)
         (if (and (number-const? a) (number-const? b))
             (let ((result (proc (const-value a) (const-value b))))
               (if (boolean? result) (bool-value result) (const result)))
             unknown))
        (('eq? (a b) _)
         (if (and (const? a) (const? b))
             (bool-value (equal? (const-value a) (const-value b)))
             unknown))
        (('null? (v) _)
         (cond ((nil? v) (bool-value #t))
               ((or (const? v) (cons? v)) (bool-value #f))
               (else unknown)))
        (('pair? (v) _)
         (cond ((cons? v) (bool-value #t))
               ((const? v) (bool-value #f))
               (else unknown)))
        (('symbol? (v) _)
         (cond ((const? v) (bool-value (quoted-symbol-expr? (const-value v))))
               ((or (cons? v) (eq? v list-value)) (bool-value #f))
               (else unknown)))
        (_ unknown))))

;; (pi-field car x a) or (pi-field cdr x a): x is a pair whose car (or cdr)
;; is a, with value av. A non-pair x would have stopped the accessor, so
;; nothing flows.
(define (eval-accessor-pi which v name av)
  (if (or (bot? v) (bot? av) (const? v))
      bot
      (let-values (((other other-name) (component v (if (eq? which 'car) 'cdr 'car))))
        (limit (if (eq? which 'car)
                   (make-cons-value av name other other-name)
                   (make-cons-value other other-name av name))
               shape-depth))))

(define (eval-pi kind v)
  (cond
   ((bot? v) bot)
   ((eq? kind 'pair)
    (cond ((const? v) bot) ((cons? v) v) ((eq? v list-value) list-pair) (else pair-value)))
   ((eq? kind 'null)
    (cond ((nil? v) v)
          ((or (const? v) (cons? v)) bot)
          (else nil-value)))
   ((eq? kind 'non-pair)
    (cond ((cons? v) bot) ((eq? v list-value) nil-value) (else v)))
   (else
    (cond ((nil? v) bot) ((eq? v list-value) list-pair) (else v)))))

;; 'car or 'cdr when op is a safe or unsafe accessor, else #f.
(define (accessor-kind op)
  (case op
    ((car unsafe-car) 'car)
    ((cdr unsafe-cdr) 'cdr)
    (else #f)))

(define (unsafe-accessor kind)
  (if (eq? kind 'car) 'unsafe-car 'unsafe-cdr))

;; (which . x) when rhs is a car or cdr, safe or not, of the variable x;
;; which is car or cdr.
(define (accessor-read rhs)
  (match rhs
    (('primop (= accessor-kind (? symbol? which)) (? symbol? x)) (cons which x))
    (_ #f)))

)) ; end define-library
