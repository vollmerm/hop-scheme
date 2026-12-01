(import (scheme base)
        (scheme write))

;;; Load compiler.scm before this file so write-aarch64-program and
;;; compile-program are available in the current environment.

(define test1
  '(let ((x 5))
     (primop + x 1)))

(define test2
  '(let ((f (lambda (x) (primop + x 1))))
     (app f 5)))

(define test3
  '(let ((b (box 0)))
     (set-box! b (primop + (unbox b) 1))
     (unbox b)))

(define test5
  '(let ((x 5))
     (let ((y 10))
       (primop + x y))))

(define test6
  '(if (primop > x 0)
       (let ((y (primop + x 1)))
         (primop * y 2))
       (primop - x 1)))

(define test7
  '(if (primop > x 0)
       (primop + x 1)
       (if (primop < x -5)
           (primop - x 2)
           (primop * x 3))))

(define test8
  '(let ((x 0))
     (if (primop < x 10)
         (let ((y (primop + x 1)))
           (primop * y 2))
         (primop - x 5))))

(define test9
  '(let ((x 5))
     (let ((f (lambda (y)
                (let ((b (box x)))
                  (set-box! b (primop + (unbox b) y))
                  (unbox b)))))
       (app f 3))))

(define test10
  '(let ((x 5))
     (let ((mk (lambda (y)
                 (lambda (z)
                   (primop + x (primop + y z))))))
       (let ((f (app mk 7)))
         (app f 3)))))

(define test11
  '(let ((x 2))
     (let ((f (lambda (y)
                (primop + y 1)
                (primop + x y))))
       (app f 4))))

(define test12
  '(let ((x (if #t 1 2)))
     (primop + x 10)))

(define test13
  '(letrec ((countdown
             (lambda (n)
               (if (primop = n 0)
                   0
                   (app countdown (primop - n 1))))))
     (app countdown 3)))

(define test14
  '(letrec ((even?
             (lambda (n)
               (if (primop = n 0)
                   #t
                   (app odd? (primop - n 1)))))
            (odd?
             (lambda (n)
               (if (primop = n 0)
                   #f
                   (app even? (primop - n 1))))))
     (app even? 4)))

(define test15
  '(letrec ((id
             (lambda (x)
               x)))
     (app id 1)
     (app id 2)))

(define test16
  '(letrec ((sum-down
             (lambda (n acc)
               (if (primop = n 0)
                   acc
                   (app sum-down
                        (primop - n 1)
                        (primop + acc n))))))
     (app sum-down 3 0)))

(define test17
  '(letrec ((walk
             (lambda (n)
               (if (primop = n 0)
                   0
                   (app jump (primop - n 1) 1))))
            (jump
             (lambda (n extra)
               (if (primop = n 0)
                   extra
                   (app walk (primop - n 1))))))
     (app walk 3)))

(define test18
  '(let ((step 1))
     (letrec ((even?
               (lambda (n)
                 (if (primop = n 0)
                     #t
                     (app odd? (primop - n step)))))
              (odd?
               (lambda (n)
                 (if (primop = n 0)
                     #f
                     (app even? (primop - n step))))))
       (app even? 4))))

(define test19
  '(let ((step 1))
     (letrec ((even?
               (lambda (n)
                 (if (primop = n 0)
                     #t
                     (app odd? (primop - n step)))))
              (odd?
               (lambda (n)
                 (if (primop = n 0)
                     #f
                     (app even? (primop - n step))))))
       even?)))

(define test20
  '(car (cons 7 ())))

(define test21
  '(cdr (cons 7 ())))

(define test22
  '(pair? (cons 1 ())))

(define test23
  '(null? ()))

(define test24
  '(if ()
       1
       2))

(define test25
  '(letrec ((sum-list
             (lambda (xs acc)
               (if (null? xs)
                   acc
                   (app sum-list
                        (cdr xs)
                        (primop + acc (car xs)))))))
     (app sum-list
          (cons 1 (cons 2 (cons 3 ())))
          0)))

(define test26
  '(let ((make-adder
          (lambda (x)
            (lambda (y)
              (primop + x y)))))
     (let ((f (app make-adder 5)))
       (app f 1))))

(define test27
  '(let ((choose
          (lambda (flag)
            (if flag
                (lambda (x) (primop + x 1))
                (lambda (x) (primop + x 2))))))
     (let ((f (app choose #t)))
       (app f 5))))

(define test28
  '(let ((make-chain
          (lambda (x)
            (lambda (y)
              (lambda (z)
                (primop + x (primop + y z)))))))
     (let ((f (app (app make-chain 1) 2)))
       (app f 3))))

(define test29
  '(let ((step 2))
     (letrec ((walk
               (lambda (n acc)
                 (if (primop = n 0)
                     acc
                     (app jump
                          (primop - n 1)
                          (primop + acc step)))))
              (jump
               (lambda (n acc)
                 (if (primop = n 0)
                     acc
                     (app walk
                          (primop - n 1)
                          (primop + acc 1))))))
       (app walk 2 0))))

(define test30
  '(let ((b (box 1)))
     (if (pair? (cons 0 ()))
         (set-box! b 4)
         (set-box! b 9))
     (primop + (unbox b) 1)))

(define test31
  '(let ((xs (cons 1 (cons 2 ()))))
     (if (null? (cdr (cdr xs)))
         (car (cdr xs))
         9)))

(define test32
  '(if #f
       1
       2))

(define test33
  '(let ((pick
          (lambda (flag)
            (if flag
                (let ((delta 1))
                  (lambda (x) (primop + x delta)))
                (let ((delta 2))
                  (lambda (x) (primop + x delta)))))))
     (let ((f (app pick #f)))
       (app f 5))))

(define test34
  '(let ((step 2))
     (letrec ((build
               (lambda (n)
                 (if (primop = n 0)
                     (lambda (x) (primop + x step))
                     (app build (primop - n 1))))))
       (let ((f (app build 3)))
         (app f 4)))))

(define test35
  '(letrec ((build
             (lambda (n acc)
               (if (primop = n 0)
                   acc
                   (let ((junk (box n)))
                     (app build
                          (primop - n 1)
                          (cons n acc))))))
            (sum
             (lambda (xs acc)
               (if (null? xs)
                   acc
                   (app sum
                        (cdr xs)
                        (primop + acc (car xs)))))))
     (app sum (app build 60 ()) 0)))

(define test36
  '(letrec ((make
             (lambda (n)
               (if (primop = n 0)
                   (lambda (x) x)
                   (let ((prev (app make (primop - n 1)))
                         (junk (box n)))
                     (lambda (x)
                       (app prev (primop + x n))))))))
     (let ((f (app make 50)))
       (app f 0))))

(define test37
  '(program
     (define x 5)
     (define y (primop + x 2))
     (primop + y 1)))

(define test38
  '(program
     (define even?
       (lambda (n)
         (if (primop = n 0)
             #t
             (app odd? (primop - n 1)))))
     (define odd?
       (lambda (n)
         (if (primop = n 0)
             #f
             (app even? (primop - n 1)))))
     (app even? 4)))

(define test39
  '(program
     (begin
       (define x 1)
       (define y 2))
     (primop + x y)))

(define test40
  '(program
     (define offset 10)
     (define mk
       (lambda (x)
         (lambda (y)
           (primop + offset (primop + x y)))))
     (define f (app mk 5))
     (app f 1)))

(define test41
  '(program
     (define xs
       (letrec ((build
                 (lambda (n acc)
                   (if (primop = n 0)
                       acc
                       (let ((junk (box n)))
                         (app build
                              (primop - n 1)
                              (cons n acc)))))))
         (app build 60 ())))
     (letrec ((sum
                (lambda (ys acc)
                  (if (null? ys)
                      acc
                      (app sum
                           (cdr ys)
                           (primop + acc (car ys)))))))
        (app sum xs 0))))

(define test42
  '(let ((p (cons 7 ())))
     (letrec ((burn
               (lambda (n)
                 (if (primop = n 0)
                     0
                     (let ((junk (cons n ())))
                       (app burn (primop - n 1)))))))
       (app burn 60)
       (car p))))

(define test43
  '(let ((keep (cons 7 ())))
     (let ((worker
            (lambda (n)
              (letrec ((fill
                        (lambda (k acc)
                          (if (primop = k 0)
                              acc
                              (app fill
                                   (primop - k 1)
                                    (cons k acc))))))
                 (app fill n ())))))
        (app worker 40)
        (car keep))))

(define test44
  '(let ((keep (box 7)))
      (letrec ((burn
                (lambda (n)
                  (if (primop = n 0)
                      (unbox keep)
                      (let ((junk (cons n ())))
                        (app burn (primop - n 1)))))))
        (app burn 80))))

(define test45
  '(let ((sum8
          (lambda (a b c d e f g h)
            (primop + a
                     (primop + b
                              (primop + c
                                       (primop + d
                                                (primop + e
                                                         (primop + f
                                                                  (primop + g h))))))))))
     (app sum8 1 2 3 4 5 6 7 8)))

;; Regression test: car/cdr/cons/pair?/null? in application position after
;; builtin canonicalization. These should compile identically to their primop
;; equivalents. Expected result: 2
(define test46
  '(let ((xs (cons 2 (cons 3 ()))))
     (car xs)))

;; First-class test: car used as a first-class value passed to a
;; higher-order function. Expected result: 5
(define test47
  '(let ((apply-fn (lambda (f p) (app f p))))
     (app apply-fn car (cons 5 ()))))

;; Direct pair allocation should allow rewriting car to unsafe-car.
(define test48
  '(car (cons 11 ())))

;; pair? then-branch should establish pair-ness for guarded value.
(define test49
  '(let ((x (cons 6 ())))
     (if (pair? x)
         (car x)
         0)))

;; Join-point value remains conservative even if both branches build pairs.
(define test50
  '(let ((x (if (primop = 0 0)
                (cons 9 ())
                0)))
     (car x)))

;; Mutually recursive sum/step: step is internal-only (not referenced in the
;; letrec body), so its entry block has no dispatch predecessor.  Pair-facts
;; from sum's pair?-guarded then-branch propagate across the back-edge into
;; step's entry block, enabling unsafe-car and unsafe-cdr in step's body.
(define test51
  '(letrec ((sum (lambda (xs acc)
                   (if (pair? xs)
                       (app step xs acc)
                       acc)))
            (step (lambda (xs acc)
                    (app sum (cdr xs) (primop + acc (car xs))))))
     (app sum (cons 1 (cons 2 (cons 3 ()))) 0)))

;; Three-way mutual recursion (outer/A/B): outer is the only external member.
;; A and B are internal-only, so their entry blocks have no dispatch predecessor.
;; entry.A has TWO predecessors: outer's work block (which allocates a fresh cons
;; for the shared param) and entry.B (which also allocates a fresh cons).  In
;; iteration 1 entry.B has not been processed when entry.A is first visited, so
;; in[entry.A] = {} and car/cdr are left safe.  In iteration 2 both predecessors
;; carry pair evidence for the shared first param, giving in[entry.A] = {t4} and
;; enabling unsafe-car and unsafe-cdr in A.  B's own car is deliberately NOT
;; rewritten: the value B receives for item is the cdr of A's item, which is
;; known to be a pair only by the pair? edge-refinement (stored in a different
;; temp), so no pair evidence propagates into B's item param.
(define test52
  '(letrec ((outer (lambda (n acc)
                     (if (primop = n 0)
                         acc
                         (app A (cons n (cons (primop - n 1) ())) acc))))
            (A (lambda (item acc)
                 (let ((val (car item)))
                   (if (primop = val 0)
                       acc
                       (if (pair? (cdr item))
                           (app B (cdr item) (primop + acc val))
                           (app outer (primop - val 1) (primop + acc val)))))))
            (B (lambda (item acc)
                 (app A (cons (car item) ()) acc))))
     (app outer 3 0)))

;; test53: constant folding — let-bound constant, foldable primop application.
;; `(let ((x 3)) (* x x))` → after folding, the multiplication becomes the
;; literal 9 and the assignment to x becomes dead.  Assembly must not contain
;; a mul instruction.
(define test53
  '(let ((x 3))
     (primop * x x)))

;; test54: dead write elimination — pure computation whose result is unused.
;; The `dead` binding computes `(+ x 1)` but x is immediately returned;
;; dead write elimination removes the add because `dead` is never live.
(define test54
  '(let ((f (lambda (x) (let ((dead (primop + x 1))) x))))
     (app f 5)))

;; test55: safe addition of two literals — the fixnum analysis proves both
;; operands are fixnums and rewrites to unchecked +; constant folding then
;; reduces the entire expression to 7.
(define test55
  '(+ 3 4))

;; test56: safe addition with a let-bound literal — the fixnum analysis
;; propagates the literal's fixnum status through the copy and rewrites the
;; safe-+ to +; constant folding subsequently collapses it to 7.
(define test56
  '(let ((x 3)) (+ x 4)))

;; test57: safe addition where one operand is a car result — car is not proven
;; fixnum by the analysis (it could return any tagged value), so the safe-+
;; call is preserved and emits a runtime type-checking helper.
(define test57
  '(let ((xs (cons 1 ()))) (+ (car xs) 2)))

;; test58: safe addition of the result of a previous safe addition — the
;; fixnum analysis recognises that any arithmetic result is fixnum, so the
;; outer safe-+ is also rewritten; constant folding removes both operations.
(define test58
  '(let ((x (+ 3 4))) (+ x 1)))

;; test59: basic make-vector + vector-ref — verify allocation and readback.
(define test59
  '(let ((v (make-vector 3 0)))
     (vector-ref v 0)))

;; test60: vector-set! mutation and readback.
(define test60
  '(let ((v (make-vector 1 0)))
     (vector-set! v 0 42)
     (vector-ref v 0)))

;; test61: vector-length returns the number of elements.
(define test61
  '(let ((v (make-vector 5 0)))
     (vector-length v)))

;; test62: vector? predicate.
(define test62
  '(let ((v (make-vector 1 0))
         (p (cons 0 ())))
     (if (vector? v)
         (if (vector? p)
             1
             2)
         3)))

;; test63: nested vectors — vector-ref of a vector-ref.
(define test63
  '(let ((inner (make-vector 1 7)))
     (let ((outer (make-vector 1 0)))
       (vector-set! outer 0 inner)
       (vector-ref (vector-ref outer 0) 0))))

;; test64: vector-ref as first-class value passed to higher-order function.
(define test64
  '(let ((apply-fn (lambda (f v i) (app f v i))))
     (app apply-fn vector-ref (make-vector 3 5) 1)))

;; test65: vectors survive GC — fill the heap with transient vectors,
;; then read back one that is held by a root.
(define test65
  '(let ((keep (make-vector 1 42)))
     (letrec ((fill
               (lambda (n)
                 (if (primop = n 0)
                     0
                     (let ((junk (make-vector 10 n)))
                       (app fill (primop - n 1)))))))
        (app fill 50)
        (vector-ref keep 0))))

;; test66: letrec with only non-lambda bindings behaves like ordinary recursive
;; locations when no init touches the group.
(define test66
  '(letrec ((x 40)
            (y 2))
     (primop + x y)))

;; test67: lambda letrec bindings can capture non-lambda letrec locations.
(define test67
  '(letrec ((x 1)
            (bump
             (lambda (n)
               (primop + x n))))
     (app bump 41)))

;; test68: a syntactically non-lambda letrec init may still produce a closure as
;; long as evaluating the init does not read the recursive group.
(define test68
  '(letrec ((x 1)
            (f (if #t
                   (lambda () x)
                   (lambda () 0))))
     (app f)))

(define test69
  '(letrec ((f (lambda (x)
                 (app g x 1)))
            (g (lambda (a b)
                 (if (primop = a 0)
                     b
                     (app f (primop - a 1))))))
     (app f 3)))

(define test70
  '(let ((x 10)
         (y 20))
     (letrec ((f (lambda (n)
                   (if (primop = n 0)
                       (primop + x y)
                       (app g (primop - n 1)))))
              (g (lambda (m)
                   (if (primop = m 0)
                       x
                       (app f (primop - m 1))))))
       (app f 3))))

(define test71
  '(let ((x 10)
         (y 20))
     (letrec ((f (lambda (n)
                   (if (primop = n 0)
                       (primop + x y)
                       (app g (primop - n 1)))))
              (g (lambda (m)
                   (if (primop = m 0)
                       x
                       (app f (primop - m 1))))))
       (app f 0))))

(define test69
  '(letrec ((f (lambda (x)
                 (app g x 1)))
            (g (lambda (a b)
                 (if (primop = a 0)
                     b
                     (app f (primop - a 1))))))
     (app f 3)))

(define test70
  '(let ((x 10)
         (y 20))
     (letrec ((f (lambda (n)
                   (if (primop = n 0)
                       (primop + x y)
                       (app g (primop - n 1)))))
              (g (lambda (m)
                   (if (primop = m 0)
                       x
                       (app f (primop - m 1))))))
       (app f 3))))

(define test71
  '(let ((x 10)
         (y 20))
     (letrec ((f (lambda (n)
                   (if (primop = n 0)
                       (primop + x y)
                       (app g (primop - n 1)))))
              (g (lambda (m)
                   (if (primop = m 0)
                       x
                       (app f (primop - m 1))))))
       (app f 0))))

(define test72
  '(quote foo))

(define test73
  '(if (eq? (quote a) (quote a)) 1 2))

(define test74
  '(let ((f (lambda (x) (if (eq? x (quote b)) 10 20))))
     (app f (quote b))))

(define test75
  '(if (symbol? (quote a))
       (if (symbol? 3) 0 42)
       1))

(define test76
  '(car (quote (a b c))))

(define test77
  '(if (pair? (quote (a b)))
       (car (cdr (quote (a b))))
       (quote nope)))

(define test78
  '(car (cdr (quote (1 2 3)))))

(define test79
  '(let ((x (quote (a))))
     (if (eq? x x) 5 6)))

(define test80
  '(letrec ((size (lambda (x)
                    (if (null? x)
                        0
                        (primop + 1 (app size (cdr x)))))))
     (app size (quote (a b c)))))

;; test81+ exercise the surface desugaring pass: bare applications, define
;; sugar, derived conditionals, and binding forms.

(define test81
  '(let loop ((n 5) (acc 1))
     (if (= n 0)
         acc
         (loop (- n 1) (* acc n)))))

(define test82
  '(program
    (define (kind x)
      (cond ((null? x) 'empty)
            ((pair? x) 'pair)
            ((symbol? x) 'symbol)
            (else 'other)))
    (kind 'a)))

(define test83
  '(if (and (not #f) (or #f 7)) 'yes 'no))

(define test84
  '(program
    (define (sum-squares a b)
      (define (square n) (* n n))
      (+ (square a) (square b)))
    (sum-squares 3 4)))

(define test85
  '(let ((classify (lambda (s)
                     (case s
                       ((a e i o u) 'vowel)
                       ((1 2 3) 'digit)
                       (else 'other)))))
     (classify 'e)))

(define test86
  '(let* ((x 2)
          (y (* x x))
          (z (* y y)))
     z))

(define test87
  '(cond (#f => car)
         (5 => (lambda (v) (+ v 2)))
         (else 0)))

(define test88
  '(if (if #f 1) 2 3))

(define test89
  '(program
    (define (assq-ref key table)
      (cond ((null? table) #f)
            ((eq? (car (car table)) key) (cdr (car table)))
            (else (assq-ref key (cdr table)))))
    (assq-ref 'b '((a . 1) (b . 2) (c . 3)))))

(define test90
  '(begin
     (when (eq? 'x 'y) 100)
     (unless (eq? 'x 'y) 200)))

;; Variadic lambda summing a rest list via recursion. f is applied directly
;; from a single letrec binding, so 0CFA resolves it to a known-call: the
;; overflow arguments (2 3 4) are consed into the rest list entirely at
;; compile time, with no runtime dispatch for the call itself.
(define test91
  '(letrec ((sum-list
             (lambda (lst)
               (if (primop null? lst) 0
                   (primop + (primop car lst) (app sum-list (primop cdr lst)))))))
     (letrec ((f (lambda (variadic (a) rest) (primop + a (app sum-list rest)))))
       (app f 1 2 3 4))))

;; Indirect call to a variadic target: h's value flows from an if between
;; two different variadic closures, so 0CFA cannot resolve a single target
;; and the call must go through the runtime's hop_call_N variadic branch.
(define test92
  '(letrec ((g1 (lambda (variadic (a b) rest)
                  (primop + a (primop + b (primop car rest))))))
     (letrec ((g2 (lambda (variadic (a b) rest)
                    (primop + (primop + a b) (primop + (primop car rest) 100)))))
       (let ((h (if (primop null? (quote ())) g1 g2)))
         (app h 1 2 3 4)))))

;; All-rest lambda: (lambda args ...), i.e. zero fixed parameters.
(define test93
  '(let ((f (lambda (variadic () args) (primop car args))))
     (app f 42)))

;; apply spreads a list onto a variadic target, with one leading fixed
;; argument ahead of the spread list.
(define test94
  '(let ((f (lambda (variadic (a) rest) (primop + a (primop car rest)))))
     (apply f 1 (cons 2 (cons 3 ())))))

;; Minimal known-call-only program (unlike test91, nothing else in this
;; program makes an indirect call), so this is the clean assembly-level
;; witness that a variadic known-call compiles to a direct label branch
;; with no runtime dispatch helper anywhere in the program at all.
(define test95
  '(letrec ((f (lambda (variadic (a b) rest)
                 (primop + a (primop + b (primop car rest))))))
     (app f 1 2 3 4)))

;; Regression test for the mutual letrec cluster fallback's runtime
;; dispatch (the shared cluster-proc that even?/odd? both compile down
;; to). Unlike test17/test18 -- where only ONE member (walk/even?) is
;; ever called from outside the cluster, so the dispatch collapses to an
;; unconditional jump to that member's entry label -- both even? and odd?
;; are called here from the surrounding code, forcing the compiler to
;; emit a real runtime branch on the cluster's entry-tag rather than
;; falling into that single-external-member special case. If that
;; branch were ever dropped (e.g. always jumping to the first member's
;; entry regardless of which closure was actually invoked), odd?(3)
;; would silently run even?'s body instead and this test's expected
;; result would change from 11 to 21.
(define test96
  '(let ((step 1))
     (letrec ((even?
               (lambda (n)
                 (if (primop = n 0)
                     #t
                     (app odd? (primop - n step)))))
              (odd?
               (lambda (n)
                 (if (primop = n 0)
                     #f
                     (app even? (primop - n step))))))
       (primop + (if (app even? 4) 1 0) (if (app odd? 3) 10 20)))))

;; Direct arbitrary-argument addition: (+), (+ a), (+ a b c d)
(define test97
  '(+ (+) (+ 5) (+ 1 2 3 4)))

;; Direct arbitrary-argument multiplication: (*), (* a), (* a b c)
(define test98
  '(+ (*) (* 5) (* 2 3 4)))

;; Direct arbitrary-argument subtraction: (- a), (- a b), (- a b c d)
(define test99
  '(+ (- 5) (+ (- 10 3) (- 20 5 3 2))))

;; Arbitrary-argument addition with variables
(define test100
  '(let ((a 10) (b 20) (c 30) (d 40))
     (+ a b c d)))

;; First-class apply of + with 0, 1, and N spread args
(define test101
  '(+ (apply + (quote ()))
      (+ (apply + (quote (5)))
         (apply + (quote (1 2 3 4 5))))))

;; First-class apply of + with leading fixed args + spread list
(define test102
  '(apply + 1 2 (cons 3 (cons 4 ()))))

;; First-class apply of * with 0, 1, and N spread args
(define test103
  '(+ (apply * (quote ()))
      (+ (apply * (quote (5)))
         (apply * (quote (2 3 4))))))

;; First-class apply of - with unary negation, binary, and N spread args
(define test104
  '(+ (apply - (quote (5)))
      (+ (apply - (quote (10 3)))
         (apply - 100 20 (quote (15 5))))))

;; Higher-order passing of +, *, and -
(define test105
  '(let ((f +) (g *) (h -))
     (+ (app f 1 2 3 4)
        (+ (app g 2 3 4)
           (app h 20 5 3 2)))))

;; --- call/cc ---------------------------------------------------------------

;; Upward escape: k abandons the pending (+ 10 ...) inside the receiver.
(define test106
  '(+ 1 (call/cc (lambda (k) (+ 10 (k 41))))))

;; A receiver that never uses k returns normally through call/cc.
(define test107
  '(call/cc (lambda (k) (+ 3 4))))

;; Early exit from several compiled frames deep in a recursive search.
(define test108
  '(program
     (define (find-first pred xs)
       (call/cc
        (lambda (return)
          (letrec ((walk (lambda (ys)
                           (if (null? ys)
                               #f
                               (begin
                                 (if (pred (car ys)) (return (car ys)) #f)
                                 (walk (cdr ys)))))))
            (walk xs)))))
     (find-first (lambda (x) (> x 3)) '(1 2 3 4 5))))

;; Re-entry after the capturing call/cc has already returned: v takes the
;; values 0, 10, 20 on successive passes, then 20 + 3.
(define test109
  '(let ((saved (box #f)) (count (box 0)))
     (let ((v (call/cc (lambda (k) (set-box! saved k) 0))))
       (set-box! count (+ (unbox count) 1))
       (if (< (unbox count) 3)
           ((unbox saved) (+ v 10))
           (+ v (unbox count))))))

;; Re-entry from a much shallower stack, with heap pointers live in the
;; captured frames and enough allocation between passes (run with a small
;; heap) that the collector must trace and update the stack copy. Each of
;; the 11 copied deep frames adds (car acc) after returning: 100 + 2..10
;; = 154, plus the value 1 passed back in on the final pass.
(define test110
  '(program
     (define saved (box #f))
     (define count (box 0))
     (define (deep n acc)
       (if (= n 0)
           (call/cc (lambda (k) (set-box! saved k) 0))
           (+ (car acc) (deep (- n 1) (cons n acc)))))
     (define (churn n acc) (if (= n 0) acc (churn (- n 1) (cons n acc))))
     (let ((r (deep 10 (cons 100 '()))))
       (set-box! count (+ (unbox count) 1))
       (let ((junk (churn 60 '())))
         (if (< (unbox count) 4)
             ((unbox saved) (car junk))
             r)))))

;; call/cc as a first-class value.
(define test111
  '(let ((cc call/cc)) (+ 1 (cc (lambda (k) (k 6))))))

;; call/cc in tail position of a self-tail loop captures the loop's
;; caller's continuation.
(define test112
  '(program
     (define (loop n acc)
       (if (= n 0)
           (call-with-current-continuation (lambda (k) (+ acc (k acc))))
           (loop (- n 1) (+ acc n))))
     (loop 10 0)))

;; 0CFA soundness: use's parameter receives both a known lambda and a
;; continuation, so (k 1) must stay an indirect call. Treating it as a
;; known call to the lambda would silently produce 202.
(define test113
  '(program
     (define (use k) (k 1))
     (+ (use (lambda (x) (+ x 100))) (call/cc use))))

;; --- 0CFA soundness ----------------------------------------------------------
;; In each program app1's parameter g receives one closure 0CFA can see
;; directly plus one it can't follow. Resolving (g 1) to the visible lambda
;; would silently yield 202 (or the wrong box contents) instead of the right
;; answer.

;; A closure reaching g through apply.
(define test114
  '(program
     (define (app1 g) (g 1))
     (+ (app1 (lambda (x) (+ x 100)))
        (apply app1 (cons (lambda (x) (+ x 1000)) '())))))

;; A closure stored in a pair and read back out.
(define test115
  '(program
     (define (app1 g) (g 1))
     (+ (app1 (lambda (x) (+ x 100)))
        (app1 (car (cons (lambda (x) (+ x 1000)) '()))))))

;; A closure stored in a vector and read back out.
(define test116
  '(program
     (define (app1 g) (g 1))
     (define v (make-vector 1 (lambda (x) (+ x 1000))))
     (+ (app1 (lambda (x) (+ x 100))) (app1 (vector-ref v 0)))))

;; A box's initial contents count, not only what set-box! stores.
(define test117
  '(let ((b (box (lambda (x) (+ x 1)))))
     (if (= 1 2) (set-box! b (lambda (x) (+ x 100))) #f)
     ((unbox b) 1)))

;; A store through an alias of a box is a store to the same box.
(define test118
  '(let ((b (box #f)))
     (set-box! b (lambda (x) (+ x 1)))
     (let ((b2 b)) (set-box! b2 (lambda (x) (+ x 100))))
     ((unbox b) 1)))

;; Calls made inside mutually recursive letrec members (a group-closures
;; cluster) still flow into their targets' parameters.
(define test119
  '(program
     (define (app1 g) (g 1))
     (define (f)
       (letrec ((ev (lambda (n) (if (= n 0) (app1 (lambda (x) (+ x 1000))) (od (- n 1)))))
                (od (lambda (n) (if (= n 0) 0 (ev (- n 1))))))
         (ev 2)))
     (+ (app1 (lambda (x) (+ x 100))) (f))))

(define test120
  '(letrec ((f (lambda (a b n)
                 (if (= n 0) (+ (* a 10) b) (f b a (- n 1))))))
     (f 1 2 1)))

(define test121
  '(letrec ((f (lambda (a b c n)
                 (if (= n 0)
                     (+ (* a 100) (+ (* b 10) c))
                     (f b c a (- n 1))))))
     (f 1 2 3 1)))

(define test122
  '(letrec ((ev (lambda (a b n)
                  (if (= n 0) (+ (* a 10) b) (od b a (- n 1)))))
            (od (lambda (a b n)
                  (if (= n 0) (+ (* a 10) b) (ev b a (- n 1))))))
     (ev 1 2 3)))

(define test123
  '(letrec ((f (lambda (k n) (if (= n 0) k (f k (- n 1))))))
     (f 7 3)))

(define test124
  '(let ((v 7))
     (car (cdr `(header ,v payload)))))

(define test125
  '(let ((a 1) (b 2))
     (let ((x `(req ,a (opts ,b) done)))
       (+ (car (cdr x))
          (car (cdr (car (cdr (cdr x)))))))))

(define test126
  '(let ((x (cons 2 (cons 3 '()))))
     (car (cdr (cdr `(1 . ,x))))))

(define test127
  '(car (cdr `(1 2 3))))

(define test128
  '(let ((x 5))
     (car (cdr (car (cdr (car (cdr (car (cdr (car (cdr `(a `(b ,(c ,x)))))))))))))))

(define test129
  '(let ((x 4))
     (if (null? (cdr `(,x))) (car `(,x)) 0)))

(define test130
  '(let ((pick (lambda (c) (car (cdr (cdr (if c '(1 2 3) '(1 4 3))))))))
     (+ (pick #t) (pick #f))))

(define test131
  '(let ((f (lambda (a b) (car (cdr (cons a (cons b '())))))))
     (f 1 5)))

(define test132
  '(letrec ((go (lambda (n l)
                  (if (= n 0)
                      (car (cdr l))
                      (go (- n 1) (cons n (cdr l)))))))
     (go 3 (cons 0 (cons 9 '())))))

(define test133
  '(let ((f (lambda (x) (if (pair? x) (car x) 0))))
     (+ (f (cons 7 1)) (f 5))))

(define test134
  '(let ((f (lambda (a) (let ((p (cons a a))) 7))))
     (f 1)))

(define test135
  '(let ((a (cons 1 2)) (b (cons 1 2)))
     (+ (if (eq? a b) 10 0) (if (eq? a a) 1 0))))

(define test136
  '(+ (car (cdr '(1 2 3))) (car (cdr (cdr '(1 2 3))))))

(define test137
  '(let ((second (lambda (x) (car (cdr x))))
         (two (lambda (a b) (cons a (cons b '())))))
     (second (two 1 2))))

(define test138
  '(let ((f (lambda (n)
              (letrec ((go (lambda (i a) (if (= i 0) a (go (- i 1) (+ a i))))))
                (go n 0)))))
     (+ (f 4) (f 3))))

(define test139
  '(let ((g (lambda (h x) (h x)))
         (inc (lambda (y) (+ y 1))))
     (+ (g inc 1) (g inc 5))))

(define test140
  '(letrec ((go (lambda (n l)
                  (if (= n 0)
                      (car (cdr l))
                      (go (- n 1) (cons n (cdr l)))))))
     (go 3 (cons 0 (cons 9 '())))))

(define test141
  '(letrec ((ev (lambda (n l) (if (= n 0) (car l) (od (- n 1) (cdr l)))))
            (od (lambda (n l) (if (= n 0) (car (cdr l)) (ev (- n 1) (cdr l))))))
     (ev 3 (cons 1 (cons 2 (cons 3 (cons 4 (cons 5 '()))))))))

;; Interprocedural summaries: every call passes a pair whose car is 1.
(define test142
  '(letrec ((f (lambda (p k) (if (= k 0) (car p) (+ 1 (f p (- k 1)))))))
     (+ (f (cons 1 2) 3) (f (cons 1 7) 2))))

;; The returned pair always has car 1, whichever branch built it.
(define test143
  '(letrec ((mk (lambda (x) (if (= x 0) (cons 1 2) (cons 1 3)))))
     (+ (car (mk 0)) (car (mk 1)))))

;; Scalar replacement of loop-carried pairs.
(define test144
  '(letrec ((go (lambda (i s)
                (if (= i 10)
                    (+ (car s) (car (cdr s)))
                    (go (+ i 1) (cons (+ (car s) i) (cons (- (car (cdr s)) 1) '())))))))
     (go 0 (cons 0 (cons 100 '())))))

(define test145
  '(letrec ((sum (lambda (p) (+ (car p) (car (cdr p)))))
            (go (lambda (i s acc)
                  (if (= i 5)
                      acc
                      (go (+ i 1) (cons (+ (car s) 1) (cons i '())) (+ acc (sum s)))))))
     (go 0 (cons 1 (cons 2 '())) 0)))

(define test146
  '(letrec ((go (lambda (i s)
                  (if (= i 4)
                      s
                      (go (+ i 1) (cons (+ (car s) i) (cons i '())))))))
     (let ((r (go 0 (cons 0 (cons 0 '())))))
       (let ((both (cons r r)))
         (if (eq? (car both) (cdr both)) (+ (car r) 1000) 0)))))

(define test147
  '(letrec ((go (lambda (i s)
                  (if (= i 6)
                      (+ (car s) (car (cdr s)))
                      (go (+ i 1) (cons i (cdr s)))))))
     (go 0 (cons 0 (cons 7 '())))))

(define test148
  '(letrec ((go (lambda (i s)
                  (if (= i 8)
                      (car s)
                      (if (= (- i (* 2 (- i (- i 0)))) 0)
                          (go (+ i 1) s)
                          (go (+ i 1) (if (< i 4) s (cons (+ (car s) i) (cdr s)))))))))
     (go 0 (cons 1 (cons 2 '())))))

(define test149
  '(letrec ((inner (lambda (j s)
                    (if (= j 3) s (inner (+ j 1) (cons (+ (car s) j) (cons (car (cdr s)) '()))))))
            (outer (lambda (i acc)
                     (if (= i 4)
                         acc
                         (let ((r (inner 0 (cons i (cons acc '())))))
                           (outer (+ i 1) (+ (car r) (car (cdr r)))))))))
     (outer 0 0)))

;; Non-tail calls passing 10 arguments, the last two on the stack. The frame's
;; outgoing area must sit below the saved registers, not over them.
(define test150
  '(letrec ((g (lambda (a b c d e f h i j k)
                 (if (= a 0) (+ j k) (g (- a 1) b c d e f h i j k))))
            (f (lambda (x y z)
                 (let ((r (g 1 x y z x y z x (* y 100) (* z 1000))))
                   (+ r (+ x (+ y z)))))))
     (+ (f 1 2 3) (f 2 1 5))))

(define sample-tests
  (list (cons "Test 1: Simple arithmetic" test1)
        (cons "Test 2: Lambda application" test2)
        (cons "Test 3: Box operations" test3)
        (cons "Test 5: Nested lets" test5)
        (cons "Test 6: Conditional with let" test6)
        (cons "Test 7: Nested conditionals" test7)
        (cons "Test 8: Loop-like pattern (for testing CFG)" test8)
        (cons "Test 9: Closure capture with sequencing in lambda body" test9)
        (cons "Test 10: Nested closures" test10)
        (cons "Test 11: Direct sequencing in lambda body" test11)
        (cons "Test 12: Simple values in if branches" test12)
        (cons "Test 13: Self-recursive letrec" test13)
        (cons "Test 14: Mutually recursive letrec" test14)
        (cons "Test 15: Sequencing in letrec body" test15)
        (cons "Test 16: Self-recursive letrec with accumulator" test16)
        (cons "Test 17: Mutual letrec fallback with incompatible arities" test17)
        (cons "Test 18: Capturing mutual letrec cluster" test18)
        (cons "Test 19: Capturing mutual letrec escape fallback" test19)
        (cons "Test 20: car of a cons cell" test20)
        (cons "Test 21: cdr returns null" test21)
        (cons "Test 22: pair? recognizes pairs" test22)
        (cons "Test 23: null? recognizes the empty list" test23)
        (cons "Test 24: only #f is false" test24)
        (cons "Test 25: Recursive sum over a list" test25)
        (cons "Test 26: Monomorphic closure call for 0CFA" test26)
        (cons "Test 27: Polymorphic closure call fallback" test27)
        (cons "Test 28: Nested closure chain capture" test28)
        (cons "Test 29: Mutual letrec with captured outer state" test29)
        (cons "Test 30: Conditional side effects feed later code" test30)
        (cons "Test 31: Nested pair traversal" test31)
        (cons "Test 32: False selects else branch" test32)
        (cons "Test 33: Captured polymorphic closure fallback" test33)
        (cons "Test 34: Self-tail letrec returns captured closure" test34)
        (cons "Test 35: Pair GC stress with transient boxes" test35)
        (cons "Test 36: Closure GC stress with nested captures" test36)
        (cons "Test 37: Top-level define feeds later forms" test37)
        (cons "Test 38: Top-level globals support forward references" test38)
        (cons "Test 39: Top-level begin flattens into file scope" test39)
        (cons "Test 40: Nested lambdas read globals" test40)
        (cons "Test 41: Global roots survive GC" test41)
        (cons "Test 42: Caller roots survive allocating direct calls" test42)
        (cons "Test 43: Caller roots survive allocating closure calls" test43)
        (cons "Test 44: Forced GC cycle with transient allocations" test44)
        (cons "Test 45: Eight-parameter lambda application" test45)
        (cons "Test 46: car/cdr/cons after builtin canonicalization" test46)
        (cons "Test 47: car as first-class value" test47)
        (cons "Test 48: direct car rewrite to unsafe-car" test48)
        (cons "Test 49: pair?-guarded car rewrite" test49)
        (cons "Test 50: conservative join keeps safe car" test50)
        (cons "Test 51: internal-only step enables back-edge unsafe-car" test51)
        (cons "Test 52: three-way mutual recursion requires two analysis iterations" test52)
        (cons "Test 53: constant folding eliminates mul" test53)
        (cons "Test 54: dead write elimination removes unused add" test54)
        (cons "Test 55: safe arithmetic optimized for literal fixnums" test55)
        (cons "Test 56: safe arithmetic optimized via let-bound literal" test56)
        (cons "Test 57: safe arithmetic preserved for car result" test57)
        (cons "Test 58: safe arithmetic of safe arithmetic result optimized" test58)
        (cons "Test 59: basic make-vector and vector-ref" test59)
        (cons "Test 60: vector-set! mutation and readback" test60)
        (cons "Test 61: vector-length returns element count" test61)
        (cons "Test 62: vector? predicate" test62)
        (cons "Test 63: nested vectors" test63)
        (cons "Test 64: vector-ref as first-class value" test64)
        (cons "Test 65: vector GC stress" test65)
        (cons "Test 66: letrec with non-lambda constants" test66)
        (cons "Test 67: lambda letrec captures non-lambda binding" test67)
        (cons "Test 68: non-lambda letrec init returns closure" test68)
        (cons "Test 69: non-uniform arity cluster" test69)
        (cons "Test 70: per-member capture subsets (g path)" test70)
        (cons "Test 71: per-member capture subsets (f base path)" test71)
        (cons "Test 72: quoted symbol literal" test72)
        (cons "Test 73: eq? on quoted symbols" test73)
        (cons "Test 74: dynamic eq? symbol dispatch" test74)
        (cons "Test 75: symbol? predicate" test75)
        (cons "Test 76: car of quoted list" test76)
        (cons "Test 77: pair? and traversal of quoted list" test77)
        (cons "Test 78: quoted list of fixnums" test78)
        (cons "Test 79: quoted structure is constructed once (eq? identity)" test79)
        (cons "Test 80: recursion over quoted list" test80)
        (cons "Test 81: named let loop (surface)" test81)
        (cons "Test 82: cond dispatch with define sugar (surface)" test82)
        (cons "Test 83: and/or/not (surface)" test83)
        (cons "Test 84: internal defines (surface)" test84)
        (cons "Test 85: case dispatch (surface)" test85)
        (cons "Test 86: let* sequential bindings (surface)" test86)
        (cons "Test 87: cond arrow clauses (surface)" test87)
        (cons "Test 88: two-armed if (surface)" test88)
        (cons "Test 89: alist lookup over dotted quoted data (surface)" test89)
        (cons "Test 90: when/unless (surface)" test90)
        (cons "Test 91: variadic lambda, known-call fast path" test91)
        (cons "Test 92: variadic lambda, indirect call" test92)
        (cons "Test 93: all-rest lambda" test93)
        (cons "Test 94: apply spreads a list onto a variadic target" test94)
        (cons "Test 95: minimal variadic known-call (no other indirect calls)" test95)
        (cons "Test 96: cluster fallback dispatch chain with two externally-callable members" test96)
        (cons "Test 97: direct arbitrary-argument addition" test97)
        (cons "Test 98: direct arbitrary-argument multiplication" test98)
        (cons "Test 99: direct arbitrary-argument subtraction" test99)
        (cons "Test 100: arbitrary-argument addition with variables" test100)
        (cons "Test 101: first-class apply of +" test101)
        (cons "Test 102: first-class apply of + with leading fixed args" test102)
        (cons "Test 103: first-class apply of *" test103)
        (cons "Test 104: first-class apply of -" test104)
        (cons "Test 105: higher-order passing of +, *, and -" test105)
        (cons "Test 106: call/cc upward escape" test106)
        (cons "Test 107: call/cc normal return" test107)
        (cons "Test 108: call/cc early exit from recursive search" test108)
        (cons "Test 109: call/cc re-entry after return" test109)
        (cons "Test 110: call/cc re-entry with GC over the stack copy" test110)
        (cons "Test 111: first-class call/cc" test111)
        (cons "Test 112: call/cc in tail position" test112)
        (cons "Test 113: continuation flow in 0CFA" test113)
        (cons "Test 114: 0CFA closure escaping through apply" test114)
        (cons "Test 115: 0CFA closure escaping through a pair" test115)
        (cons "Test 116: 0CFA closure escaping through a vector" test116)
        (cons "Test 117: 0CFA box initial contents" test117)
        (cons "Test 118: 0CFA box aliasing" test118)
        (cons "Test 119: 0CFA flows inside letrec group members" test119)
        (cons "Test 120: self tail call swaps its params" test120)
        (cons "Test 121: self tail call rotates its params" test121)
        (cons "Test 122: cluster members pass swapped args" test122)
        (cons "Test 123: loop leaves a param untouched" test123)
        (cons "Test 124: quasiquote with one unquote" test124)
        (cons "Test 125: quasiquote with nested list structure" test125)
        (cons "Test 126: quasiquote with dotted unquote" test126)
        (cons "Test 127: fully static quasiquote" test127)
        (cons "Test 128: nested quasiquote levels" test128)
        (cons "Test 129: quasiquote of a one-element list" test129)
        (cons "Test 130: join of two quoted lists, then caddr" test130)
        (cons "Test 131: car of cdr of a consed list" test131)
        (cons "Test 132: loop that keeps a known tail" test132)
        (cons "Test 133: branch refinement then car" test133)
        (cons "Test 134: dead allocation" test134)
        (cons "Test 135: eq? on distinct equal-shaped allocations" test135)
        (cons "Test 136: car and cdr of a quoted list" test136)
        (cons "Test 137: accessor and constructor inlined into the caller" test137)
        (cons "Test 138: inlining a callee that loops" test138)
        (cons "Test 139: inlining a callee that tail-calls an unknown closure" test139)
        (cons "Test 140: single-use letrec loop becomes a loop of the caller" test140)
        (cons "Test 141: mutually tail-recursive local functions with a known start" test141)
        (cons "Test 142: parameter shape joined over the call sites of a recursive function" test142)
        (cons "Test 143: return shape of a function" test143)
        (cons "Test 144: loop-carried list record, rebuilt each step" test144)
        (cons "Test 145: record passed to a procedure inside the loop" test145)
        (cons "Test 146: identity of the materialized record" test146)
        (cons "Test 147: record sharing its tail across iterations" test147)
        (cons "Test 148: record passed through unchanged on some branches" test148)
        (cons "Test 149: record carried by an inner loop" test149)
        (cons "Test 150: calls with stack arguments" test150)))

(define named-tests
  ;; These are runnable end-to-end regression cases. test6 and test7 stay as
  ;; sample-only compiler exercises because they reference a free x.
  (list (cons 'test1 test1)
        (cons 'test2 test2)
        (cons 'test3 test3)
        (cons 'test5 test5)
        (cons 'test8 test8)
        (cons 'test9 test9)
        (cons 'test10 test10)
        (cons 'test11 test11)
        (cons 'test12 test12)
        (cons 'test13 test13)
        (cons 'test14 test14)
        (cons 'test15 test15)
        (cons 'test16 test16)
        (cons 'test17 test17)
        (cons 'test18 test18)
        (cons 'test19 test19)
        (cons 'test20 test20)
        (cons 'test21 test21)
        (cons 'test22 test22)
        (cons 'test23 test23)
        (cons 'test24 test24)
        (cons 'test25 test25)
        (cons 'test26 test26)
        (cons 'test27 test27)
        (cons 'test28 test28)
        (cons 'test29 test29)
        (cons 'test30 test30)
        (cons 'test31 test31)
        (cons 'test32 test32)
         (cons 'test33 test33)
         (cons 'test34 test34)
         (cons 'test35 test35)
         (cons 'test36 test36)
         (cons 'test37 test37)
          (cons 'test38 test38)
         (cons 'test39 test39)
         (cons 'test40 test40)
         (cons 'test41 test41)
          (cons 'test42 test42)
          (cons 'test43 test43)
          (cons 'test44 test44)
          (cons 'test45 test45)
          (cons 'test46 test46)
          (cons 'test47 test47)
          (cons 'test48 test48)
          (cons 'test49 test49)
          (cons 'test50 test50)
          (cons 'test51 test51)
          (cons 'test52 test52)
          (cons 'test53 test53)
          (cons 'test54 test54)
          (cons 'test55 test55)
          (cons 'test56 test56)
         (cons 'test57 test57)
         (cons 'test58 test58)
         (cons 'test59 test59)
         (cons 'test60 test60)
         (cons 'test61 test61)
         (cons 'test62 test62)
         (cons 'test63 test63)
         (cons 'test64 test64)
         (cons 'test65 test65)
         (cons 'test66 test66)
         (cons 'test67 test67)
         (cons 'test68 test68)
         (cons 'test69 test69)
         (cons 'test70 test70)
         (cons 'test71 test71)
         (cons 'test72 test72)
         (cons 'test73 test73)
         (cons 'test74 test74)
         (cons 'test75 test75)
         (cons 'test76 test76)
         (cons 'test77 test77)
         (cons 'test78 test78)
         (cons 'test79 test79)
         (cons 'test80 test80)
         (cons 'test81 test81)
         (cons 'test82 test82)
         (cons 'test83 test83)
         (cons 'test84 test84)
         (cons 'test85 test85)
         (cons 'test86 test86)
         (cons 'test87 test87)
         (cons 'test88 test88)
         (cons 'test89 test89)
         (cons 'test90 test90)
         (cons 'test91 test91)
         (cons 'test92 test92)
         (cons 'test93 test93)
         (cons 'test94 test94)
         (cons 'test95 test95)
         (cons 'test96 test96)
         (cons 'test97 test97)
         (cons 'test98 test98)
         (cons 'test99 test99)
         (cons 'test100 test100)
         (cons 'test101 test101)
         (cons 'test102 test102)
         (cons 'test103 test103)
         (cons 'test104 test104)
         (cons 'test105 test105)
         (cons 'test106 test106)
         (cons 'test107 test107)
         (cons 'test108 test108)
         (cons 'test109 test109)
         (cons 'test110 test110)
         (cons 'test111 test111)
         (cons 'test112 test112)
         (cons 'test113 test113)
         (cons 'test114 test114)
         (cons 'test115 test115)
         (cons 'test116 test116)
         (cons 'test117 test117)
         (cons 'test118 test118)
         (cons 'test119 test119)
         (cons 'test120 test120)
         (cons 'test121 test121)
         (cons 'test122 test122)
         (cons 'test123 test123)
         (cons 'test124 test124)
         (cons 'test125 test125)
         (cons 'test126 test126)
         (cons 'test127 test127)
         (cons 'test128 test128)
         (cons 'test129 test129)
         (cons 'test130 test130)
         (cons 'test131 test131)
         (cons 'test132 test132)
         (cons 'test133 test133)
         (cons 'test134 test134)
         (cons 'test135 test135)
         (cons 'test136 test136)
         (cons 'test137 test137)
         (cons 'test138 test138)
         (cons 'test139 test139)
         (cons 'test140 test140)
         (cons 'test141 test141)
         (cons 'test142 test142)
         (cons 'test143 test143)
         (cons 'test144 test144)
         (cons 'test145 test145)
         (cons 'test146 test146)
         (cons 'test147 test147)
         (cons 'test148 test148)
         (cons 'test149 test149)
         (cons 'test150 test150)))

(define (lookup-named-test name)
  (let ((binding (assoc name named-tests)))
    (if binding
        (cdr binding)
        (error "Unknown test name" name))))

(define (write-named-aarch64-program name path)
  (write-aarch64-program (lookup-named-test name) path))

(define (run-sample-tests)
  (let loop ((rest sample-tests) (first? #t))
    (if (null? rest)
        'done
        (begin
          (display (if first? "\n" "\n\n"))
          (display (car (car rest)))
          (newline)
          (compile-program (cdr (car rest)))
          (loop (cdr rest) #f)))))
