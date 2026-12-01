#ifndef HOP_RUNTIME_H
#define HOP_RUNTIME_H

#include <stdint.h>

typedef int64_t hop_value;

typedef struct {
    uint64_t frame_slots;
    uint64_t stack_size;
} hop_gc_frame_desc;

/*
 * Runtime value representation
 * ----------------------------
 *
 * Every Scheme value is carried in a 64-bit hop_value. The runtime uses the
 * low three bits as a tag:
 *
 *   xxx...xxx000  fixnum immediate
 *   ptr......001  pair pointer
 *   ptr......010  box pointer
 *   ptr......011  closure pointer
 *   ptr......100  vector pointer
 *   idx......101  symbol immediate
 *   ptr......110  continuation pointer (internal; see hop_callcc)
 *
 * Fixnums are stored by shifting the signed integer left by
 * HOP_FIXNUM_SHIFT. Heap objects are allocated at aligned addresses, so their
 * low tag bits are available; hop_tag_pointer installs the object tag and
 * hop_untag_pointer removes it before dereferencing.
 *
 * Symbols are immediates, not heap objects: the compiler hashes each symbol's
 * print name to a deterministic 61-bit value and encodes that hash shifted
 * left by HOP_FIXNUM_SHIFT with the symbol tag installed. Two symbols are
 * eq? exactly when their encoded words are equal, which -- because the hash
 * is a fixed function of the name rather than a table position -- holds even
 * across independently compiled files, and the collector never needs to
 * trace them. The compiler emits hop_symbol_count/hop_symbol_hashes/
 * hop_symbol_name_ptrs alongside the generated code purely so the runtime
 * can recover a symbol's printed name (hash -> name); that table plays no
 * part in symbol identity.
 *
 * Some values are represented as tagged immediates rather than pointers:
 *
 *   HOP_NULL   = ()
 *   HOP_FALSE  = #f
 *   HOP_TRUE   = #t
 *
 * Conditionals treat only HOP_FALSE as false. HOP_NULL and HOP_TRUE are both
 * truthy, and all tagged pointers and fixnums are truthy as well.
 *
 * Top-level (define ...) bindings are not slots in a shared array either:
 * each one is its own individually labeled, statically allocated cell (see
 * (hop pass lower)'s global-cell-label and (hop backend)'s
 * emit-global-cells), addressed directly like a C extern global. The GC
 * still needs to find every one of them, so the compiler also emits a
 * hop_global_roots pointer array (one entry per cell, see emit-global-roots)
 * alongside hop_global_root_count.
 */
#define HOP_FIXNUM_SHIFT 3
#define HOP_TAG_MASK 7

#define HOP_PAIR_TAG 1
#define HOP_BOX_TAG 2
#define HOP_CLOSURE_TAG 3
#define HOP_VECTOR_TAG 4
#define HOP_SYMBOL_TAG 5
/*
 * Never user-visible: a continuation object is only ever referenced from
 * env slot 0 of the closure hop_callcc hands to Scheme code, which is what
 * user code actually sees and calls.
 */
#define HOP_CONT_TAG 6

#define HOP_NULL 20
#define HOP_FALSE 36
#define HOP_TRUE 52
#define HOP_UNINITIALIZED 68

static inline hop_value hop_encode_fixnum(int64_t value) {
    return (hop_value)(value << HOP_FIXNUM_SHIFT);
}

static inline int64_t hop_decode_fixnum(hop_value value) {
    return value >> HOP_FIXNUM_SHIFT;
}

static inline int hop_is_fixnum(hop_value value) {
    return (value & HOP_TAG_MASK) == 0;
}

static inline int hop_has_tag(hop_value value, int64_t tag) {
    return (value & HOP_TAG_MASK) == tag;
}

static inline hop_value hop_tag_pointer(void *ptr, int64_t tag) {
    return (hop_value)((uintptr_t)ptr | (uintptr_t)tag);
}

static inline void *hop_untag_pointer(hop_value value) {
    return (void *)((uintptr_t)value & ~((uintptr_t)HOP_TAG_MASK));
}

extern void *hop_gc_top_frame;
extern uint64_t hop_global_root_count;
extern hop_value *hop_global_roots[];
extern uint64_t hop_symbol_count;
extern uint64_t hop_symbol_hashes[];
extern const char *hop_symbol_name_ptrs[];

static inline hop_value hop_encode_symbol(uint64_t index) {
    return (hop_value)((index << HOP_FIXNUM_SHIFT) | HOP_SYMBOL_TAG);
}

static inline uint64_t hop_decode_symbol(hop_value value) {
    return ((uint64_t)value) >> HOP_FIXNUM_SHIFT;
}

const char *hop_symbol_name(hop_value value);

hop_value hop_alloc_box(hop_value value);
hop_value hop_alloc_pair(hop_value car, hop_value cdr);
hop_value hop_car(hop_value pair_value);
hop_value hop_cdr(hop_value pair_value);
hop_value hop_alloc_vector(hop_value length, hop_value fill);
hop_value hop_alloc_vector_of(int64_t count, hop_value *elements);
hop_value hop_vector_length(hop_value vec_value);
hop_value hop_vector_ref(hop_value vec_value, hop_value index);
hop_value hop_vector_set(hop_value vec_value, hop_value index, hop_value new_value);
/*
 * arity is the closure's user-facing, exact fixed-argument count (captured
 * env vars are not counted -- those never travel through a caller-supplied
 * argument list). It is recorded so that hop_call_N/hop_apply can validate
 * an indirect call site's argument count at run time, when the compiler
 * cannot prove the call target (and hence its arity) statically -- see
 * hop_call_N below and (hop pass cfa)'s rewrite-known-calls, which performs
 * the equivalent check at compile time whenever the target *is* provably
 * known.
 */
hop_value hop_alloc_closure_0(void *code, int64_t arity);
hop_value hop_alloc_closure_1(void *code, hop_value env0, int64_t arity);
hop_value hop_alloc_closure_2(void *code, hop_value env0, hop_value env1, int64_t arity);
hop_value hop_alloc_closure_3(void *code, hop_value env0, hop_value env1, hop_value env2, int64_t arity);
hop_value hop_alloc_closure_n(void *code, int64_t count, hop_value *envs, int64_t arity);
/*
 * A variadic closure's underlying native function is an ordinary
 * fixed-arity function of (env-vars... fixed-params... rest-param): the
 * rest-list is always built by the *caller* before the call (see
 * hop_call_N and hop_apply below), never by the callee. k is the
 * user-facing fixed-argument count (captured env vars are not counted --
 * those never travel through a caller-supplied argument list).
 */
hop_value hop_alloc_closure_variadic(void *code, int64_t k, int64_t count, hop_value *envs);
hop_value hop_call_0(hop_value closure_value);
hop_value hop_call_1(hop_value arg0, hop_value closure_value);
hop_value hop_call_2(hop_value arg0, hop_value arg1, hop_value closure_value);
hop_value hop_call_3(hop_value arg0, hop_value arg1, hop_value arg2, hop_value closure_value);
hop_value hop_call_4(hop_value arg0, hop_value arg1, hop_value arg2, hop_value arg3, hop_value closure_value);
hop_value hop_call_5(hop_value arg0, hop_value arg1, hop_value arg2, hop_value arg3, hop_value arg4, hop_value closure_value);
hop_value hop_call_6(hop_value arg0, hop_value arg1, hop_value arg2, hop_value arg3, hop_value arg4, hop_value arg5, hop_value closure_value);
hop_value hop_call_7(hop_value arg0, hop_value arg1, hop_value arg2, hop_value arg3, hop_value arg4, hop_value arg5, hop_value arg6, hop_value closure_value);
hop_value hop_call_bundled(hop_value arg0, hop_value arg1, hop_value arg2, hop_value arg3, hop_value arg4, hop_value arg5, hop_value arg6, hop_value bundle);
hop_value hop_tail_call_0(hop_value closure_value);
hop_value hop_tail_call_1(hop_value arg0, hop_value closure_value);
hop_value hop_tail_call_2(hop_value arg0, hop_value arg1, hop_value closure_value);
hop_value hop_tail_call_3(hop_value arg0, hop_value arg1, hop_value arg2, hop_value closure_value);
hop_value hop_tail_call_4(hop_value arg0, hop_value arg1, hop_value arg2, hop_value arg3, hop_value closure_value);
hop_value hop_tail_call_5(hop_value arg0, hop_value arg1, hop_value arg2, hop_value arg3, hop_value arg4, hop_value closure_value);
hop_value hop_tail_call_6(hop_value arg0, hop_value arg1, hop_value arg2, hop_value arg3, hop_value arg4, hop_value arg5, hop_value closure_value);
hop_value hop_tail_call_bundled(hop_value arg0, hop_value arg1, hop_value arg2, hop_value arg3, hop_value arg4, hop_value arg5, hop_value arg6, hop_value bundle);
hop_value hop_tail_call_7(hop_value arg0, hop_value arg1, hop_value arg2, hop_value arg3, hop_value arg4, hop_value arg5, hop_value arg6, hop_value closure_value);

/*
 * apply's argument count is only known once the spread list is walked at
 * run time -- even when its target closure is statically known, the
 * compiler can never resolve apply to a fixed-argc direct call the way an
 * ordinary application can (see (hop pass cfa)'s known-call rewriting).
 * leading_list holds any leading fixed arguments already consed into an
 * ordinary list at the call site; list_arg is apply's final, user-supplied
 * spread argument and must be a proper list.
 */
hop_value hop_apply(hop_value closure_value, hop_value leading_list, hop_value list_arg);

/*
 * First-class, re-entrant continuations (call/cc), implemented by copying
 * the native stack between hop_run's frame and hop_callcc's own frame into
 * a heap object, and copying it back (to the very same addresses) when the
 * continuation is invoked -- see the "Continuations" section of runtime.c.
 *
 * hop_run must be the only way compiled code is entered: it records the
 * stack base every capture copies up to. hop_callcc is call/cc itself; the
 * compiler lowers (call/cc f) to a plain 1-argument call to it.
 */
hop_value hop_run(hop_value (*entry)(void));
hop_value hop_callcc(hop_value f);

hop_value hop_safe_add(hop_value a, hop_value b);
hop_value hop_safe_sub(hop_value a, hop_value b);
hop_value hop_safe_mul(hop_value a, hop_value b);
hop_value hop_safe_eq (hop_value a, hop_value b);
hop_value hop_safe_lt (hop_value a, hop_value b);
hop_value hop_safe_gt (hop_value a, hop_value b);

#endif
