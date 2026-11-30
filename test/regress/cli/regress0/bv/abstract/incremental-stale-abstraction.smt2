; COMMAND-LINE: --bv-abstraction --bv-abstraction-size=3 --incremental --debug-check-models
; COMMAND-LINE: --bv-abstraction --bv-abstraction-size=3 --incremental --debug-check-models --bv-solver=bitblast-internal
; EXPECT: sat
; EXPECT: sat
; Abstractions are reused across user contexts, but only the ones that occur
; in facts asserted in the current user context may be refined. The abstraction
; of (bvurem n d) is introduced in the first query. After the pop, `d` does not
; occur in any assertion anymore and is eliminated by the substitution
; d -> m. Refining the stale abstraction in the second query would add
; refinement lemmas over `d` whose atoms are inconsistent with the model, where
; the value of `d` is the value of `m`.
(set-logic QF_BV)
(declare-const n (_ BitVec 8))
(declare-const d (_ BitVec 8))
(declare-const m (_ BitVec 8))
(push 1)
(assert (= (bvurem n d) #x03))
(assert (bvugt d #x04))
(check-sat)
(pop 1)
(assert (= d m))
(assert (bvugt n #x10))
(assert (bvugt m #x05))
(assert (bvult m #x08))
(assert (= (bvmul n m) #x0e))
(check-sat)
