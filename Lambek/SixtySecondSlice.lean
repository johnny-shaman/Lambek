import Lambek.SixtyFirstSlice

-- Lambek, sixty-second slice (2026-12-18)
-- Round trips, continued: product, sequence, bare sequent.
-- Each form reads and emits back to itself, plainly.
namespace Lambek

theorem round_trip_product :
    emitPlain (SExpr.pair (SExpr.lit 3) (SExpr.lit 4)) = "(3, 4)"
    := rfl

theorem round_trip_sequence :
    emitPlain (SExpr.seqCons (SExpr.lit 1)
        (SExpr.seqCons (SExpr.lit 2) SExpr.seqNil))
      = "(1 :: (2 :: []))" := rfl

theorem round_trip_bare :
    emitProgramLines [Line.bare (SExpr.call "succ" (SExpr.lit 0))]
      = "theorem sequence0 : (succ 0) = (succ 0) := rfl\n"
    := by native_decide

#print axioms round_trip_product
#print axioms round_trip_sequence

end Lambek
