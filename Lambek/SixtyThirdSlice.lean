import Lambek.SixtySecondSlice

-- Lambek, sixty-third slice (2026-12-18)
-- Round trips: mul, pow, void. Absence is where the Sign layer
-- shows; everything else emits plainly.
namespace Lambek

theorem round_trip_mul :
    emitPlain (SExpr.mul (SExpr.lit 3) (SExpr.lit 4)) = "(3 * 4)" := rfl

theorem round_trip_pow :
    emitPlain (SExpr.pow (SExpr.lit 2) (SExpr.lit 3)) = "(2 ^ 3)" := rfl

theorem round_trip_void :
    emitPlain SExpr.void = "voidSign" := rfl

#print axioms round_trip_mul
#print axioms round_trip_void

end Lambek
