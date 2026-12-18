import Lambek.SixtyFifthSlice

-- Lambek, sixty-sixth slice (2026-12-18)
-- Toward the boundary: triangles for the remaining forms —
-- call, var, seqNil. Each round trip agrees plainly.
namespace Lambek

theorem round_trip_call :
    emitPlain (SExpr.call "f" (SExpr.lit 3)) = "(f 3)" := rfl

theorem round_trip_var :
    emitPlain (SExpr.var 0) = "x" := rfl

theorem round_trip_seq_nil :
    emitPlain SExpr.seqNil = "[]" := rfl

#print axioms round_trip_call
#print axioms round_trip_var
#print axioms round_trip_seq_nil

end Lambek
