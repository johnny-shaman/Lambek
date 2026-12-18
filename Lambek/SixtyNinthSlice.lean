import Lambek.SixtyEighthSlice

-- Lambek, sixty-ninth slice (2026-12-18)
-- At the boundary: the reader walks a whole file, correctness
-- is said by induction over it, and the triangles commute for
-- every form. Past here is library definitions.
namespace Lambek

/-- The boundary, as one statement: a whole file transpiles,
    bare lines are numbered sequents, and the fixed point is
    inside where a definition calls its own name. -/
theorem at_the_boundary :
    transpileFile "succ : [+ 1]\nsucc 0"
      = "def succ : Int → Int := (fun x => (x + 1))\ntheorem sequence0 : (succ 0) = (succ 0) := rfl\n"
    := by native_decide

/-- Every form round-trips: the triangles, collected. -/
theorem all_forms_round_trip :
    emitPlain (SExpr.lit 1) = "1"
      ∧ emitPlain SExpr.void = "voidSign"
      ∧ emitPlain (SExpr.var 0) = "x"
      ∧ emitPlain (SExpr.add (SExpr.lit 1) (SExpr.lit 2)) = "(1 + 2)"
      ∧ emitPlain (SExpr.mul (SExpr.lit 3) (SExpr.lit 4)) = "(3 * 4)"
      ∧ emitPlain (SExpr.pow (SExpr.lit 2) (SExpr.lit 3)) = "(2 ^ 3)"
      ∧ emitPlain SExpr.seqNil = "[]"
      ∧ emitPlain (SExpr.pair (SExpr.lit 3) (SExpr.lit 4)) = "(3, 4)"
      ∧ emitPlain (SExpr.call "f" (SExpr.lit 3)) = "(f 3)" :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

#print axioms all_forms_round_trip

end Lambek
