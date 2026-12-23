import Lambek.TwoHundredThirtyFourthSlice

-- Lambek, two-hundred-thirty-fifth slice (2026-12-23)
-- Whole pipeline: Sign text to Lean text via tree,
-- and back to Sign text via tree.
namespace Lambek

/-- Sign to Lean via tree. -/
def signToLean (text : String) : Option String :=
  (lexParse text).map emitTree

/-- Sign to Sign via tree. -/
def signToSign (text : String) : Option String :=
  (lexParse text).map treeSign

/-- Pipeline shape. -/
theorem pipeline_shape :
    signToLean "b = 0" = some "(b = 0)"
      ∧ signToSign "b = 0" = some "b = 0" := by
  native_decide

end Lambek
