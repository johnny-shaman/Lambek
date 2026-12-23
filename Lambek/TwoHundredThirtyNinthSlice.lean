import Lambek.TwoHundredThirtyEighthSlice

-- Lambek, two-hundred-thirty-ninth slice (2026-12-23)
-- General pipeline uses the general parser.
namespace Lambek

/-- Sign to Lean via general parser. -/
def signToLeanGen (text : String) : Option String :=
  (parseGen 100 (tokenize 1000 text.toList)).map emitTree

/-- Bracket pipeline. -/
theorem bracket_pipeline :
    signToLeanGen "[a, 0]" = some "[a, 0]" := by native_decide

end Lambek
