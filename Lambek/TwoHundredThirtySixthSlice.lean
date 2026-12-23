import Lambek.TwoHundredThirtyFifthSlice

-- Lambek, two-hundred-thirty-sixth slice (2026-12-23)
-- Widen the tree parser: arithmetic and application.
namespace Lambek

/-- Arithmetic parses generally. -/
theorem parse_arith_tree :
    lexParse "a + b * c"
      = some (.bin "+" (.name "a") (.bin "*" (.name "b") (.name "c"))) := by
  native_decide

end Lambek
