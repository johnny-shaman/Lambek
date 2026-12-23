import Lambek.TwoHundredFortyThirdSlice

-- Lambek, two-hundred-forty-fourth slice (2026-12-23)
-- Guard and cons round trip steps.
namespace Lambek

/-- Cons round trip shape. -/
theorem cons_round_trip (a b : STree) :
    treeSign (.cons a b)
      = "[" ++ treeSign a ++ ", " ++ treeSign b ++ "]" := rfl

end Lambek
