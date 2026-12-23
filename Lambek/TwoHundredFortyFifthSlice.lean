import Lambek.TwoHundredFortyFourthSlice

-- Lambek, two-hundred-forty-fifth slice (2026-12-23)
-- Guard round trip step.
namespace Lambek

/-- Guard round trip shape. -/
theorem guard_round_trip (c a b : STree) :
    treeSign (.guard c a b)
      = treeSign c ++ " : " ++ treeSign a ++ " / " ++ treeSign b := rfl

end Lambek
