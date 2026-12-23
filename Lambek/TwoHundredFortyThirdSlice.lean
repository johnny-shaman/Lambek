import Lambek.TwoHundredFortySecondSlice

-- Lambek, two-hundred-forty-third slice (2026-12-23)
-- Round trip induction step: bin and app.
namespace Lambek

/-- Bin round trip shape. -/
theorem bin_round_trip (op : String) (a b : STree) :
    treeSign (.bin op a b)
      = treeSign a ++ " " ++ op ++ " " ++ treeSign b := rfl

/-- App round trip shape. -/
theorem app_round_trip (f a : STree) :
    treeSign (.app f a) = treeSign f ++ " " ++ treeSign a := rfl

end Lambek
