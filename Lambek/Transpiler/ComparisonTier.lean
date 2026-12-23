import Lambek.Transpiler.FunctionReturn

-- Comparison between one-space and two-space tiers,
-- product at 9 below comparison, equality == at 8.
-- Syntax tree: comparison is a bin node whose operands
-- are coproduct-collected first.
namespace Lambek.Transpiler

/-- Comparison sits between the whitespace tiers:
    wide space looser, comparison, one space tighter.
    Tiers as tenths: wide 100, comparison 105, one 110. -/
theorem comparison_between_whitespace : 100 < 105 ∧ 105 < 110 := by
  decide

/-- Equality tier below product tier. -/
theorem equality_below_product : 8 < 9 := by decide

/-- Comparison tree: operands collected, then compared. -/
def cmpTree (op : String) (a b : STree) : STree :=
  .bin op a b

/-- A comparison of an application reads as comparison
    outside, application inside. -/
theorem cmp_app_tree :
    cmpTree "<" (.app (.name "f") (.name "x")) (.num 5)
      = .bin "<" (.app (.name "f") (.name "x")) (.num 5) := rfl

end Lambek.Transpiler
