import Lambek.Transpiler.FunctionReturn

-- Comparison at 10, coproduct range 10.1 to 10.99,
-- product at 9 below comparison, equality == at 8.
-- Syntax tree: comparison is a bin node whose operands
-- are coproduct-collected first.
namespace Lambek.Transpiler

/-- Product tier below comparison tier. -/
theorem product_below_comparison : 9 < 10 := by decide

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
