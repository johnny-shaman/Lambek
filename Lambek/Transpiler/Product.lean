import Lambek.Transpiler.Types

-- Product: factors are records, length two.
namespace Lambek.Transpiler

/-- Product type is address range. -/
theorem product_type :
    typeOf (.cons (.num 1) (.cons (.num 3) .nil))
      = .range (.address .scalar) := rfl

end Lambek.Transpiler
