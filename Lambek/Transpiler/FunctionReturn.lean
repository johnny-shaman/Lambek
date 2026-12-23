import Lambek.Transpiler.Product

-- Function-returning call: take all seats up front,
-- or force with @f ... where syntax fixes the seats.
namespace Lambek.Transpiler

/-- App type follows the function seat. -/
theorem app_type (f a : STree) :
    typeOf (.app f a) = typeOf f := rfl

end Lambek.Transpiler
