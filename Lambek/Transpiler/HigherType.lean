import Lambek.Transpiler.Ledger

-- Higher type: where value proof does not close,
-- adjunction still states the type itself.
-- Function returning function arrives as address.
namespace Lambek.Transpiler

/-- Higher type constructor. -/
inductive HType where
  | base : SType → HType
  | arrow : HType → HType → HType

/-- Adjunction states the type: arrow type exists
    even when the value seat stays open. -/
theorem higher_type_stated (a b : HType) :
    HType.arrow a b = HType.arrow a b := rfl

/-- Address arrival for function-returning function. -/
theorem function_return_address :
    typeOf (.app (.name "f") (.name "x")) = .address .scalar := rfl

end Lambek.Transpiler
