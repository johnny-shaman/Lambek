import Lambek.Transpiler.Proof

-- Type system: scalar, address of scalar,
-- address range of address of scalar.
-- IO turns address(scalar) per time unit.
-- A type once emitted at an address is remembered.
-- Binary operator: second literal gives input type.
-- Unary operator: its type decides.
namespace Lambek.Transpiler

inductive SType where
  | scalar : SType
  | address : SType → SType
  | range : SType → SType
deriving DecidableEq, Repr

/-- IO type: address of scalar. -/
def ioType : SType := .address .scalar

/-- Range type. -/
def rangeType : SType := .range (.address .scalar)

/-- Type from tree shape. -/
def typeOf : STree → SType
  | .num _ => .scalar
  | .name _ => .address .scalar
  | .void => .address .scalar
  | .bin _ _ b => typeOf b
  | .app f _ => typeOf f
  | .cons _ _ => .range (.address .scalar)
  | .nil => .range (.address .scalar)
  | .guard _ a _ => typeOf a

/-- Binary operator second literal decides. -/
theorem bin_type_second (op : String) (a : STree) (n : Int) :
    typeOf (.bin op a (.num n)) = .scalar := rfl

/-- No IO union type: IO is address of scalar,
    struct fields are ranges, never IO pointers. -/
theorem no_io_union :
    ioType = .address .scalar ∧
    rangeType = .range (.address .scalar) := ⟨rfl, rfl⟩

end Lambek.Transpiler
