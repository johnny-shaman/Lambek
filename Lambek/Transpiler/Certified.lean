import Lambek.Transpiler.SayType

-- Inside Lambek, an implementation is not accompanied by a
-- separate proof story. The implementation tree and the proof
-- obligations travel as one term: both round trips and the
-- return type must be supplied to construct a Certified value.
-- Shapes that cannot supply them stay outside this gate and
-- remain named in the ledger; they are not silently certified.
namespace Lambek.Transpiler

/-- Seat context: where a vessel stands, or does not.
    Whole receive at rest position 0 is identity. Factor and
    positive rest seats keep the vessel. A single bracket is
    grouping and adds no vessel node. -/
inductive SeatContext where
  | whole : SeatContext
  | factor : SeatContext
  | restPositive : SeatContext
  | grouping : SeatContext
deriving DecidableEq, Repr

/-- Type decided by seat context. Vessel seats are ranges;
    whole and grouping seats follow the tree shape. -/
def seatType : SeatContext → STree → SType
  | .factor, _ => .range (.address .scalar)
  | .restPositive, _ => .range (.address .scalar)
  | _, t => typeOf t

/-- An implementation tree carrying its own proof obligations. -/
structure Certified where
  implementation : STree
  context : SeatContext
  sign_round_trip :
    parse (treeSign implementation) = some implementation
  lean_round_trip :
    parseLean (emitTree implementation) = some implementation
  return_type : SType
  return_type_eq : return_type = typeOf implementation
  seat_type_eq : return_type = seatType context implementation

/-- Reading a Certified value gives implementation and proof together. -/
theorem certified_is_proof (c : Certified) :
    parse (treeSign c.implementation) = some c.implementation ∧
    parseLean (emitTree c.implementation) = some c.implementation ∧
    c.return_type = typeOf c.implementation ∧
    c.return_type = seatType c.context c.implementation :=
  ⟨c.sign_round_trip, c.lean_round_trip,
   c.return_type_eq, c.seat_type_eq⟩

/-- Atom implementation, certified in the same term. -/
def certifiedAtom : Certified where
  implementation := .name "b"
  context := .whole
  sign_round_trip := by native_decide
  lean_round_trip := by native_decide
  return_type := .address .scalar
  return_type_eq := rfl
  seat_type_eq := rfl

/-- Number implementation, certified in the same term. -/
def certifiedNum : Certified where
  implementation := .num 7
  context := .whole
  sign_round_trip := by native_decide
  lean_round_trip := by native_decide
  return_type := .scalar
  return_type_eq := rfl
  seat_type_eq := rfl

/-- Binary implementation, certified in the same term. -/
def certifiedBin : Certified where
  implementation := .bin "+" (.num 1) (.num 2)
  context := .whole
  sign_round_trip := by native_decide
  lean_round_trip := by native_decide
  return_type := .scalar
  return_type_eq := rfl
  seat_type_eq := rfl

/-- Singleton vessel at a factor seat: the vessel node stays,
    and the seat type is a range, not the element scalar. -/
def certifiedVessel : Certified where
  implementation := .cons (.num 33) .nil
  context := .factor
  sign_round_trip := by native_decide
  lean_round_trip := by native_decide
  return_type := .range (.address .scalar)
  return_type_eq := rfl
  seat_type_eq := rfl

/-- Empty vessel at a factor seat: the vessel is present as a
    range, while no element is present. Guard branch selection
    on that distinction is a separate reading, not decided here. -/
def certifiedEmptyVessel : Certified where
  implementation := .nil
  context := .factor
  sign_round_trip := by native_decide
  lean_round_trip := by native_decide
  return_type := .range (.address .scalar)
  return_type_eq := rfl
  seat_type_eq := rfl

end Lambek.Transpiler
