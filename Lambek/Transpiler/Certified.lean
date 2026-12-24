import Lambek.Transpiler.SayType

-- Inside Lambek, an implementation is not accompanied by a
-- separate proof story. The implementation tree and the proof
-- obligations travel as one term: both round trips and the
-- return type must be supplied to construct a Certified value.
-- Shapes that cannot supply them stay outside this gate and
-- remain named in the ledger; they are not silently certified.
namespace Lambek.Transpiler

/-- An implementation tree carrying its own proof obligations. -/
structure Certified where
  implementation : STree
  sign_round_trip :
    parse (treeSign implementation) = some implementation
  lean_round_trip :
    parseLean (emitTree implementation) = some implementation
  return_type : SType
  return_type_eq : return_type = typeOf implementation

/-- Reading a Certified value gives implementation and proof together. -/
theorem certified_is_proof (c : Certified) :
    parse (treeSign c.implementation) = some c.implementation ∧
    parseLean (emitTree c.implementation) = some c.implementation ∧
    c.return_type = typeOf c.implementation :=
  ⟨c.sign_round_trip, c.lean_round_trip, c.return_type_eq⟩

/-- Atom implementation, certified in the same term. -/
def certifiedAtom : Certified where
  implementation := .name "b"
  sign_round_trip := by native_decide
  lean_round_trip := by native_decide
  return_type := .address .scalar
  return_type_eq := rfl

/-- Number implementation, certified in the same term. -/
def certifiedNum : Certified where
  implementation := .num 7
  sign_round_trip := by native_decide
  lean_round_trip := by native_decide
  return_type := .scalar
  return_type_eq := rfl

/-- Binary implementation, certified in the same term. -/
def certifiedBin : Certified where
  implementation := .bin "+" (.num 1) (.num 2)
  sign_round_trip := by native_decide
  lean_round_trip := by native_decide
  return_type := .scalar
  return_type_eq := rfl

end Lambek.Transpiler
