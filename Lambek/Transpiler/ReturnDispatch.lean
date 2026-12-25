import Lambek.Transpiler.Boundary

-- A function may return a scalar seat on one path and a
-- range seat on another. The caller does not branch on a
-- type tag and does not guess one return shape. It offers
-- both continuations, and the present registers select:
-- scalar value present for the integer seat, address
-- present for the string vessel seat. A mismatched seat
-- projection is absent, so the wrong continuation falls
-- through instead of reinterpreting the bits.
namespace Lambek.Transpiler

/-- The two return seats in the integer-or-string case.
    Character codes stand for the string's characters. -/
inductive ReturnSeat where
  | scalar (value : Int)
  | range (chars : List Nat)
deriving DecidableEq

/-- Value-register present: the scalar seat is occupied. -/
def scalarPresent : ReturnSeat → Bool
  | .scalar _ => true
  | .range _ => false

/-- Address-register present: the range seat is occupied. -/
def addressPresent : ReturnSeat → Bool
  | .scalar _ => false
  | .range _ => true

/-- Boundary length of the return seat. -/
def returnLength : ReturnSeat → Nat
  | .scalar _ => 1
  | .range chars => chars.length

/-- Result-register present for both return seats. -/
def returnPresent : ReturnSeat → Bool
  | .scalar _ => true
  | .range _ => true

/-- Boundary length and result present do not distinguish
    a scalar from a one-character string. The dispatch
    therefore cannot rest on length alone. -/
theorem boundary_length_one_ambiguous :
    returnLength (.scalar 42) = returnLength (.range [97])
      ∧ returnPresent (.scalar 42) = returnPresent (.range [97]) := by
  decide

/-- The scalar and address registers do distinguish them. -/
theorem scalar_address_registers_distinguish :
    scalarPresent (.scalar 42) ≠ scalarPresent (.range [97])
      ∧ addressPresent (.scalar 42) ≠ addressPresent (.range [97]) := by
  decide

/-- Exactly one of the two seat registers is present.
    The two continuations are exhaustive and disjoint,
    which is the seat form of the match the caller needs. -/
theorem return_seat_exhaustive_disjoint (r : ReturnSeat) :
    (scalarPresent r = true ∧ addressPresent r = false)
      ∨ (scalarPresent r = false ∧ addressPresent r = true) := by
  cases r <;> simp [scalarPresent, addressPresent]

/-- Dispatch by present registers, not by a type tag. -/
def dispatchReturn {α : Type} (r : ReturnSeat)
    (onScalar : Int → α) (onRange : List Nat → α) : α :=
  match r with
  | .scalar value => onScalar value
  | .range chars => onRange chars

/-- The scalar continuation is selected exactly on the
    scalar seat. -/
theorem dispatch_scalar {α : Type} (value : Int)
    (onScalar : Int → α) (onRange : List Nat → α) :
    dispatchReturn (.scalar value) onScalar onRange = onScalar value :=
  rfl

/-- The range continuation is selected exactly on the
    range seat. -/
theorem dispatch_range {α : Type} (chars : List Nat)
    (onScalar : Int → α) (onRange : List Nat → α) :
    dispatchReturn (.range chars) onScalar onRange = onRange chars :=
  rfl

/-- A scalar-seat projection of a range return is absent.
    In Sign surface form this is the arithmetic seat
    falling through as `!_`, not a reinterpretation of
    the string's address as an integer. -/
theorem scalar_projection_of_range_absent (chars : List Nat) :
    scalarPresent (.range chars) = false :=
  rfl

/-- A range-seat projection of a scalar return is absent.
    The integer is not read as an address range. -/
theorem address_projection_of_scalar_absent (value : Int) :
    addressPresent (.scalar value) = false :=
  rfl

end Lambek.Transpiler
