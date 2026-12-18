import Lambek.EighteenthSlice

-- Lambek, nineteenth slice (2026-12-18)
-- `get` (`'`, tier 18, the tightest infix): position keys answer the
-- element, negative counts from the end, outside is `!_`. A slice
-- `[a ~ b]` walks in the direction given. A scalar reads as a
-- sequence of length one: `5 ' 0` is `5`, `5 ' 1` is `!_`.
namespace Lambek

/-- Position get on a sequence. Negative counts from the end;
    outside the sequence is absence. -/
def nthSeat : Seats → Nat → Value Int
  | [], _ => Value.void
  | x :: _, 0 => x
  | _ :: rest, j + 1 => nthSeat rest j

def getPos (xs : Seats) (i : Int) : Value Int :=
  let n : Int := xs.length
  let j := if i < 0 then (n + i).toNat else i.toNat
  nthSeat xs j

theorem get_pos_zero :
    getPos [Value.val 10, Value.val 20, Value.val 30] 0
      = Value.val 10 := rfl

theorem get_pos_last :
    getPos [Value.val 10, Value.val 20, Value.val 30] (-1)
      = Value.val 30 := rfl

theorem get_pos_outside :
    getPos [Value.val 10, Value.val 20] 5 = Value.void := rfl

/-- A scalar is a sequence of length one. -/
theorem get_scalar_zero :
    getPos [Value.val 5] 0 = Value.val 5 := rfl

theorem get_scalar_one :
    getPos [Value.val 5] 1 = Value.void := rfl

/-- Slice get: `[0 ~ 2]` of `10 20 30` gathers `10 20`. -/
def getSlice (xs : Seats) (a b : Nat) : Seats :=
  (xs.drop a).take (b - a)

theorem get_slice_example :
    resolveSeats (getSlice [Value.val 10, Value.val 20, Value.val 30] 0 2)
      = [10, 20] := rfl

/-- Direction 1: get as Lean text. -/
def emitGet (xs key : String) : String :=
  s!"(getPos {xs} {key})"

set_option maxRecDepth 8192 in
theorem emitGet_example :
    emitGet "xs" "0" = "(getPos xs 0)" := rfl

#print axioms get_pos_last
#print axioms get_pos_outside
#print axioms get_slice_example

end Lambek
