import Lambek.FifthSlice

-- Lambek, sixth slice (2026-12-18)
-- The map mark: `[+ 2,]` over a sequence. A `!_` seat in the sequence
-- is preserved, and survival applies elementwise, so
-- `[+ 2,] !_ 7 = 2 9` — the void seat becomes the surviving 2,
-- it does not drop out and it does not bring the sequence down.
namespace Lambek

/-- Map an arrow over a sequence of values, seat by seat. -/
def mapValue (f : Value Int → Value Int) : List (Value Int) → List (Value Int)
  | [] => []
  | x :: xs => f x :: mapValue f xs

/-- `[+ 2,]` as a value-level arrow. -/
def add2Value (x : Value Int) : Value Int := addValue (Value.val 2) x

/-- `[+ 2,] !_ 7 = 2 9`. -/
theorem map_void_seat :
    mapValue add2Value [Value.void, Value.val 7]
      = [Value.val 2, Value.val 9] := rfl

/-- Ordinary mapping still maps: `[+ 2,] 1 2 3 = 3 4 5`. -/
theorem map_plain :
    mapValue add2Value [Value.val 1, Value.val 2, Value.val 3]
      = [Value.val 3, Value.val 4, Value.val 5] := rfl

/-- Length is preserved, void seats included. -/
theorem map_length (f : Value Int → Value Int) (xs : List (Value Int)) :
    (mapValue f xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (· + 1) ih

#print axioms map_void_seat
#print axioms map_length

end Lambek
