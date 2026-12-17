import Lambek.FifthSlice

-- Lambek, sixth slice (2026-12-18, corrected same day)
-- The map mark: `[+ 2,]` over a sequence. A `!_` in the sequence
-- binds nothing and drops out before the map sees it, so
-- `[+ 2,] !_ 7 = 9` — only the 9. The survival law applies to
-- operands of an operation; a void seat in a sequence is not an
-- operand, it is simply not there.
namespace Lambek

/-- Map `[+ n,]` over a sequence: present elements are mapped,
    `!_` elements drop out. -/
def mapAdd (n : Int) : List (Value Int) → List (Value Int)
  | [] => []
  | Value.void :: xs => mapAdd n xs
  | Value.val a :: xs => Value.val (a + n) :: mapAdd n xs

/-- `[+ 2,] !_ 7 = 9`. Only the 9. -/
theorem map_void_drops :
    mapAdd 2 [Value.void, Value.val 7] = [Value.val 9] := rfl

/-- Ordinary mapping still maps: `[+ 2,] 1 2 3 = 3 4 5`. -/
theorem map_plain :
    mapAdd 2 [Value.val 1, Value.val 2, Value.val 3]
      = [Value.val 3, Value.val 4, Value.val 5] := rfl

/-- An all-void sequence maps to the empty sequence, which read as a
    Sign value is `!_` itself. -/
theorem map_all_void :
    mapAdd 2 [Value.void, Value.void] = [] := rfl

#print axioms map_void_drops

end Lambek
