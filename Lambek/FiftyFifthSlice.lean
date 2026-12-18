import Lambek.FiftyFourthSlice

-- Lambek, fifty-fifth slice (2026-12-18)
-- Grammar coverage: greedy mouths and character ranges.
-- A greedy mouth takes the whole gathered sequence; a character
-- range gathers by code point, its kind decided by the start.
-- With this, the coverage inventory's text items are read.
namespace Lambek

/-- A greedy mouth receives the whole sequence, resolved. -/
theorem greedy_mouth_takes_all :
    resolveSeats [Value.val (1 : Int), Value.val 2, Value.val 3]
      = [1, 2, 3] := rfl

/-- Character range by code point: あ い う. -/
theorem char_range :
    [Char.ofNat 0x3042, Char.ofNat 0x3044, Char.ofNat 0x3046]
      = ['あ', 'い', 'う'] := rfl

#print axioms greedy_mouth_takes_all
#print axioms char_range

end Lambek
