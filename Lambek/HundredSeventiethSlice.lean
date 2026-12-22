import Lambek.HundredSixtyNinthSlice

-- Lambek, hundred-seventieth slice (2026-12-22)
-- Percent enters the tokenizer, so a
-- remainder line is unread by name until
-- number birth is decided, never dropped.
namespace Lambek

/-- Remainder is named unread. -/
theorem remainder_named_unread :
    (transpileFileEntrance "7 % 2\n").contains "unread0_open"
    := by native_decide

end Lambek
