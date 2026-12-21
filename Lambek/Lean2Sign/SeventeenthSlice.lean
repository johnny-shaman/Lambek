import Lambek.Lean2Sign.SixteenthSlice

-- Lean2Sign, seventeenth slice (2026-12-22)
-- Reference seats: the contour, pinned.
-- Measured: the parenthesised seat does not
-- read on the emit path. `f : (x) ? x + 1`,
-- `f : (x : 3) ? x + 1`, `f : (x) (y) ? x + y`,
-- `f : (x y) ? x + y` and `f : [x y] ? x + y`
-- all open as ledger axioms, though one pair
-- of parentheses is one reference in the
-- semantics and the seat carries the type.
-- As with delay, this slice adds no reading;
-- it pins the contour so the day the emit side
-- learns reference seats, the change shows
-- here instead of passing silently.
namespace Lambek
namespace Lean2Sign

/-- The reader, unchanged, at the contour. -/
def lean2signReference : String → Except String String :=
  lean2signDelay

/-- The parenthesised seat opens as a ledger
    axiom. -/
theorem reference_seat_unread :
    (lean2signReference (transpileFileEntrance
        "f : (x) ? x + 1\nf 3\n")).isOk = false
    := by native_decide

/-- A default in the seat is likewise unread. -/
theorem reference_default_unread :
    (lean2signReference (transpileFileEntrance
        "f : (x : 3) ? x + 1\nf\n")).isOk = false
    := by native_decide

/-- The plain seat still reads and returns. -/
theorem plain_seat_still_returns :
    lean2signReference (transpileFileEntrance
        "f : x ? x + 1\nf 3\n")
      = .ok "f : x ? x + 1\nf 3\n"
    := by native_decide

end Lean2Sign
end Lambek
