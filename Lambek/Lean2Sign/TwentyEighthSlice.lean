import Lambek.Lean2Sign.TwentySeventhSlice

-- Lean2Sign, twenty-eighth slice (2026-12-22)
-- The rest of arithmetic: the contour, pinned.
-- Measured: `7 / 2`, `7 % 2` and `2 ^ 3`
-- do not read on the emit path; all open as
-- ledger axioms. The arithmetic that returns
-- is `+`, `-` and `*` (first slice). Division
-- is the spaced writing, distinct from the
-- attached fraction birth, and neither it nor
-- remainder nor power is emitted yet.
namespace Lambek
namespace Lean2Sign

/-- The reader, unchanged, at the contour. -/
def lean2signArith : String → Except String String :=
  lean2signSlice

theorem division_unread :
    (lean2signArith (transpileFileEntrance
        "7 / 2\n")).isOk = false
    := by native_decide

theorem remainder_unread :
    (lean2signArith (transpileFileEntrance
        "7 % 2\n")).isOk = false
    := by native_decide

theorem power_now_returns :
    (lean2signArith (transpileFileEntrance
        "2 ^ 3\n")).isOk = true
    := by native_decide

/-- The returning arithmetic still returns. -/
theorem returning_arith_still_returns :
    lean2signArith (transpileFileEntrance
        "3 + 4\n")
      = .ok "3 + 4\n"
    := by native_decide

end Lean2Sign
end Lambek
