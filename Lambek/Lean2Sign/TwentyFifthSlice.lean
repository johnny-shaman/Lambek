import Lambek.Lean2Sign.TwentyFourthSlice

-- Lean2Sign, twenty-fifth slice (2026-12-22)
-- The spread seat: the contour, pinned.
-- Measured: `f : [~s] ? s` and
-- `f : [x ~xs] ? x` do not read on the emit
-- path; both open as ledger axioms. The one
-- place a spread seat returns is inside the
-- handwritten F and G (fourteenth slice),
-- where the pattern arms carry it. The
-- self-host writes spread seats throughout,
-- so this contour is most of why its files do
-- not pass whole yet.
namespace Lambek
namespace Lean2Sign

/-- The reader, unchanged, at the contour. -/
def lean2signSpread : String → Except String String :=
  lean2signCompare

theorem spread_seat_unread :
    (lean2signSpread (transpileFileEntrance
        "f : [~s] ? s\n")).isOk = false
    := by native_decide

theorem cons_seat_unread :
    (lean2signSpread (transpileFileEntrance
        "f : [x ~xs] ? x\n")).isOk = false
    := by native_decide

/-- Inside F, the spread seat still returns. -/
theorem spread_inside_F_returns :
    lean2signSpread (transpileFileEntrance
        "F : f [x ~xs] ? @f x F f xs\n")
      = .ok "F : f [x ~xs] ? @f x F f xs\n"
    := by native_decide

end Lean2Sign
end Lambek
