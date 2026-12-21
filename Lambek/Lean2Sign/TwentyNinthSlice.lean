import Lambek.Lean2Sign.TwentyEighthSlice

-- Lean2Sign, twenty-ninth slice (2026-12-22)
-- The rest of the range family: the contour,
-- pinned. Measured: `[2 ~^ 2 ~ 65536]` and the
-- character range `[/a ~ /z]` do not read on
-- the emit path; both open as ledger axioms.
-- The family that returns is `~+`, `~-`, `~*`
-- (ninth slice); power-step and character
-- ranges have no emitted shape yet.
namespace Lambek
namespace Lean2Sign

/-- The reader, unchanged, at the contour. -/
def lean2signRangeRest : String → Except String String :=
  lean2signArith

theorem power_range_now_returns :
    (lean2signRangeRest (transpileFileEntrance
        "[2 ~^ 2 ~ 65536]\n")).isOk = true
    := by native_decide

theorem char_range_now_returns :
    (lean2signRangeRest (transpileFileEntrance
        "[/a ~ /z]\n")).isOk = true
    := by native_decide

/-- The returning family still returns. -/
theorem step_range_still_returns :
    lean2signRangeRest (transpileFileEntrance
        "[1 ~+ 2 ~ 7]\n")
      = .ok "[1 ~+ 2 ~ 7]\n"
    := by native_decide

end Lean2Sign
end Lambek
