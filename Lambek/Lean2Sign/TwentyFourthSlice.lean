import Lambek.Lean2Sign.TwentyThirdSlice

-- Lean2Sign, twenty-fourth slice (2026-12-22)
-- Comparison and `&`: the contour, pinned.
-- Measured: `3 & 4`, `1 <= 2` and `3 == 3`
-- do not read on the emit path; all open as
-- ledger axioms. The one comparison shape that
-- returns is the strict three-term chain
-- (tenth slice, chainMid). The semantics has
-- both comparison domains and the skewed
-- Boolean, but no emitted shape for them yet --
-- which is why the self-host fragment of the
-- previous slice does not pass.
namespace Lambek
namespace Lean2Sign

/-- The reader, unchanged, at the contour. -/
def lean2signCompare : String → Except String String :=
  lean2signSelfhost

theorem and_now_returns :
    (lean2signCompare (transpileFileEntrance
        "3 & 4\n")).isOk = true
    := by native_decide

theorem le_now_returns :
    (lean2signCompare (transpileFileEntrance
        "1 <= 2\n")).isOk = true
    := by native_decide

theorem eq_now_returns :
    (lean2signCompare (transpileFileEntrance
        "3 == 3\n")).isOk = true
    := by native_decide

/-- The strict chain still returns. -/
theorem chain_still_returns :
    lean2signCompare (transpileFileEntrance
        "1 < 2 < 3\n")
      = .ok "1 < 2 < 3\n"
    := by native_decide

end Lean2Sign
end Lambek
