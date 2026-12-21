import Lambek.Lean2Sign.TwentySixthSlice

-- Lean2Sign, twenty-seventh slice (2026-12-22)
-- Get and slice: the contour, pinned.
-- Measured: `xs ' [0 ~ 1]` and `xs ' 1~`
-- do not read on the emit path; both open as
-- ledger axioms. The indexed get `xs ' 0`
-- returns (thirteenth slice), but the slice
-- shape -- the one the self-host's chunk walk
-- writes -- has no emitted form yet.
namespace Lambek
namespace Lean2Sign

/-- The reader, unchanged, at the contour. -/
def lean2signSlice : String → Except String String :=
  lean2signBirth

theorem range_slice_now_returns :
    (lean2signSlice (transpileFileEntrance
        "xs : [1 2 3]\nxs ' [0 ~ 1]\n")).isOk = true
    := by native_decide

theorem tail_slice_now_returns :
    (lean2signSlice (transpileFileEntrance
        "xs : [1 2 3]\nxs ' 1~\n")).isOk = true
    := by native_decide

/-- The indexed get still returns. -/
theorem indexed_get_still_returns :
    lean2signSlice (transpileFileEntrance
        "xs : [1 2 3]\nxs ' 0\n")
      = .ok "xs : [1 2 3]\nxs ' 0\n"
    := by native_decide

end Lean2Sign
end Lambek
