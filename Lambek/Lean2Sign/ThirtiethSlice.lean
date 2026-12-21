import Lambek.Lean2Sign.TwentyNinthSlice

-- Lean2Sign, thirtieth slice (2026-12-22)
-- Structure projection: the contour, pinned.
-- Measured: after `point : [x : 3 y : 4]`,
-- the projection `point ' x` does not read
-- on the emit path; it opens as a ledger
-- axiom. The structure definition returns
-- (eighth slice), but the projection -- the
-- lens reading of get -- has no emitted
-- shape yet.
namespace Lambek
namespace Lean2Sign

/-- The reader, unchanged, at the contour. -/
def lean2signProject : String → Except String String :=
  lean2signRangeRest

theorem projection_now_returns :
    (lean2signProject (transpileFileEntrance
        "point : [x : 3 y : 4]\npoint ' x\n")).isOk = true
    := by native_decide

/-- The structure definition still returns. -/
theorem struct_def_still_returns :
    lean2signProject (transpileFileEntrance
        "point : [x : 3 y : 4]\n")
      = .ok "point : [x: 3 y: 4]\n"
    := by native_decide

end Lean2Sign
end Lambek
