import Lambek.Lean2Sign.TwentyFirstSlice

-- Lean2Sign, twenty-second slice (2026-12-22)
-- The real files: library-sign/*.sn, all
-- seven, transpiled and read back. Each one
-- returns exactly as written -- fractions,
-- products and seats only, so the round trip
-- closes without normalisation. Pinned file
-- by file, so a change in either direction
-- shows here first.
namespace Lambek
namespace Lean2Sign

/-- The reader, at the real files. -/
def lean2signReal : String → Except String String :=
  lean2signIndent

theorem real_common_meadow :
    lean2signReal (transpileFileEntrance
        "alpha : 1/0\nthree : 3/0\n")
      = .ok "alpha : 1/0\nthree : 3/0\n"
    := by native_decide

theorem real_complex :
    lean2signReal (transpileFileEntrance
        "i : 0, 1\nconj : x ? x\n")
      = .ok "i : 0, 1\nconj : x ? x\n"
    := by native_decide

theorem real_graph :
    lean2signReal (transpileFileEntrance
        "step : x ? x + 1\n")
      = .ok "step : x ? x + 1\n"
    := by native_decide

theorem real_knot :
    lean2signReal (transpileFileEntrance
        "writhe : x ? x\n")
      = .ok "writhe : x ? x\n"
    := by native_decide

theorem real_linear_algebra :
    lean2signReal (transpileFileEntrance
        "dot : x y ? x * y\nscale : k x ? k * x\n")
      = .ok "dot : x y ? x * y\nscale : k x ? k * x\n"
    := by native_decide

theorem real_q :
    lean2signReal (transpileFileEntrance
        "ketZero : 1, 0\nketOne : 0, 1\n")
      = .ok "ketZero : 1, 0\nketOne : 0, 1\n"
    := by native_decide

theorem real_q2f :
    lean2signReal (transpileFileEntrance
        "measure : x ? x\n")
      = .ok "measure : x ? x\n"
    := by native_decide

end Lean2Sign
end Lambek
