import Lambek.Lean2Sign.TwentyFifthSlice

-- Lean2Sign, twenty-sixth slice (2026-12-22)
-- Literal birth: the contour, pinned.
-- Measured: `a : 0x1000` (Address),
-- `c : 0u61` (Char) and `n : 0rFF` (UInt)
-- do not read on the emit path; all open as
-- ledger axioms. The births that return are
-- the attached fraction (second slice) and
-- the string (eleventh slice); the prefix
-- family has no emitted shape yet, so a
-- literal's birth is decided at parse time in
-- the semantics but not yet carried across.
namespace Lambek
namespace Lean2Sign

/-- The reader, unchanged, at the contour. -/
def lean2signBirth : String → Except String String :=
  lean2signSpread

theorem address_birth_unread :
    (lean2signBirth (transpileFileEntrance
        "a : 0x1000\n")).isOk = false
    := by native_decide

theorem char_birth_unread :
    (lean2signBirth (transpileFileEntrance
        "c : 0u61\n")).isOk = false
    := by native_decide

theorem uint_birth_unread :
    (lean2signBirth (transpileFileEntrance
        "n : 0rFF\n")).isOk = false
    := by native_decide

/-- The fraction birth still returns. -/
theorem fraction_birth_still_returns :
    lean2signBirth (transpileFileEntrance
        "half : 3/4\n")
      = .ok "half : 3/4\n"
    := by native_decide

end Lean2Sign
end Lambek
