import Lambek.HundredFiftySixthSlice

-- Lambek, hundred-fifty-seventh slice (2026-12-22)
-- Survival carries its value on the emit path:
-- `7 + !_` and `!_ + 7` are both present 7.
namespace Lambek

/-- Survival bare lines. -/
theorem survival_bare_reads :
    transpileFileEntrance "7 + !_\n!_ + 7\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\ntheorem sequence0 : (addValue (Value.val 7) Value.void) = Value.val 7 := rfl\ntheorem sequence1 : (addValue Value.void (Value.val 7)) = Value.val 7 := rfl\nend Signet\n"
    := by native_decide

end Lambek
