import Lambek.HundredSeventyFifthSlice

-- Lambek, hundred-seventy-sixth slice (2026-12-22)
-- A get body reads: `headOf : [~s] ? s ' 0`.
namespace Lambek

/-- Get body reads, both ways. -/
theorem get_body_reads :
    transpileFileEntrance
        "headOf : [~s] ?\n\ts ' 0\nheadOf [7, 8]\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\ndef headOf : List Int → Int := fun s => s.getD 0 0\ntheorem sequence0 : (headOf [7, 8]) = 7 := rfl\nend Signet\n"
    := by native_decide

end Lambek
