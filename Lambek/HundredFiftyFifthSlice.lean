import Lambek.HundredFiftyFourthSlice

-- Lambek, hundred-fifty-fifth slice (2026-12-22)
-- A self-host fragment reads: the digit test
-- `isDigit : n ? (n >= 48) & (n <= 57) & n`
-- carries its comparisons and selector.
namespace Lambek

/-- Digit test definition. -/
theorem digit_test_reads :
    transpileFileEntrance "isDigit : n ? (n >= 48) & (n <= 57) & n\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\ndef isDigit : Int → Value Int := fun n => andSign (andSign (geSign n 48) (leSign n 57)) (Value.val n)\nend Signet\n"
    := by native_decide

end Lambek
