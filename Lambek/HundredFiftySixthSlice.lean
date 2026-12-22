import Lambek.HundredFiftyFifthSlice

-- Lambek, hundred-fifty-sixth slice (2026-12-22)
-- The digit test call carries its value:
-- `isDigit 53` is present, `isDigit 65` absent.
namespace Lambek

/-- Digit test calls. -/
theorem digit_test_calls :
    transpileFileEntrance "isDigit : n ? (n >= 48) & (n <= 57) & n\nisDigit 53\nisDigit 65\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\ndef isDigit : Int → Value Int := fun n => andSign (andSign (geSign n 48) (leSign n 57)) (Value.val n)\ntheorem sequence0 : (isDigit 53) = Value.val 53 := rfl\ntheorem sequence1 : (isDigit 65) = Value.void := rfl\nend Signet\n"
    := by native_decide

end Lambek
