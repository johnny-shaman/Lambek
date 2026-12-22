import Lambek.HundredSixtySecondSlice

-- Lambek, hundred-sixty-third slice (2026-12-22)
-- The real `lexer.sn` digit test reads as
-- written: a comparison chain between
-- character literals, tab body joined to
-- its seat. The bar token also enters, so
-- `|` is never dropped silently.
namespace Lambek

/-- Chain digit test reads, both ways. -/
theorem chain_digit_reads :
    transpileFileEntrance
        "isDigit : n ?\n\t0u30 <= n <= 0u39\nisDigit 53\nisDigit 65\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\ndef isDigit : Int → Value Int := fun n => andSign (andSign (leSign 48 n) (leSign n 57)) (Value.val n)\ntheorem sequence0 : (isDigit 53) = Value.val 53 := rfl\ntheorem sequence1 : (isDigit 65) = Value.void := rfl\nend Signet\n"
    := by native_decide

end Lambek
