import Lambek.HundredSeventiethSlice

-- Lambek, hundred-seventy-first slice (2026-12-22)
-- The `isNameChar` shape reads: a call
-- joined by `|` to a comparison chain.
namespace Lambek

/-- Name-char shape reads, both ways. -/
theorem name_char_reads :
    transpileFileEntrance
        "isNameStart : n ?\n\t0u41 <= n <= 0u5A | 0u61 <= n <= 0u7A | n = 0u5F & n\nisNameChar : n ?\n\tisNameStart n | 0u30 <= n <= 0u39\nisNameChar 53\nisNameChar 65\nisNameChar 33\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\ndef isNameStart : Int → Value Int := fun n => orSign (andSign (andSign (leSign 65 n) (leSign n 90)) (Value.val n)) (orSign (andSign (andSign (leSign 97 n) (leSign n 122)) (Value.val n)) (andSign (eqSign n 95) (Value.val n)))\ndef isNameChar : Int → Value Int := fun n => orSign (isNameStart n) (andSign (andSign (leSign 48 n) (leSign n 57)) (Value.val n))\ntheorem sequence0 : (isNameChar 53) = Value.val 53 := rfl\ntheorem sequence1 : (isNameChar 65) = Value.val 65 := rfl\ntheorem sequence2 : (isNameChar 33) = Value.void := rfl\nend Signet\n"
    := by native_decide

end Lambek
