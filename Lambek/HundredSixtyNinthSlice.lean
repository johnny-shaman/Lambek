import Lambek.HundredSixtyEighthSlice

-- Lambek, hundred-sixty-ninth slice (2026-12-22)
-- The `isNameStart` shape reads as written:
-- two comparison chains and an equality,
-- joined by `|`.
namespace Lambek

/-- Name-start shape reads, both ways. -/
theorem name_start_reads :
    transpileFileEntrance
        "isNameStart : n ?\n\t0u41 <= n <= 0u5A | 0u61 <= n <= 0u7A | n = 0u5F & n\nisNameStart 65\nisNameStart 95\nisNameStart 48\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\ndef isNameStart : Int → Value Int := fun n => orSign (andSign (andSign (leSign 65 n) (leSign n 90)) (Value.val n)) (orSign (andSign (andSign (leSign 97 n) (leSign n 122)) (Value.val n)) (andSign (eqSign n 95) (Value.val n)))\ntheorem sequence0 : (isNameStart 65) = Value.val 65 := rfl\ntheorem sequence1 : (isNameStart 95) = Value.val 95 := rfl\ntheorem sequence2 : (isNameStart 48) = Value.void := rfl\nend Signet\n"
    := by native_decide

end Lambek
