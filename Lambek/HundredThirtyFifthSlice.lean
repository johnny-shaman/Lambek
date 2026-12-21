import Lambek.HundredThirtyFourthSlice

-- Lambek, hundred-thirty-fifth slice (2026-12-22)
-- Power reads in arithmetic bare lines: `2 ^ 3`
-- was a ledger axiom while `+ - *` carried their
-- values. Power binds tighter than product, as
-- the tier reading settles, and the sequent
-- carries the value Lean checks. Division and
-- remainder stay unread here: a spaced `/` is
-- division over the number birth, not integer
-- division, and guessing `7 / 2 = 3` would be a
-- silent wrong answer.
namespace Lambek

/-- Power carries its value. -/
theorem power_bare_reads :
    transpileFileEntrance "2 ^ 3\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\ntheorem sequence0 : (2 ^ 3) = 8 := rfl\nend Signet\n"
    := by native_decide

/-- Power binds tighter than product. -/
theorem power_tier_reads :
    transpileFileEntrance "2 * 3 ^ 2\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\ntheorem sequence0 : (2 * (3 ^ 2)) = 18 := rfl\nend Signet\n"
    := by native_decide

end Lambek
