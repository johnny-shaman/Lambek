import Lambek.HundredNinetySixthSlice

-- Lambek, hundred-ninety-seventh slice (2026-12-23)
-- The `bkEq` call guard reads as a
-- named open branch.
namespace Lambek

/-- Bk-eq guard reads. -/
theorem bk_eq_guard_reads :
    transpileFileEntrance
        "bkEq : entry acc ?\n\t(eqConsP (entry ' 1) acc) = 1 : entry ' 0\n\t0\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\naxiom bkEq_branch_open : List Int → List Int → Int\ndef bkEq : List Int → List Int → Int := fun entry acc => bkEq_branch_open entry acc\nend Signet\n"
    := by native_decide

end Lambek
