import Lambek.HundredNinetyFirstSlice

-- Lambek, hundred-ninety-second slice (2026-12-22)
-- The `bkTailL` present guard reads.
namespace Lambek

/-- Present guard reads. -/
theorem present_guard_reads :
    transpileFileEntrance
        "bkTailL : bk ?\n\t(bk ' 1) ' 0 : bk ' 1\n\tbkNil\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\naxiom bkNil_open : List Int\ndef bkTailL : List Int → List Int := fun bk => if 1 < bk.length then bk.drop 1 else bkNil_open\nend Signet\n"
    := by native_decide

end Lambek
