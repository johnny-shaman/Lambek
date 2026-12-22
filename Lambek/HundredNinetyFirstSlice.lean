import Lambek.HundredNinetiethSlice

-- Lambek, hundred-ninety-first slice (2026-12-22)
-- The `bkPut` equality guard reads;
-- branch bodies are named open axioms.
namespace Lambek

/-- Equality guard reads. -/
theorem equality_guard_reads :
    transpileFileEntrance
        "#bkPut : bk k entry ?\n\tk = 0 : [[entry, bk ' 0], bkTailL bk]\n\t[bk ' 0, bkPut (bk ' 1) (k - 1) entry]\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\naxiom bkPut_branch_open : List Int → Int → List Int → List Int\naxiom bkPut_fallback_open : List Int → Int → List Int → List Int\ndef bkPut : List Int → Int → List Int → List Int := fun bk k entry => if k = 0 then bkPut_branch_open bk k entry else bkPut_fallback_open bk k entry\nend Signet\n"
    := by native_decide

end Lambek
