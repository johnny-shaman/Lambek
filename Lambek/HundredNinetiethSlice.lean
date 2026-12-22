import Lambek.HundredEightyNinthSlice

-- Lambek, hundred-ninetieth slice (2026-12-22)
-- The `bkOfGo` length guard reads;
-- branch body is a named open axiom.
namespace Lambek

/-- Length guard reads. -/
theorem length_guard_reads :
    transpileFileEntrance
        "bkOfGo : [~cell] i [~bk] ?\n\t(len cell) = 2 : bkOfGo (tailC cell) (i + 1) bk\n\tbk\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\naxiom bkOfGo_branch_open : List Int → Int → List Int → List Int\ndef bkOfGo : List Int → Int → List Int → List Int := fun cell i bk => if cell.length = 2 then bkOfGo_branch_open cell i bk else bk\nend Signet\n"
    := by native_decide

end Lambek
