import Lambek.TwoHundredThirteenthSlice

-- Lambek, two-hundred-fourteenth slice (2026-12-23)
-- The `lexFinish` pack shape reads.
namespace Lambek

/-- Lex-finish pack reads. -/
theorem lex_finish_pack_reads :
    transpileFileEntrance
        "lexFinish : [[~rt] [~tab] [~bk] ntab ~tl] ?\n\tntab = 0 : [revCons rt, noTab, 0]\n\t[revCons rt, revCons tab, 0]\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\naxiom lexFinish_branch_open : List Int → List Int → List Int → Int → List Int → List Int\ndef lexFinish : List Int → List Int → List Int → Int → List Int → List Int := fun rt tab bk ntab tl => lexFinish_branch_open rt tab bk ntab tl\nend Signet\n"
    := by native_decide

end Lambek
