import Lambek.TwoHundredSeventeenthSlice

-- Lambek, two-hundred-eighteenth slice (2026-12-23)
-- The `lexFromGo` and `#bkEmpty` shapes read.
namespace Lambek

/-- Lex-from-go reads. -/
theorem lex_from_go_reads :
    transpileFileEntrance
        "lexFromGo : [~codes] [~tab] ntab ?\n\tntab = 0 : lexFinish (lexGo [[[5, 0], [[0, 0], 0]], noTab, bkOf tab, 0, codes])\n\tlexFinish (lexGo [[[5, 0], [[0, 0], 0]], revCons tab, bkOf tab, ntab, codes])\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\naxiom lexFromGo_branch_open : List Int → List Int → Int → List Int\ndef lexFromGo : List Int → List Int → Int → List Int := fun codes tab ntab => lexFromGo_branch_open codes tab ntab\nend Signet\n"
    := by native_decide

end Lambek
