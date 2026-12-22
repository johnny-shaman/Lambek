import Lambek.TwoHundredFourteenthSlice

-- Lambek, two-hundred-fifteenth slice (2026-12-23)
-- The bucket outer/inner shapes read.
namespace Lambek

/-- Bucket put outer reads. -/
theorem bk_put_outer_reads :
    transpileFileEntrance
        "bkPutOuter : cell c i entry ?\n\tc = 0 : [[bkPutInner (cell ' 0) i entry], bkTailL cell]\n\t[cell ' 0, bkPutOuter (cell ' 1) (c - 1) i entry]\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\naxiom bkPutOuter_branch_open : List Int → Int → Int → List Int → List Int\ndef bkPutOuter : List Int → Int → Int → List Int → List Int := fun cell c i entry => bkPutOuter_branch_open cell c i entry\nend Signet\n"
    := by native_decide

end Lambek
