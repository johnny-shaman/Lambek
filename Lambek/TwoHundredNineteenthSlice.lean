import Lambek.TwoHundredEighteenthSlice

-- Lambek, two-hundred-nineteenth slice (2026-12-23)
-- The bucket outer/at shapes read.
namespace Lambek

/-- Bucket outer-go reads. -/
theorem bk_outer_go_reads :
    transpileFileEntrance
        "bkOuterGo : n [~acc] ?\n\tn > 0 : bkOuterGo (n - 1) [bkEmptyGo 8 0, acc]\n\tacc\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\naxiom bkOuterGo_branch_open : Int → List Int → List Int\ndef bkOuterGo : Int → List Int → List Int := fun n acc => bkOuterGo_branch_open n acc\nend Signet\n"
    := by native_decide

end Lambek
