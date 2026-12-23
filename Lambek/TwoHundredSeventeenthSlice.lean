import Lambek.TwoHundredSixteenthSlice

-- Lambek, two-hundred-seventeenth slice (2026-12-23)
-- The entry `#lexAll`/`#lexFrom` shapes read.
namespace Lambek

/-- Entry hash reads. -/
theorem entry_hash_reads :
    transpileFileEntrance
        "#lexAll : [~s] ?\n\tlexFinish (lexGo [[[5, 0], [[0, 0], 0]], noTab, bkOf noTab, 0, convAll s])\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\naxiom lexAll_branch_open : List Int → List Int\ndef lexAll : List Int → List Int := fun s => lexAll_branch_open s\nend Signet\n"
    := by native_decide

end Lambek
