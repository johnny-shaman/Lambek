import Lambek.TwoHundredTwentyFirstSlice

-- Lambek, two-hundred-twenty-second slice (2026-12-23)
-- Tools hash pack shapes read.
namespace Lambek

/-- Hash push shape reads. -/
theorem hash_push_reads :
    transpileFileEntrance
        "#push : [~acc] x ?\n\tacc [x]\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\naxiom push_branch_open : List Int → Int → List Int\ndef push : List Int → Int → List Int := fun acc x => push_branch_open acc x\nend Signet\n"
    := by native_decide

end Lambek
