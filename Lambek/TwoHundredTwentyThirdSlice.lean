import Lambek.TwoHundredTwentySecondSlice

-- Lambek, two-hundred-twenty-third slice (2026-12-23)
-- Tools plain-seat guard shapes read.
namespace Lambek

/-- Join-c shape reads. -/
theorem join_c_reads :
    transpileFileEntrance
        "#joinC : a b ?\n\ta ' 1 : [a ' 0, joinC (a ' 1) b]\n\tb\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\naxiom joinC_branch_open : List Int → List Int → List Int\ndef joinC : List Int → List Int → List Int := fun a b => joinC_branch_open a b\nend Signet\n"
    := by native_decide

end Lambek
