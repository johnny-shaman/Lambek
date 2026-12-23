import Lambek.TwoHundredTwentyFourthSlice

-- Lambek, two-hundred-twenty-fifth slice (2026-12-23)
-- General definition-head reading: the skeleton is
-- read from the mouth seats, not a per-shape table.
namespace Lambek

/-- General head reads any seat shape. -/
theorem general_head_reads :
    transpileFileEntrance
        "foo : [~a] b [~c] d ?\n\ta b c d\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\naxiom foo_branch_open : List Int → Int → List Int → Int → List Int\ndef foo : List Int → Int → List Int → Int → List Int := fun a0 a1 a2 a3 => foo_branch_open a0 a1 a2 a3\nend Signet\n"
    := by native_decide

end Lambek
