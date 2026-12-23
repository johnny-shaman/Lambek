import Lambek.TwoHundredTwentyThirdSlice

-- Lambek, two-hundred-twenty-fourth slice (2026-12-23)
-- Tools single-seat guard shapes read.
namespace Lambek

/-- Uleb shape reads. -/
theorem uleb_reads :
    transpileFileEntrance
        "#uleb : n ?\n\tn < 128 : (push [0] n) ' 1~\n\tcat [n % 128 + 128] uleb (n / 128)\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\naxiom uleb_branch_open : Int → List Int\ndef uleb : Int → List Int := fun n => uleb_branch_open n\nend Signet\n"
    := by native_decide

end Lambek
