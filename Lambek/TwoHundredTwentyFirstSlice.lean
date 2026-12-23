import Lambek.TwoHundredTwentiethSlice

-- Lambek, two-hundred-twenty-first slice (2026-12-23)
-- Tools denominator: the length guard chains read.
namespace Lambek

/-- Length guard chain reads. -/
theorem len_guard_chain_reads :
    transpileFileEntrance
        "#len : [~s] ?\n\ts ' 8388608 : 8388608 + (len (s ' 8388608~))\n\tlenMid s\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\naxiom len_branch_open : List Int → List Int\ndef len : List Int → List Int := fun s => len_branch_open s\nend Signet\n"
    := by native_decide

end Lambek
