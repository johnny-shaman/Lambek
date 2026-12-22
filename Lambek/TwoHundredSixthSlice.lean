import Lambek.TwoHundredFifthSlice

-- Lambek, two-hundred-sixth slice (2026-12-23)
-- The `digVal` guard chain reads.
namespace Lambek

/-- Dig-val chain reads. -/
theorem dig_val_chain_reads :
    transpileFileEntrance
        "digVal : base n ?\n\tbase = 16 : hexVal n\n\tn = 0u30 | n = 0u31 : n - 48\n\t-1\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\naxiom digVal_branch_open : Int → Int → Int\ndef digVal : Int → Int → Int := fun base n => digVal_branch_open base n\nend Signet\n"
    := by native_decide

end Lambek
