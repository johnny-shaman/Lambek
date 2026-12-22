import Lambek.TwoHundredFourthSlice

-- Lambek, two-hundred-fifth slice (2026-12-23)
-- The `hexVal` guard chain reads.
namespace Lambek

/-- Hex-val chain reads. -/
theorem hex_val_chain_reads :
    transpileFileEntrance
        "hexVal : n ?\n\t0u30 <= n <= 0u39 : n - 48\n\t0u41 <= n <= 0u46 : n - 55\n\t0u61 <= n <= 0u66 : n - 87\n\t-1\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\naxiom hexVal_branch_open : Int → Int\ndef hexVal : Int → Int := fun n => hexVal_branch_open n\nend Signet\n"
    := by native_decide

end Lambek
