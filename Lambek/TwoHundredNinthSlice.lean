import Lambek.TwoHundredEighthSlice

-- Lambek, two-hundred-ninth slice (2026-12-23)
-- The `wHi`/`wLo` single-body definitions read.
namespace Lambek

/-- Word hi/lo read. -/
theorem word_hi_lo_read :
    transpileFileEntrance
        "wHi : hi lo base d ?\n\t(hi * base + (lo * base + d) / 4294967296) % 4294967296\n\nwLo : lo base d ?\n\t(lo * base + d) % 4294967296\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\naxiom wHi_branch_open : Int → Int → Int → Int → Int\ndef wHi : Int → Int → Int → Int → Int := fun hi lo base d => wHi_branch_open hi lo base d\naxiom wLo_branch_open : Int → Int → Int → Int\ndef wLo : Int → Int → Int → Int := fun lo base d => wLo_branch_open lo base d\nend Signet\n"
    := by native_decide

end Lambek
