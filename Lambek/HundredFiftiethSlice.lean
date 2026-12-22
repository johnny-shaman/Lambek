import Lambek.HundredFortyNinthSlice

-- Lambek, hundred-fiftieth slice (2026-12-22)
-- The default seat reads: `f : (x : 3) ? x + 1`
-- defaults when absent, and `f !_` carries
-- the defaulted value.
namespace Lambek

/-- Default seat definition and absent call. -/
theorem default_seat_reads :
    transpileFileEntrance "f : (x : 3) ? x + 1\nf !_\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\ndef f : Option Int → Int := fun o => (o.getD 3) + 1\ntheorem sequence0 : (f none) = 4 := rfl\nend Signet\n"
    := by native_decide

end Lambek
