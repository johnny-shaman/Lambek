import Lambek.HundredFortyEighthSlice

-- Lambek, hundred-forty-ninth slice (2026-12-22)
-- The reference mouth reads: `f : (x) ? x + 1`
-- takes one reference, and the call carries
-- the value.
namespace Lambek

/-- Reference mouth definition and call. -/
theorem reference_mouth_reads :
    transpileFileEntrance "f : (x) ? x + 1\nf 3\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\ndef f : Int → Int := fun x => x + 1\ntheorem sequence0 : (f 3) = 4 := rfl\nend Signet\n"
    := by native_decide

end Lambek
