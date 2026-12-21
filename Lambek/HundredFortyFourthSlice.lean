import Lambek.HundredFortyThirdSlice

-- Lambek, hundred-forty-fourth slice (2026-12-22)
-- The step descriptor form: `[0 ~+ [0 ~+ 1] ~ 10]`
-- gathers cumulative sums of the step seats
-- 0, 1, 2, …: 0, 0, 1, 3, 6, 10. Descriptors
-- nest: the step itself is a gathering.
namespace Lambek

/-- Cumulative sums of step seats. -/
theorem step_descriptor_reads :
    transpileFileEntrance "[0 ~+ [0 ~+ 1] ~ 10]\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\ntheorem sequence0 : (stepDescVals 0 0 1 10 1000) = [0, 0, 1, 3, 6, 10] := rfl\nend Signet\n"
    := by native_decide

end Lambek
