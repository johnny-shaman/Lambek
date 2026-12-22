import Lambek.HundredFortyFifthSlice

-- Lambek, hundred-forty-sixth slice (2026-12-22)
-- The spread seat reads standalone: `f : [~s] ? s`
-- gathers its arguments into the seat, and the
-- call carries the gathered value.
namespace Lambek

/-- Spread seat definition and call. -/
theorem spread_seat_reads :
    transpileFileEntrance "f : [~s] ? s\nf 1 2 3\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\ndef f : List Int → List Int := fun s => s\ntheorem sequence0 : (f [1, 2, 3]) = [1, 2, 3] := rfl\nend Signet\n"
    := by native_decide

end Lambek
