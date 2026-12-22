import Lambek.HundredFortySeventhSlice

-- Lambek, hundred-forty-eighth slice (2026-12-22)
-- The mixed spread seat reads outside F/G:
-- `f : [x ~xs] ? x` takes head and rest, and
-- the call carries the head value.
namespace Lambek

/-- Mixed spread definition and call. -/
theorem mixed_spread_reads :
    transpileFileEntrance "f : [x ~xs] ? x\nf 1 2 3\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\ndef f : List Int → Int := fun s => s.headD 0\ntheorem sequence0 : (f [1, 2, 3]) = 1 := rfl\nend Signet\n"
    := by native_decide

end Lambek
