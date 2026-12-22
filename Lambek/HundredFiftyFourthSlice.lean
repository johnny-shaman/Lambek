import Lambek.HundredFiftyThirdSlice

-- Lambek, hundred-fifty-fourth slice (2026-12-22)
-- The named mark reads: `[double,] 1 2` maps
-- the named arrow over the sequence.
namespace Lambek

/-- Named mark definition and call. -/
theorem named_mark_reads :
    transpileFileEntrance "double : x ? x * 2\n[double,] 1 2\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\ndef double : Int → Int := (fun x => (x * 2))\ntheorem sequence0 : (List.map double [1, 2]) = [2, 4] := rfl\nend Signet\n"
    := by native_decide

end Lambek
