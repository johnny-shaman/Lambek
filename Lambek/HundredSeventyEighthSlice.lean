import Lambek.HundredSeventySeventhSlice

-- Lambek, hundred-seventy-eighth slice (2026-12-22)
-- A call with a slice argument reads,
-- the `convLast` shape; the callee is
-- a named open axiom.
namespace Lambek

/-- Slice-argument call reads. -/
theorem slice_arg_call_reads :
    transpileFileEntrance
        "convLast : [~s] i j ?\n\tconvBlock (s ' [i ~ j]) 0\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\naxiom convBlock_open : List Int → Int → List Int\ndef convLast : List Int → Nat → Nat → List Int := fun s i j => convBlock_open ((s.drop i).take (j + 1 - i)) 0\nend Signet\n"
    := by native_decide

end Lambek
