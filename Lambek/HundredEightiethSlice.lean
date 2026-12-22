import Lambek.HundredSeventyNinthSlice

-- Lambek, hundred-eightieth slice (2026-12-22)
-- The `convChunk` shape reads: slice
-- argument and a nested call argument.
namespace Lambek

/-- Chunk shape reads. -/
theorem chunk_shape_reads :
    transpileFileEntrance
        "convChunk : [~s] i j k m ?\n\tconvBlock (s ' [i ~ j]) convSpan s k m\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\naxiom convBlock_open : List Int → List Int → List Int\naxiom convSpan_open : List Int → Int → Int → List Int\ndef convChunk : List Int → Nat → Nat → Int → Int → List Int := fun s i j k m => convBlock_open ((s.drop i).take (j + 1 - i)) (convSpan_open s k m)\nend Signet\n"
    := by native_decide

end Lambek
