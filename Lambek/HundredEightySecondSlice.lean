import Lambek.HundredEightyFirstSlice

-- Lambek, hundred-eighty-second slice (2026-12-22)
-- The `convJoin` nested-seat shape reads.
namespace Lambek

/-- Join shape reads. -/
theorem join_shape_reads :
    transpileFileEntrance
        "convJoin : [[~cells] [~rest] ~x] [~tl] ?\n\tjoinW cells convBlock rest tl\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\naxiom joinW_open : List Int → List Int → List Int\naxiom convBlock_open : List Int → List Int → List Int\ndef convJoin : List Int → List Int → Int → List Int → List Int := fun cells rest x tl => joinW_open cells (convBlock_open rest tl)\nend Signet\n"
    := by native_decide

end Lambek
