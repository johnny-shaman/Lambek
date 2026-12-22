import Lambek.HundredEightyFourthSlice

-- Lambek, hundred-eighty-fifth slice (2026-12-22)
-- The `cat4F` shape reads: four spread
-- seats composed in order.
namespace Lambek

/-- Four-seat composition reads. -/
theorem four_seat_composition_reads :
    transpileFileEntrance
        "cat4F : [~a] [~b] [~c] [~d] ?\n\ta b c d\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\ndef cat4F : List Int → List Int → List Int → List Int → List Int := fun a b c d => a ++ b ++ c ++ d\nend Signet\n"
    := by native_decide

end Lambek
