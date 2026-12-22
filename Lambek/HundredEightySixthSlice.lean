import Lambek.HundredEightyFifthSlice

-- Lambek, hundred-eighty-sixth slice (2026-12-22)
-- The `cat8F` shape reads: eight spread
-- seats composed in order.
namespace Lambek

/-- Eight-seat composition reads. -/
theorem eight_seat_composition_reads :
    transpileFileEntrance
        "cat8F : [~a] [~b] [~c] [~d] [~e] [~f] [~g] [~h] ?\n\ta b c d e f g h\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\ndef cat8F : List Int → List Int → List Int → List Int → List Int → List Int → List Int → List Int → List Int := fun a b c d e f g h => a ++ b ++ c ++ d ++ e ++ f ++ g ++ h\nend Signet\n"
    := by native_decide

end Lambek
