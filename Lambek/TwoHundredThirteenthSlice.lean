import Lambek.TwoHundredTwelfthSlice

-- Lambek, two-hundred-thirteenth slice (2026-12-23)
-- The wide-seat `take32` shape reads.
namespace Lambek

/-- Wide seat reads. -/
theorem wide_seat_reads :
    transpileFileEntrance
        "take32 : [a b c d e f g h i j k l m n o p q r s t u v w x y z a1 b1 c1 d1 e1 f1 ~rest] ?\n\t[[a, [b, 0]], rest, 0]\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\naxiom take32_branch_open : List Int → List Int\ndef take32 : List Int → List Int := fun xs => take32_branch_open xs\nend Signet\n"
    := by native_decide

end Lambek
