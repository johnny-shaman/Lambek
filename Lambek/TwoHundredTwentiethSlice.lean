import Lambek.TwoHundredNineteenthSlice

-- Lambek, two-hundred-twentieth slice (2026-12-23)
-- The wide-seat `take32F` shape reads; the 332-line
-- selfhost lexer has no unread lines left.
namespace Lambek

/-- Wide seat with suffix reads. -/
theorem wide_seat_suffix_reads :
    transpileFileEntrance
        "take32F : [a b c d e f g h i j k l m n o p q r s t u v w x y z a1 b1 c1 d1 e1 f1 ~rest] ?\n\t[[cat8F a b c d e f g h, 0], rest, 0]\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\naxiom take32F_branch_open : List Int → List Int\ndef take32F : List Int → List Int := fun xs => take32F_branch_open xs\nend Signet\n"
    := by native_decide

end Lambek
