import Lambek.Lean2Sign.HundredSixthSlice
import Lambek.TwoHundredTwentiethSlice

-- Lean2Sign, hundred-seventh slice (2026-12-23)
-- Wide-seat suffix skeleton returns.
-- 332-line lexer.sn unread 1 to 0.
namespace Lambek
namespace Lean2Sign

/-- The reader with wide-seat suffixes. -/
def lean2signWideSuffixFull (text : String) :
    Except String String :=
  lean2signBkOuterGoFull text

theorem wide_suffix_skeleton_returns :
    lean2signWideSuffixFull (transpileFileEntrance
        "take32F : [a b c d e f g h i j k l m n o p q r s t u v w x y z a1 b1 c1 d1 e1 f1 ~rest] ?\n\t[[cat8F a b c d e f g h, 0], rest, 0]\n")
      = .ok "#take32F : [~xs] ?\n\ttake32F_branch xs\n"
    := by native_decide

end Lean2Sign
end Lambek
