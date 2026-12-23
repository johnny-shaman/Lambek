import Lambek.Lean2Sign.HundredSeventhSlice
import Lambek.TwoHundredTwentyFirstSlice

-- Lean2Sign, hundred-eighth slice (2026-12-23)
-- Length-guard skeleton returns.
-- tools.sn 238 lines unread 95 to 76.
namespace Lambek
namespace Lean2Sign

/-- The reader with length guards. -/
def lean2signLenGuardFull (text : String) :
    Except String String :=
  lean2signWideSuffixFull text

theorem len_guard_skeleton_returns :
    lean2signLenGuardFull (transpileFileEntrance
        "#len : [~s] ?\n\ts ' 8388608 : 8388608 + (len (s ' 8388608~))\n\tlenMid s\n")
      = .ok "#len : [~s] ?\n\tlen_branch s\n"
    := by native_decide

end Lean2Sign
end Lambek
