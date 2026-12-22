import Lambek.Lean2Sign.SeventiethSlice
import Lambek.HundredEightyFourthSlice

-- Lean2Sign, seventy-first slice (2026-12-22)
-- Suffixed callee guard returns through
-- the block-guard reader. Selfhost unread
-- 121 to 118.
namespace Lambek
namespace Lean2Sign

theorem suffixed_callee_guard_returns :
    lean2signBlockGuardFull (transpileFileEntrance
        "convBlockF : [~b] [~tl] ?\n\tb ' 32 : convJoinF (take32F b) tl\n\tcbFwdF b tl\n")
      = .ok "convBlockF : [~b] [~tl] ?\n\tb ' 32 : convJoinF (take32F b) tl\n\tcbFwdF b tl\n"
    := by native_decide

end Lean2Sign
end Lambek
