import Lambek.Lean2Sign.EightyFourthSlice
import Lambek.HundredNinetyEighthSlice

-- Lean2Sign, eighty-fifth slice (2026-12-23)
-- Nested guard-chain skeleton returns.
-- 326-line lexer.sn unread 106 to 98.
namespace Lambek
namespace Lean2Sign

theorem eq_cons_skeleton_returns :
    lean2signBkEqFull (transpileFileEntrance
        "eqConsP : a b ?\n\ta ' 1 & b ' 1 :\n\t\t(a ' 0) = (b ' 0) : eqConsP (a ' 1) (b ' 1)\n\t\t0\n\ta ' 1 : 0\n\tb ' 1 : 0\n\t1\n")
      = .ok "eqConsP : a b ?\n\teqConsP_branch a b\n"
    := by native_decide

end Lean2Sign
end Lambek
