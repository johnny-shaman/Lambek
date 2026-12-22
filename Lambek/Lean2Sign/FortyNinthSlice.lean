import Lambek.Lean2Sign.FortyEighthSlice
import Lambek.HundredSixtyFirstSlice

-- Lean2Sign, forty-ninth slice (2026-12-22)
-- The tab body joins the seat. Lambek's
-- hundred-and-sixty-first slice counts a tab
-- as indentation and joins a lone deep body
-- to its head before emit. On `lexer.sn`
-- unread axioms fell 89 to 78 and the first
-- definition appeared. The reader returns
-- the one-line canonical writing.
namespace Lambek
namespace Lean2Sign

theorem tab_body_returns_one_line :
    lean2signModuleFull (transpileFileEntrance
        "isDigit : n ?\n\t(n >= 48) & (n <= 57) & n\nisDigit 53\n")
      = .ok "isDigit : n ? (n >= 48) & (n <= 57) & n\nisDigit 53\n"
    := by native_decide

end Lean2Sign
end Lambek
