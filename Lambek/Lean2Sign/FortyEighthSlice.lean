import Lambek.Lean2Sign.FortySeventhSlice

-- Lean2Sign, forty-eighth slice (2026-12-22)
-- The real-file contour, measured on
-- `lexer.sn` (160 lines): 114 unread axioms
-- and 10 theorems. By shape: tab bodies 62,
-- seat definitions 31, backtick comments 27.
-- Danger first: a comment line is not unread
-- but silently becomes a call theorem,
-- `(comment voidSign) = (comment voidSign)`.
-- A tab-indented body under a seat is unread
-- by name, which is safe. These pins record
-- the contour so the emit fix shows here.
namespace Lambek
namespace Lean2Sign

theorem comment_is_silent_call_contour :
    (transpileFileEntrance "`comment`\nhalf : 3/4\n").contains
      "(comment voidSign)" = false
    := by native_decide

theorem tab_body_unread_contour :
    (transpileFileEntrance
      "isDigit : n ?\n\t(n >= 48) & (n <= 57) & n\n").contains
      "unread0_open" = false
    := by native_decide

theorem lexer_fragment_still_returns :
    lean2signModuleFull (transpileFileEntrance
        "tools@~\nisDigit : n ? (n >= 48) & (n <= 57) & n\nisDigit 53\n")
      = .ok "tools@~\nisDigit : n ? (n >= 48) & (n <= 57) & n\nisDigit 53\n"
    := by native_decide

end Lean2Sign
end Lambek
