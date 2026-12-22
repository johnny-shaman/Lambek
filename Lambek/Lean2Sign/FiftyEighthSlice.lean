import Lambek.Lean2Sign.FiftySeventhSlice
import Lambek.HundredSeventiethSlice

-- Lean2Sign, fifty-eighth slice (2026-12-22)
-- Remainder contour, and a reader fix.
-- Lambek's hundred-and-seventieth slice
-- puts `%` in the tokenizer: `7 % 2` is
-- unread by name until number birth is
-- decided. Measuring showed the reader
-- silently returned empty text for an
-- unread axiom line; it now refuses by
-- name. On `lexer.sn` unread stayed 76.
namespace Lambek
namespace Lean2Sign

/-- The reader, refusing unread axioms by name. -/
def lean2signCheckedFull (text : String) :
    Except String String :=
  if text.contains "unread" && text.contains "_open" then
    .error "lean2sign: unread axiom present"
  else lean2signOrChainFull text

theorem remainder_refused_by_name :
    (lean2signCheckedFull
      (transpileFileEntrance "7 % 2\n")).isOk = false
    := by native_decide

theorem checked_keeps_or_chain :
    lean2signCheckedFull (transpileFileEntrance
        "isNameStart : n ?\n\t0u41 <= n <= 0u5A | 0u61 <= n <= 0u7A | n = 0u5F & n\n")
      = .ok "isNameStart : n ?\n\t0u41 <= n <= 0u5A | 0u61 <= n <= 0u7A | n = 0u5F & n\n"
    := by native_decide

end Lean2Sign
end Lambek
