import Lambek.Lean2Sign.FortySixthSlice
import Lambek.HundredFiftyNinthSlice

-- Lean2Sign, forty-seventh slice (2026-12-22)
-- The lexer fragment whole. Lambek's
-- hundred-and-fifty-ninth slice reads
-- `tools@~`, the `isDigit` definition and
-- `isDigit 53` in one file. The module
-- reader first dropped the module line
-- when a def stood beside it; the guard
-- now tells a module line from a selective
-- import by whether the def carries the
-- same name.
namespace Lambek
namespace Lean2Sign

theorem lexer_fragment_whole_returns :
    lean2signModuleFull (transpileFileEntrance
        "tools@~\nisDigit : n ? (n >= 48) & (n <= 57) & n\nisDigit 53\n")
      = .ok "tools@~\nisDigit : n ? (n >= 48) & (n <= 57) & n\nisDigit 53\n"
    := by native_decide

theorem lexer_whole_keeps_selective_import :
    lean2signModuleFull (transpileFileEntrance
        "say : say @ io@\n")
      = .ok "say : say @ io@\n"
    := by native_decide

end Lean2Sign
end Lambek
