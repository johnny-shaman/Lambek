import Lambek.HundredFiftyNinthSlice

-- Lambek, hundred-sixtieth slice (2026-12-22)
-- Backtick comment lines are skipped: they
-- carry no seat, and no longer become a
-- silent call theorem. Measured on the real
-- `lexer.sn`: 27 comment lines.
namespace Lambek

/-- Comments are skipped. -/
theorem comment_lines_skipped :
    transpileFileEntrance "`comment`\nhalf : 3/4\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\ndef half : Fraction := ⟨3, 4⟩\nend Signet\n"
    := by native_decide

/-- A tab-indented comment is skipped too. -/
theorem tab_comment_skipped :
    transpileFileEntrance "\t`comment`\nhalf : 3/4\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\ndef half : Fraction := ⟨3, 4⟩\nend Signet\n"
    := by native_decide

end Lambek
