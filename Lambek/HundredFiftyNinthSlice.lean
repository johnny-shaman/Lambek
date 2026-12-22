import Lambek.HundredFiftyEighthSlice

-- Lambek, hundred-fifty-ninth slice (2026-12-22)
-- A lexer fragment reads whole: module line,
-- digit test, and its call in one file.
namespace Lambek

/-- Lexer fragment. -/
theorem lexer_fragment_reads :
    transpileFileEntrance "tools@~\nisDigit : n ? (n >= 48) & (n <= 57) & n\nisDigit 53\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\naxiom tools_open : Int → Int\ndef isDigit : Int → Value Int := fun n => andSign (andSign (geSign n 48) (leSign n 57)) (Value.val n)\ntheorem sequence0 : (isDigit 53) = Value.val 53 := rfl\nend Signet\n"
    := by native_decide

end Lambek
