import Lambek.HundredSixtiethSlice

-- Lambek, hundred-sixty-first slice (2026-12-22)
-- A tab-indented body joins its seat: the
-- real `lexer.sn` writes bodies with tabs,
-- 62 tab bodies under 31 seat definitions.
namespace Lambek

/-- Tab body joins the seat. -/
theorem tab_body_joins_seat :
    transpileFileEntrance
        "isDigit : n ?\n\t(n >= 48) & (n <= 57) & n\nisDigit 53\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\ndef isDigit : Int → Value Int := fun n => andSign (andSign (geSign n 48) (leSign n 57)) (Value.val n)\ntheorem sequence0 : (isDigit 53) = Value.val 53 := rfl\nend Signet\n"
    := by native_decide

end Lambek
