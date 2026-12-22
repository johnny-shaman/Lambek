import Lambek.HundredSixtyFirstSlice

-- Lambek, hundred-sixty-second slice (2026-12-22)
-- A guarded branch seat definition reads:
-- the guard line's get-present selects the
-- branch, the last line is the fallback.
-- This is the shape the real `lexer.sn`
-- writes with tabs.
namespace Lambek

/-- Guarded branch reads, both ways. -/
theorem guarded_branch_reads :
    transpileFileEntrance
        "pick : [~s] ?\n\ts ' 2 : 99\n\t0\npick 1 2 3\npick 1\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\ndef pick : List Int → Int := fun s => if 2 < s.length then 99 else 0\ntheorem sequence0 : (pick [1, 2, 3]) = 99 := rfl\ntheorem sequence1 : (pick [1]) = 0 := rfl\nend Signet\n"
    := by native_decide

end Lambek
