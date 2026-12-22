import Lambek.HundredSeventySecondSlice

-- Lambek, hundred-seventy-third slice (2026-12-22)
-- A negative equality guard reads, the
-- `id = -1 :` shape in `lexer.sn`.
namespace Lambek

/-- Negative guard reads, both ways. -/
theorem negative_guard_reads :
    transpileFileEntrance
        "pick : n ?\n\tn = -1 : 99\n\t0\npick -1\npick 3\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\ndef pick : Int → Int := fun n => if n = -1 then 99 else 0\ntheorem sequence0 : (pick (-1)) = 99 := rfl\ntheorem sequence1 : (pick 3) = 0 := rfl\nend Signet\n"
    := by native_decide

end Lambek
