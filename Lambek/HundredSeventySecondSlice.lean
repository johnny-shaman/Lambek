import Lambek.HundredSeventyFirstSlice

-- Lambek, hundred-seventy-second slice (2026-12-22)
-- An equality-guard branch reads, the
-- `k = 0 :` shape in `lexer.sn`.
namespace Lambek

/-- Equality guard reads, both ways. -/
theorem eq_guard_reads :
    transpileFileEntrance
        "pick : n ?\n\tn = 0 : 99\n\t0\npick 0\npick 3\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\ndef pick : Int → Int := fun n => if n = 0 then 99 else 0\ntheorem sequence0 : (pick 0) = 99 := rfl\ntheorem sequence1 : (pick 3) = 0 := rfl\nend Signet\n"
    := by native_decide

end Lambek
