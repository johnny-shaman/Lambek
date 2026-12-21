import Lambek.HundredFortyFirstSlice

-- Lambek, hundred-forty-second slice (2026-12-22)
-- Single `<` reads as a bare line, completing
-- the comparison family beside `<=`, `>`, `>=`,
-- and `==` (slice 139). The chain form already
-- read (slice 117); the single form answers the
-- right side when it holds, absence when not.
namespace Lambek

/-- Single `<` carries its value. -/
theorem single_lt_reads :
    transpileFileEntrance "1 < 2\n2 < 1\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\ntheorem sequence0 : (ltSign 1 2) = Value.val 2 := rfl\ntheorem sequence1 : (ltSign 2 1) = Value.void := rfl\nend Signet\n"
    := by native_decide

end Lambek
