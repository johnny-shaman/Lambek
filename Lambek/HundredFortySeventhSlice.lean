import Lambek.HundredFortySixthSlice

-- Lambek, hundred-forty-seventh slice (2026-12-22)
-- Delay and force read standalone: `d : $[+ 1]`
-- delays the mark, `@d 3` forces it and carries
-- the value.
namespace Lambek

/-- Delay definition and force call. -/
theorem delay_force_reads :
    transpileFileEntrance "d : $[+ 1]\n@d 3\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\ndef d : Unit → Int → Int := fun _ x => x + 1\ntheorem sequence0 : (d () 3) = 4 := rfl\nend Signet\n"
    := by native_decide

end Lambek
