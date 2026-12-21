import Lambek.HundredThirtySeventhSlice

-- Lambek, hundred-thirty-eighth slice (2026-12-22)
-- The range family's remainder reads: `~^` power
-- and the character range. `[2 ~^ 2 ~ 65536]`
-- gathers 2 4 16 256 65536: the operator applied
-- repeatedly, as in the rest of the family.
-- (Corrected 2026-12-22; exponent stepping was
-- the wrong reading.)
-- `[/a ~ /z]` gathers the characters, birth kept
-- on the Lean side as Char, not as numbers.
namespace Lambek

/-- Power range gathers to the end mouth. -/
theorem power_range_reads :
    transpileFileEntrance "[2 ~^ 2 ~ 65536]\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\ntheorem sequence0 : (powerRangeVals 2 2 65536 1000) = [2, 4, 16, 256, 65536] := rfl\nend Signet\n"
    := by native_decide

/-- Character range gathers characters. -/
theorem char_range_reads :
    transpileFileEntrance "[/a ~ /c]\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\ntheorem sequence0 : ((List.range' 97 3).map Char.ofNat) = [Char.ofNat 97, Char.ofNat 98, Char.ofNat 99] := rfl\nend Signet\n"
    := by native_decide

end Lambek
