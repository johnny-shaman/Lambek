import Lambek.HundredThirtySeventhSlice

-- Lambek, hundred-thirty-eighth slice (2026-12-22)
-- The range family's remainder reads: `~^` power
-- and the character range. `[2 ~^ 0 ~ 8]` gathers
-- 1 2 4 8, exponent stepping as slice 15 modeled.
-- `[/a ~ /z]` gathers the characters, birth kept
-- on the Lean side as Char, not as numbers.
namespace Lambek

/-- Power range gathers to the end mouth. -/
theorem power_range_reads :
    transpileFileEntrance "[2 ~^ 0 ~ 8]\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\ntheorem sequence0 : (powerRangeVals 2 0 8 1000) = [1, 2, 4, 8] := rfl\nend Signet\n"
    := by native_decide

/-- Character range gathers characters. -/
theorem char_range_reads :
    transpileFileEntrance "[/a ~ /c]\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\ntheorem sequence0 : ((List.range' 97 3).map Char.ofNat) = [Char.ofNat 97, Char.ofNat 98, Char.ofNat 99] := rfl\nend Signet\n"
    := by native_decide

end Lambek
