import Lambek.HundredTwentyFifthSlice

-- Lambek, hundred-twenty-sixth slice (2026-12-21)
-- One entrance. The map counted 47 entrances with
-- only one called from the current path; the
-- unified entrance of slice 125 is now the
-- entrance, and a whole fragment -- fraction,
-- branch with its threshold, arithmetic bare line
-- -- reads through it in one file.
namespace Lambek

/-- The entrance. -/
def transpileFileMain (text : String) : String :=
  transpileFileUnified text

/-- A whole fragment through one entrance. -/
theorem whole_fragment_reads :
    transpileFileMain
        "half : 3/4\nsum : n ?\n    n < 3 ? 0\n    n + sum (n - 1)\nsum 5\n3 + 4 * 2\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\ndef half : Fraction := ⟨3, 4⟩\ndef sum : Nat → Nat := fun n => evalSumRead 3 0 (n + 1) n\ntheorem sequence0 : (sum 5) = 12 := rfl\ntheorem sequence1 : (3 + (4 * 2)) = 11 := rfl\nend Signet\n"
    := by native_decide

end Lambek
