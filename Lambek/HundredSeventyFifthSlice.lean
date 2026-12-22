import Lambek.HundredSeventyFourthSlice

-- Lambek, hundred-seventy-fifth slice (2026-12-22)
-- Spread, plain, spread seats read:
-- the `[~cell] i [~bk]` shape.
namespace Lambek

/-- Three-seat mixed shape reads, both ways. -/
theorem three_seat_mixed_reads :
    transpileFileEntrance
        "keepBk : [~cell] i [~bk] ?\n\tbk\nkeepBk [1] 2 [3, 4]\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\ndef keepBk : List Int → Int → List Int → List Int := fun cell i bk => bk\ntheorem sequence0 : (keepBk [1] 2 [3, 4]) = [3, 4] := rfl\nend Signet\n"
    := by native_decide

end Lambek
