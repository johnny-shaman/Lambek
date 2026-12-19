import Lambek.SeventyFifthSlice
import Lambek.Library.CommonMeadow

-- Lambek, seventy-sixth slice (2026-12-19)
-- The fraction literal body: attached `3/4` is born a fraction,
-- spaced `3 / 4` is division. In the common meadow the
-- fraction is not crushed to an error first, so `3/0 * 0 = 3`.
-- Indentation blocks group lines under their head.
namespace Lambek

theorem fraction_literal_born :
    tokenize 100 "3/4".toList = [Tok.fracLit 3 4]
    := by native_decide

theorem spaced_division_program :
    tokenize 100 "3 / 4".toList
      = [Tok.num 3, Tok.slash, Tok.num 4]
    := by native_decide

theorem meadow_fraction_cancels :
    meadowMulFrac ⟨3, 0⟩ ⟨0, 1⟩ = ⟨3, 1⟩ := rfl

#print axioms meadow_fraction_cancels

end Lambek
