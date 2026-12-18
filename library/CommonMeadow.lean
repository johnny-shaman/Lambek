import Lambek.SeventiethSlice

-- Lambek library 4: common meadow (2026-12-18)
-- A field made total: division by zero is the error element,
-- absorptive through every operation. Fraction literals are at
-- home here: `3/4` is born a fraction, `3/0` is born the error.
-- In Sign the error element is `!_`; note the meadow's error is
-- absorptive, while Sign's absence survives in arithmetic —
-- the library chooses the meadow's law inside its own scope.
namespace Lambek

/-- Meadow element: a fraction, or the error. -/
inductive Meadow where
  | frac : Fraction → Meadow
  | err : Meadow
deriving DecidableEq, Repr

/-- Division, total: by zero is the error. -/
def meadowDiv (a b : Fraction) : Meadow :=
  if b.num = 0 then Meadow.err
  else Meadow.frac ⟨a.num * b.den, a.den * b.num⟩

theorem div_by_zero_is_error :
    meadowDiv ⟨3, 1⟩ ⟨0, 1⟩ = Meadow.err := rfl

theorem fraction_divides :
    meadowDiv ⟨3, 4⟩ ⟨1, 2⟩ = Meadow.frac ⟨6, 4⟩ := rfl

/-- The error is absorptive for addition in the meadow. -/
def meadowAdd : Meadow → Meadow → Meadow
  | Meadow.err, _ => Meadow.err
  | _, Meadow.err => Meadow.err
  | Meadow.frac a, Meadow.frac b =>
      Meadow.frac ⟨a.num * b.den + b.num * a.den, a.den * b.den⟩

theorem error_absorbs_add (m : Meadow) :
    meadowAdd Meadow.err m = Meadow.err := by
  cases m <;> rfl

theorem meadow_add_example :
    meadowAdd (Meadow.frac ⟨1, 2⟩) (Meadow.frac ⟨1, 3⟩)
      = Meadow.frac ⟨5, 6⟩ := rfl

#print axioms div_by_zero_is_error
#print axioms error_absorbs_add
#print axioms meadow_add_example

end Lambek
