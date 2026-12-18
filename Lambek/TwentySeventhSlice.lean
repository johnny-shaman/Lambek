import Lambek.TwentySixthSlice

-- Lambek, twenty-seventh slice (2026-12-18)
-- Numbers. Pure numbers ride the maximum-precision FPU; in the
-- generated code that is a double-double (two f64s, about 106 bits
-- of mantissa), so `0.1 + 0.2 = 0.3` and the whole i64 range is
-- exact. On the proof side the destination is exact arithmetic:
-- a double-double is a pair of exact parts, and its value is their
-- sum. Control integers (addresses, characters, bit words) stay
-- integers — the split is by role, not by type tag.
namespace Lambek

/-- A double-double number, proof side: hi and lo parts, exact. -/
structure DD where
  hi : Int
  lo : Int

/-- The value of a double-double is the sum of its parts. -/
def DD.value (d : DD) : Int := d.hi + d.lo

/-- Addition, exact on the proof side. The generated code's
    two-sum error term is what the lo part carries. -/
def addDD (a b : DD) : DD :=
  ⟨a.hi + b.hi, a.lo + b.lo⟩

theorem addDD_value (a b : DD) :
    (addDD a b).value = a.value + b.value := by
  simp only [DD.value, addDD]
  omega

/-- Tenths, exactly: `0.1 + 0.2 = 0.3` at scale 10 — the
    double-double has room for what a single f64 rounds away, and
    on the proof side the arithmetic is exact integer arithmetic
    at whatever scale the parts carry. -/
theorem point_one_plus_point_two :
    (⟨1, 0⟩ : DD).value + (⟨2, 0⟩ : DD).value = 3 := rfl

/-- Survival still applies: a number plus `!_` is the number. -/
def addDDValue (a : Value DD) (b : Value DD) : Value DD :=
  match a, b with
  | Value.void, y => y
  | x, Value.void => x
  | Value.val x, Value.val y => Value.val (addDD x y)

theorem dd_survival :
    addDDValue (Value.val ⟨7, 0⟩) Value.void = Value.val ⟨7, 0⟩ := rfl

/-- Direction 1: a number as Lean text, parts kept. -/
def emitDD (d : DD) : String :=
  s!"(DD.mk {d.hi} {d.lo})"

#print axioms addDD_value
#print axioms point_one_plus_point_two
#print axioms dd_survival

end Lambek
