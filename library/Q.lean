import Lambek.SeventiethSlice

-- Lambek library: Quantum (2026-12-18)
-- The Q was Quantum. A qubit is a gathering of amplitudes;
-- measurement is where presence decides. Gates are arrows,
-- composition is the circuit. Amplitudes kept exact as
-- fractions where the example allows.
namespace Lambek

/-- A qubit: amplitudes of |0⟩ and |1⟩, as fractions. -/
structure Qubit where
  amp0 : Fraction
  amp1 : Fraction
deriving DecidableEq, Repr

/-- |0⟩ and |1⟩. -/
def ket0 : Qubit := ⟨⟨1, 1⟩, ⟨0, 1⟩⟩
def ket1 : Qubit := ⟨⟨0, 1⟩, ⟨1, 1⟩⟩

/-- X gate flips the amplitudes. -/
def gateX (q : Qubit) : Qubit := ⟨q.amp1, q.amp0⟩

theorem x_flips : gateX ket0 = ket1 := rfl

theorem x_twice (q : Qubit) : gateX (gateX q) = q := by
  cases q; rfl

/-- Z gate negates the |1⟩ amplitude. -/
def gateZ (q : Qubit) : Qubit :=
  ⟨q.amp0, ⟨-q.amp1.num, q.amp1.den⟩⟩

theorem z_on_ket1 : gateZ ket1 = ⟨⟨0, 1⟩, ⟨-1, 1⟩⟩ := rfl

/-- Probability of measuring 0, as a fraction: amplitude squared
    for the exact examples here. -/
def prob0 (q : Qubit) : Fraction :=
  ⟨q.amp0.num * q.amp0.num, q.amp0.den * q.amp0.den⟩

theorem prob0_ket0 : prob0 ket0 = ⟨1, 1⟩ := rfl

theorem prob0_ket1 : prob0 ket1 = ⟨0, 1⟩ := rfl

#print axioms x_flips
#print axioms x_twice
#print axioms prob0_ket0

end Lambek
