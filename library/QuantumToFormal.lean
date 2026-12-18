import Lambek.Library.Q

-- Lambek library: Quantum to formal (2026-12-18)
-- Connect a quantum computation's result trivially to classical
-- logic: a measured outcome is a proposition, and the reading
-- of the circuit that produced it is its proof. No separate
-- verification step — the result, read formally, is the proof.
namespace Lambek

/-- A measured outcome as a classical proposition: the outcome
    equals what the circuit computes. -/
def outcomeProp (q : Qubit) (measured : Qubit) : Prop :=
  measured = q

/-- The trivial bridge: computing the circuit and measuring it
    gives a proof of the outcome proposition, by `rfl`. -/
theorem quantum_to_formal (q : Qubit) : outcomeProp q q := rfl

/-- X on |0⟩ measures |1⟩: the classical statement, proved by
    the computation itself. -/
theorem x_outcome_formal : outcomeProp (gateX ket0) ket1 := rfl

/-- Probability 1 outcomes are classical certainties: measuring
    |0⟩ gives 0, as a formal statement about the fraction. -/
theorem ket0_certain : prob0 ket0 = ⟨1, 1⟩ := rfl

/-- Probability 0 outcomes are classical impossibilities. -/
theorem ket1_impossible : prob0 ket1 = ⟨0, 1⟩ := rfl

#print axioms quantum_to_formal
#print axioms x_outcome_formal

end Lambek
