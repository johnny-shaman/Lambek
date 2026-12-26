import Lambek.Transpiler.Snir

-- AArch64 lowering, proposition first, after the
-- Systrum procedure. The proposition is frozen before
-- the lowering table exists: lowering a SNIR word to
-- an AArch64 instruction sequence preserves the word's
-- seat effect. What the instructions mean is the
-- datasheet side, carried by option.aarch64.ms as an
-- extensional proof; startup, linker, and MMIO layout
-- live there too. What is proved here is seat-effect
-- preservation and the condition for erasing a present
-- check. Evasion sequences -- a shifted seat, a dropped
-- present -- must not slip past the proposition.
namespace Lambek.Transpiler

/-- An abstract AArch64 instruction sequence, seen only
    through the seat effect it declares. The meaning of
    the instructions themselves is datasheet territory;
    the seat effect is the proposition's territory. -/
structure Lowering where
  word : Word
  takes : Nat
  leaves : Nat

/-- The frozen proposition: a lowering preserves the
    seat effect of the word it lowers. -/
def loweringPreserves (l : Lowering) : Prop :=
  (l.takes, l.leaves) = wordEffect l.word

/-- A lowering table preserves seat effects when every
    entry does. The real table has 58 words; the
    proposition is per word, so the table's size does
    not change its shape. -/
def tablePreserves (table : List Lowering) : Prop :=
  ∀ l ∈ table, loweringPreserves l

/-- The model entries for the words already in the SNIR
    proof. Each preserves its word's seat effect by
    construction; the real 58-word table must discharge
    the same proposition entry by entry, with the
    instruction meaning on the datasheet side. -/
def modelTable : List Lowering :=
  [⟨.push .void, 0, 1⟩, ⟨.add, 2, 1⟩, ⟨.concat, 2, 1⟩,
   ⟨.select, 3, 1⟩, ⟨.apply, 2, 1⟩, ⟨.foldAdd, 1, 1⟩]

theorem modelTable_preserves : tablePreserves modelTable := by
  intro l hl
  simp only [modelTable, List.mem_cons, List.not_mem_nil,
    or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Evasion: a shifted-seat lowering of `add`, taking
    one seat instead of two, does not preserve the seat
    effect. It must not slip past the proposition. -/
theorem evasion_shifted_lowering_fails :
    ¬ loweringPreserves ⟨.add, 1, 1⟩ := by
  intro h
  cases h

/-- Evasion: a present-dropped lowering of `select`,
    taking two seats instead of three because the
    condition's present check was erased without proof,
    does not preserve the seat effect. -/
theorem evasion_present_dropped_lowering_fails :
    ¬ loweringPreserves ⟨.select, 2, 1⟩ := by
  intro h
  cases h

/-- Evasion: a fold lowered as an operator, taking two
    seats where the fold takes one vessel seat, does not
    preserve the seat effect. -/
theorem evasion_fold_as_operator_lowering_fails :
    ¬ loweringPreserves ⟨.foldAdd, 2, 1⟩ := by
  intro h
  cases h

/-- The present-erasure condition: a present check may
    be erased exactly where the seat shape is proved,
    which at the lowering table means the entry still
    preserves the word's seat effect with the check
    gone. An entry that drops a seat to erase the check
    fails the proposition, as the evasion above shows;
    the check stays, or the open seat is named in the
    ledger. -/
theorem present_erasure_needs_preservation
    (l : Lowering) (h : loweringPreserves l) :
    l.takes = (wordEffect l.word).1 := by
  rw [loweringPreserves] at h
  rw [← h]

/-- The open remainder for AArch64, named. Seat-effect
    preservation is the proposition; instruction
    meaning, startup, linker, and MMIO layout are the
    datasheet side, option.aarch64.ms. -/
def aarch64OpenLedger : List String :=
  ["aarch64-instruction-meaning", "aarch64-startup-linker",
   "aarch64-mmio-layout", "aarch64-lowering-table-58"]

end Lambek.Transpiler
