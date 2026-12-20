import Lambek.NinetyEighthSlice

-- Lambek, ninety-ninth slice (2026-12-20)
-- Dynamic bound slice, and where its security is said.
-- Same boundary as the $/@ adjudication (slice 97):
--   decided statically / at compile time
--     -> the len bound rides in the type; a slice whose end
--        passes the length cannot be written, and its length
--        is exactly the span asked for (present, not clamped)
--   decided only at run time
--     -> the VM clamps; whatever indices arrive, nothing
--        outside the vessel is ever read
-- The mini / TS-evaluate divergence (mini accepts the dynamic
-- bound slice, TS evaluate is always !_) stays open in the
-- ledger as a named proposition, not asserted: parity entry
-- is what closes it.
namespace Lambek

/-- Taking, said here so the security statements below rest
    on nothing outside this file. -/
def takeN {α : Type} : Nat → List α → List α
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, a :: xs => a :: takeN n xs

def dropN {α : Type} : Nat → List α → List α
  | 0, xs => xs
  | _ + 1, [] => []
  | n + 1, _ :: xs => dropN n xs

theorem mem_takeN {α : Type} {a : α} :
    ∀ {n : Nat} {xs : List α}, a ∈ takeN n xs → a ∈ xs
  | 0, _, h => by cases h
  | _ + 1, [], h => by cases h
  | _ + 1, _ :: _, h => by
      cases h with
      | head => exact List.Mem.head _
      | tail _ h => exact List.Mem.tail _ (mem_takeN h)

theorem mem_dropN {α : Type} {a : α} :
    ∀ {n : Nat} {xs : List α}, a ∈ dropN n xs → a ∈ xs
  | 0, _, h => h
  | _ + 1, [], h => by cases h
  | _ + 1, _ :: _, h => List.Mem.tail _ (mem_dropN h)

theorem length_takeN_le {α : Type} :
    ∀ (n : Nat) (xs : List α), (takeN n xs).length ≤ xs.length
  | 0, _ => Nat.zero_le _
  | _ + 1, [] => Nat.zero_le _
  | n + 1, _ :: xs => Nat.succ_le_succ (length_takeN_le n xs)

theorem length_takeN_of_le {α : Type} :
    ∀ {n : Nat} {xs : List α}, n ≤ xs.length →
      (takeN n xs).length = n
  | 0, _, _ => rfl
  | _ + 1, [], h => by cases h
  | n + 1, _ :: xs, h =>
      congrArg Nat.succ (length_takeN_of_le (Nat.le_of_succ_le_succ h))

theorem length_dropN {α : Type} :
    ∀ (n : Nat) (xs : List α),
      (dropN n xs).length = xs.length - n
  | 0, _ => rfl
  | n + 1, [] => (Nat.zero_sub (n + 1)).symm
  | n + 1, _ :: xs => by
      show (dropN n xs).length = xs.length + 1 - (n + 1)
      exact (length_dropN n xs).trans
        (Nat.succ_sub_succ xs.length n).symm

/-- A slice whose bounds are decided before the run: the end
    bound is carried as a proof against the length. -/
def sliceBounded {α : Type} (xs : List α) (i j : Nat)
    (_hij : i ≤ j) (_hj : j ≤ xs.length) : List α :=
  takeN (j - i) (dropN i xs)

/-- Present, not clamped: a bounded slice has exactly the
    span it asked for. -/
theorem sliceBounded_length {α : Type} (xs : List α) (i j : Nat)
    (hij : i ≤ j) (hj : j ≤ xs.length) :
    (sliceBounded xs i j hij hj).length = j - i := by
  unfold sliceBounded
  have hlen := length_dropN i xs
  exact length_takeN_of_le (hlen ▸ Nat.sub_le_sub_right hj i)

/-- Nothing outside the vessel is read. -/
theorem sliceBounded_mem {α : Type} {xs : List α} {i j : Nat}
    {hij : i ≤ j} {hj : j ≤ xs.length} {a : α}
    (h : a ∈ sliceBounded xs i j hij hj) : a ∈ xs :=
  mem_dropN (mem_takeN h)

/-- The VM side: indices decided only at run time. The end is
    clamped to the length before the slice is taken, so the
    read stays inside whatever arrives. -/
def sliceVM {α : Type} (xs : List α) (i j : Nat) : List α :=
  takeN (min j xs.length - i) (dropN i xs)

/-- Clamping never invents: every element read was in the
    vessel. This is the security statement for the dynamic
    case, and it needs no hypothesis on i or j. -/
theorem sliceVM_mem {α : Type} {xs : List α} {i j : Nat} {a : α}
    (h : a ∈ sliceVM xs i j) : a ∈ xs :=
  mem_dropN (mem_takeN h)

/-- Nor does it read past the end: the clamped slice is no
    longer than what remains after i. -/
theorem sliceVM_length_le {α : Type} (xs : List α) (i j : Nat) :
    (sliceVM xs i j).length ≤ xs.length - i := by
  unfold sliceVM
  rw [← length_dropN]
  exact length_takeN_le _ _

/-- Where the two sides meet: when the run-time indices turn
    out to satisfy the bound, clamping changes nothing and
    the VM slice is the bounded slice. -/
theorem sliceVM_eq_bounded {α : Type} (xs : List α) (i j : Nat)
    (hij : i ≤ j) (hj : j ≤ xs.length) :
    sliceVM xs i j = sliceBounded xs i j hij hj := by
  unfold sliceVM sliceBounded
  rw [Nat.min_eq_left hj]

/-- The open place, named and not asserted. mini accepts the
    dynamic bound slice (clamping at the end, as sliceVM);
    TS evaluate answers !_ for it today. Parity entry is the
    statement that the TS reading agrees with the clamped
    reading; until then it sits in the ledger as this
    proposition, with the TS reading left as a parameter. -/
def DynamicSliceParity
    (tsSlice : List Int → Nat → Nat → Option (List Int)) : Prop :=
  ∀ (xs : List Int) (i j : Nat), tsSlice xs i j = some (sliceVM xs i j)

#print axioms sliceBounded_length
#print axioms sliceVM_mem
#print axioms sliceVM_length_le
#print axioms sliceVM_eq_bounded

end Lambek
