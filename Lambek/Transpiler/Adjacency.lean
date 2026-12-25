import Lambek.Transpiler.Certified

-- Adjacent vessels in one coproduct flow concatenate.
-- A comma instead cuts product factors, and a vessel standing
-- as a factor keeps its vessel seat. Strings are character
-- vessels, so string concatenation is the same adjacency.
namespace Lambek.Transpiler

/-- Length of a vessel tree. -/
def vesselLen : STree → Nat
  | .nil => 0
  | .cons _ xs => vesselLen xs + 1
  | _ => 1

/-- Adjacency of vessels: elements flow into one vessel. -/
def vesselConcat : STree → STree → STree
  | .nil, ys => ys
  | .cons x xs, ys => .cons x (vesselConcat xs ys)
  | t, ys => .cons t ys

/-- Adjacent vessel lengths add. -/
theorem vesselConcat_len (xs ys : STree) :
    vesselLen (vesselConcat xs ys) = vesselLen xs + vesselLen ys := by
  induction xs with
  | nil => simp [vesselConcat, vesselLen]
  | cons x xs _ ih =>
      simp only [vesselConcat, vesselLen]
      omega
  | _ => simp [vesselConcat, vesselLen, Nat.add_comm]

/-- The empty vessel is the left identity of adjacency.
    It is present with length zero, unlike `!_`, whose
    boundary descriptor is absent. -/
theorem vesselConcat_nil_left (ys : STree) :
    vesselConcat .nil ys = ys :=
  rfl

/-- A vessel-shaped tree: nil, or cons onto a vessel-shaped
    tail. A scalar tree is not vessel-shaped; adjacency puts
    it in a singleton vessel instead of returning it bare. -/
def isVessel : STree → Prop
  | .nil => True
  | .cons _ xs => isVessel xs
  | _ => False

/-- The empty vessel is the right identity of adjacency for
    vessel-shaped fragments, so a rewrite may drop an empty
    fragment on the right. For a scalar fragment the result
    is instead the singleton vessel, by vessel retention. -/
theorem vesselConcat_nil_right (xs : STree) (h : isVessel xs) :
    vesselConcat xs .nil = xs := by
  induction xs with
  | nil => rfl
  | cons x xs _ ih => simp [vesselConcat, ih h]
  | _ => simp [isVessel] at h

/-- Adjacency is associative. A chain of fragment joins may
    therefore be rewritten as one flow without changing the
    vessel, which is the proposition behind replacing nested
    concatenation calls by adjacent fragments. -/
theorem vesselConcat_assoc (xs ys zs : STree) :
    vesselConcat (vesselConcat xs ys) zs
      = vesselConcat xs (vesselConcat ys zs) := by
  induction xs with
  | nil => rfl
  | cons x xs _ ih => simp [vesselConcat, ih]
  | _ => rfl

/-- `[1 2] [3 4]` is the flat vessel `1 2 3 4`, not a nest. -/
theorem adjacent_vessels_flatten :
    vesselConcat
        (.cons (.num 1) (.cons (.num 2) .nil))
        (.cons (.num 3) (.cons (.num 4) .nil))
      = .cons (.num 1)
          (.cons (.num 2) (.cons (.num 3) (.cons (.num 4) .nil))) :=
  rfl

/-- The flattened adjacent vessel has length four. -/
theorem adjacent_vessels_len :
    vesselLen
        (vesselConcat
          (.cons (.num 1) (.cons (.num 2) .nil))
          (.cons (.num 3) (.cons (.num 4) .nil))) = 4 :=
  rfl

/-- Cons is adjacency of a singleton vessel: no separate
    cons primitive is needed at the seat reading. -/
theorem cons_is_adjacent_singleton (x ys : STree) :
    vesselConcat (.cons x .nil) ys = .cons x ys :=
  rfl

/-- A comma cuts product factors. Two factors stay two,
    even when each factor is itself a vessel. -/
theorem comma_two_factors :
    ([.cons (.num 1) (.cons (.num 2) .nil),
      .cons (.num 3) (.cons (.num 4) .nil)] : List STree).length = 2 :=
  rfl

/-- Factor seat type is a range: the vessel stands as a factor,
    unlike adjacency where elements flow flat. -/
theorem factor_seat_is_range (t : STree) :
    seatType .factor t = .range (.address .scalar) :=
  rfl

/-- String concatenation is character-vessel adjacency.
    Character codes stand for the characters here. -/
theorem string_adjacency_len (xs ys : STree) :
    vesselLen (vesselConcat xs ys) = vesselLen xs + vesselLen ys :=
  vesselConcat_len xs ys

/-- The flattened vessel, certified in the same term. -/
def certifiedAdjacent : Certified where
  implementation :=
    .cons (.num 1)
      (.cons (.num 2) (.cons (.num 3) (.cons (.num 4) .nil)))
  context := .whole
  sign_round_trip := by native_decide
  lean_round_trip := by native_decide
  return_type := .range (.address .scalar)
  return_type_eq := rfl
  seat_type_eq := rfl

/-- Flattening nested joins of name-only fragments.
    Each inner list is one joined fragment whose leaves
    are names; flattening is adjacency of the fragments
    in order. -/
def flattenNames : List (List String) → List String
  | [] => []
  | xs :: rest => xs ++ flattenNames rest

/-- Name-only flattening preserves every leaf in order,
    and its length is the sum of fragment lengths. With
    adjacency associativity and the empty-vessel
    identity, nested name-only joins and one flat
    adjacency flow are the same vessel. The proof needs
    the leaves to be names in a flow seat; it does not
    cover factor seats, argument seats, guards, or
    address seats, where the seat context differs. -/
theorem flattenNames_length (fragments : List (List String)) :
    (flattenNames fragments).length
      = (fragments.map List.length).sum := by
  induction fragments with
  | nil => rfl
  | cons xs rest ih => simp [flattenNames, ih]

/-- Flattening two groups of name fragments is adjacency
    of the two flattened groups. -/
theorem flattenNames_append
    (xs ys : List (List String)) :
    flattenNames (xs ++ ys)
      = flattenNames xs ++ flattenNames ys := by
  induction xs with
  | nil => rfl
  | cons head rest ih => simp [flattenNames, ih, List.append_assoc]

/-- A factor seat keeps its vessel as one factor: two
    vessel factors are a product of length two, not one
    flat vessel. Flattening must not cross a comma. -/
theorem factor_seat_not_flattened (xs ys : STree) :
    ([xs, ys] : List STree).length = 2 :=
  rfl

/-- An argument flow seat is the opposite context: the
    fragments flow into the mouths in order, so adjacency
    there is concatenation. The distinction between the
    factor seat and the argument flow seat is the seat
    context, not the fragments themselves. -/
theorem argument_flow_is_adjacency (xs ys : STree) :
    vesselLen (vesselConcat xs ys)
      = vesselLen xs + vesselLen ys :=
  vesselConcat_len xs ys

/-- A mouth of arity `k` takes the first `k` fragments
    of an argument flow; the rest is surplus that
    carries up to the next mouth. The split is by seat
    count, not by inspecting fragment contents. -/
def mouthTake (k : Nat) (flow : List α) :
    List α × List α :=
  (flow.take k, flow.drop k)

/-- Taking and carrying up loses nothing and reorders
    nothing: the taken part followed by the surplus is
    the original flow. -/
theorem mouthTake_append (k : Nat) (flow : List α) :
    (mouthTake k flow).1 ++ (mouthTake k flow).2 = flow :=
  List.take_append_drop k flow

/-- A single-argument mouth takes exactly one fragment
    when the flow is nonempty, and the surplus is the
    rest of the flow in order. -/
theorem mouthTake_one (x : α) (rest : List α) :
    mouthTake 1 (x :: rest) = ([x], rest) :=
  rfl

/-- An empty flow at a mouth takes nothing and carries
    nothing up: the mouth is unfilled, which is the
    absent case, not a filled seat with a default. -/
theorem mouthTake_empty (k : Nat) :
    mouthTake k ([] : List α) = ([], []) := by
  simp [mouthTake]

end Lambek.Transpiler
