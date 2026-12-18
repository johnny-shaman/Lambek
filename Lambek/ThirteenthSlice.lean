import Lambek.TwelfthSlice

-- Lambek, thirteenth slice (2026-12-18)
-- The coproduct sequence: adjacency gathers values into a list.
-- `!_` in a sequence binds nothing and drops out before anything
-- else sees it. `push` / `unshift` / `concat` are products of the
-- same layer — one monoid — and function application, the weakest
-- context inside the coproduct, fires only after gathering.
namespace Lambek

/-- A gathered sequence, before resolution: seats may be absent. -/
abbrev Seats : Type := List (Value Int)

/-- Resolution of a sequence: absent seats drop, present seats keep
    their order. `!_ 7` resolves to `[7]`. -/
def resolveSeats : Seats → List Int
  | [] => []
  | Value.void :: rest => resolveSeats rest
  | Value.val n :: rest => n :: resolveSeats rest

/-- Gathering is concat: adjacency of two sequences is their
    concatenation, at the same layer as `push` and `unshift`. -/
def gather (a b : Seats) : Seats := a ++ b

def pushSeat (a : Seats) (x : Value Int) : Seats := a ++ [x]

def unshiftSeat (x : Value Int) (a : Seats) : Seats := x :: a

/-- `!_ 7` resolves to `[7]`: the void seat is gone before
    application ever sees the sequence. -/
theorem resolve_void_seven :
    resolveSeats [Value.void, Value.val 7] = [7] := rfl

/-- An all-absent sequence resolves to the empty sequence,
    which read as a Sign value is `!_` itself. -/
theorem resolve_all_void :
    resolveSeats [Value.void, Value.void] = [] := rfl

/-- Same layer, one monoid: gathering is associative, so how a
    sequence was built — push, unshift, or concat — does not matter. -/
theorem gather_assoc (a b c : Seats) :
    gather (gather a b) c = gather a (gather b c) :=
  List.append_assoc a b c

/-- Push and unshift agree with concat: they are the same product. -/
theorem push_is_gather (a : Seats) (x : Value Int) :
    pushSeat a x = gather a [x] := rfl

theorem unshift_is_gather (x : Value Int) (a : Seats) :
    unshiftSeat x a = gather [x] a := rfl

/-- Resolution distributes over gathering: resolve-then-gather equals
    gather-then-resolve. The quantale law, at the sequence layer. -/
theorem resolve_gather (a b : Seats) :
    resolveSeats (gather a b) = resolveSeats a ++ resolveSeats b := by
  induction a with
  | nil => rfl
  | cons x rest ih =>
      cases x with
      | void => exact ih
      | val n =>
          simp only [gather, List.cons_append, resolveSeats]
          unfold gather at ih
          rw [ih]

/-- Direction 1: a gathered sequence as Lean text. -/
def emitSeats (xs : List String) : String :=
  "(resolveSeats [" ++ String.intercalate ", " xs ++ "])"

set_option maxRecDepth 8192 in
theorem emitSeats_example :
    emitSeats ["voidSign", "(lit 7)"]
      = "(resolveSeats [voidSign, (lit 7)])" := rfl

#print axioms resolve_void_seven
#print axioms resolve_gather

end Lambek
