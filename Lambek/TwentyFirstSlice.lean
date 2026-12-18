import Lambek.TwentiethSlice

-- Lambek, twenty-first slice (2026-12-18)
-- Conditional branching: the void chain. A present condition takes
-- the first branch, absence falls through to the next. This is the
-- false face of `!_` — the same isomorphism whose null face is the
-- survival law. Boolean is a selector (K/SK): present selects,
-- absent passes.
namespace Lambek

/-- Branch on presence: present takes `thenBranch`, `!_` falls
    through to `elseBranch`. -/
def branch (cond : Value Int) (thenBranch elseBranch : Sign Int) :
    Sign Int :=
  match cond with
  | Value.val _ => thenBranch
  | Value.void => elseBranch

theorem branch_present :
    branch (Value.val 1) (lit 10) (lit 20) = lit 10 := rfl

theorem branch_void_falls :
    branch Value.void (lit 10) (lit 20) = lit 20 := rfl

/-- The chain: several conditions, first present wins, absence
    keeps falling. This is how `bundle` and fall-through read. -/
def branchChain : List (Value Int × Sign Int) → Sign Int → Sign Int
  | [], fallback => fallback
  | (Value.val _, result) :: _, _ => result
  | (Value.void, _) :: rest, fallback => branchChain rest fallback

theorem chain_first_present :
    branchChain [(Value.void, lit 1), (Value.val 0, lit 2)] (lit 3)
      = lit 2 := rfl

theorem chain_all_void :
    branchChain [(Value.void, lit 1), (Value.void, lit 2)] (lit 3)
      = lit 3 := rfl

/-- Direction 1: branching as Lean text. -/
def emitBranch (cond thenBranch elseBranch : String) : String :=
  s!"(branch {cond} {thenBranch} {elseBranch})"

set_option maxRecDepth 8192 in
theorem emitBranch_example :
    emitBranch "c" "(lit 10)" "(lit 20)"
      = "(branch c (lit 10) (lit 20))" := rfl

#print axioms branch_present
#print axioms branch_void_falls
#print axioms chain_first_present

end Lambek
