import Lambek.ThirtyEighthSlice

-- Lambek, thirty-ninth slice (2026-12-18)
-- Branching and recursion in text. Branching is the void chain:
-- present takes the branch, absence falls through. Recursion is
-- a definition whose body calls its own name — the trivial
-- rewrite, applied to itself. One deep copy before recursion,
-- overwritten inside; the entry snapshot is what outside sees.
namespace Lambek

/-- The void chain: first present wins. -/
theorem text_branch_present :
    branchChain [(Value.void, lit 1), (Value.val 0, lit 7)] (lit 9)
      = lit 7 := rfl

theorem text_branch_all_void :
    branchChain [(Value.void, lit 1)] (lit 9) = lit 9 := rfl

/-- A recursive definition reads from text: the body calls its
    own name, which is the trivial rewrite applied to itself. -/
theorem parse_recursive_def :
    parseDef 10 (tokenize 100 "fact : fact 5".toList)
      = some ("fact", SExpr.call "fact" (SExpr.lit 5))
    := by native_decide

/-- Recursion by computation: the equation is the proposition. -/
theorem recursion_fact : fact 5 = 120 := rfl

theorem recursion_sum (n : Nat) :
    sumTo (n + 1) = (n + 1 : Int) + sumTo n := rfl

#print axioms text_branch_present
#print axioms text_branch_all_void
#print axioms recursion_fact
#print axioms recursion_sum

end Lambek
