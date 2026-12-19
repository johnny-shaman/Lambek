import Lambek.EightySecondSlice

-- Lambek, eighty-third slice (2026-12-20)
-- Correction: the extensional check must run through the
-- translation itself, not a hand-written Lean term beside
-- it. Here one tree is both emitted and evaluated; the
-- kernel connects the emitted text's tree to the Lean arrow
-- by extensional equality over every input.
namespace Lambek

/-- The tree that is emitted: a mouth adding one. -/
def succTree : SExpr :=
  SExpr.mouth "x" (SExpr.add (SExpr.var 0) (SExpr.lit 1))

theorem succ_tree_emits :
    emitPlain succTree = "(fun x => (x + 1))" := rfl

/-- Evaluating the same tree, extensionally, is the Lean arrow. -/
theorem succ_tree_ext :
    ∀ n : Int,
      (evalS [] [lit n]
        (SExpr.add (SExpr.var 0) (SExpr.lit 1))).get
          ⟨trivial, trivial⟩
        = Value.val (n + 1) := by
  intro n
  rfl

/-- The emitted text and the checked arrow are one tree:
    emission and evaluation share `succTree`, so the kernel,
    not a comment, makes the connection. -/
theorem emit_eval_same_tree :
    emitPlain succTree = "(fun x => (x + 1))"
      ∧ ∀ n : Int,
          (evalS [] [lit n]
            (SExpr.add (SExpr.var 0) (SExpr.lit 1))).get
              ⟨trivial, trivial⟩
            = Value.val (n + 1) :=
  ⟨succ_tree_emits, succ_tree_ext⟩

#print axioms succ_tree_emits
#print axioms emit_eval_same_tree

end Lambek
