import Lambek.SecondSlice

-- Lambek, third slice (2026-12-18)
-- The first fragment, in both directions at once:
--   direction 1 (transpile): `emit` turns a fragment expression into
--     Lean text.
--   direction 2 (correctness): `eval` gives the same fragment its
--     semantics, and the lemmas below pin the survival law at the
--     fragment level.
-- The fragment is deliberately tiny: literals, `!_`, and `+`.
namespace Lambek

/-- Addition on computations: strict in arrival (both sides must
    arrive), survival inside the values. -/
def addSign (x y : Sign Int) : Sign Int :=
  ⟨x.Dom ∧ y.Dom, fun h => addValue (x.get h.1) (y.get h.2)⟩

/-- The first fragment of Sign, as a tree. The spec reading is already
    applied by whoever builds this tree: `f 3 + 1` is `f (3 + 1)`. -/
inductive Expr where
  | lit : Int → Expr
  | void : Expr
  | add : Expr → Expr → Expr

/-- Direction 2: the fragment's semantics. -/
def eval : Expr → Sign Int
  | Expr.lit n => lit n
  | Expr.void => voidSign
  | Expr.add a b => addSign (eval a) (eval b)

/-- Direction 1: the fragment transpiled to Lean text. The emitted text
    names the same operations `eval` uses, so the two directions cannot
    drift apart silently: changing one without the other breaks the
    lemmas below or the emitted program's kernel check. -/
def emit : Expr → String
  | Expr.lit n => s!"(lit {n})"
  | Expr.void => "voidSign"
  | Expr.add a b => s!"(addSign {emit a} {emit b})"

/-- `7 + !_ = 7`, at the fragment level. Arrival of both sides is
    `True ∧ True`; the value is what survives. -/
theorem eval_survival :
    (eval (Expr.add (Expr.lit 7) Expr.void)).get ⟨trivial, trivial⟩
      = Value.val 7 := rfl

/-- `!_ + !_ = !_`. -/
theorem eval_void_void :
    (eval (Expr.add Expr.void Expr.void)).get ⟨trivial, trivial⟩
      = Value.void := rfl

/-- Ordinary addition still adds. -/
theorem eval_add :
    (eval (Expr.add (Expr.lit 3) (Expr.lit 4))).get ⟨trivial, trivial⟩
      = Value.val 7 := rfl

/-- The emitted text for `7 + !_`, pinned so a change in `emit` is loud. -/
theorem emit_example :
    emit (Expr.add (Expr.lit 7) Expr.void) = "(addSign (lit 7) voidSign)" := rfl

#print axioms eval_survival
#print axioms emit_example

end Lambek
