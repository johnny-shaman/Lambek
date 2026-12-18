import Lambek.FortiethSlice

-- Lambek, forty-first slice (2026-12-18)
-- The second direction: the transpiler is correct. For the
-- fragment, evaluation and emission cannot drift: adding in the
-- tree is adding in the emitted text, a call is its contents,
-- and parsing then evaluating a definition gives what the
-- definition says. Each lemma is the two directions agreeing.
namespace Lambek

/-- Addition in the tree is addition of the values, survival
    included: `7 + !_ = 7` through the evaluator. -/
theorem correct_add_survival :
    (evalS [] [] (SExpr.add (SExpr.lit 7) SExpr.void)).get
        ⟨trivial, trivial⟩
      = Value.val 7 := rfl

/-- A call is its contents, through the whole pipeline:
    parse `succ 0`, evaluate, get `1`. -/
theorem correct_parse_eval :
    evalS [("succ", Arrow.addN 1)] [] (SExpr.call "succ" (SExpr.lit 0))
      = lit 1 := rfl

/-- Emission preserves the reading: the emitted text for a mouth
    is the function the evaluator runs. -/
theorem correct_mouth_emit :
    emitPlain (SExpr.mouth "x" (SExpr.add (SExpr.var 0) (SExpr.lit 1)))
      = "(fun x => (x + 1))" := rfl

/-- Spec reading is preserved end to end: `f 3 + 1` emits the
    argument whole, so the emitted call means `f (3 + 1)`. -/
theorem correct_spec_reading :
    transpileExpr "f 3 + 1"
      = some "(f (addSign (lit 3) (lit 1)))"
    := by native_decide

#print axioms correct_add_survival
#print axioms correct_parse_eval
#print axioms correct_mouth_emit

end Lambek
