import Lambek.EightySeventhSlice

-- Lambek, eighty-eighth slice (2026-12-20)
-- A bare line's sequent carries the evaluated value on the
-- right: `(add 3) = 4`, checked extensionally, not merely
-- `(add 3) = (add 3)`. What cannot be translated is emitted
-- as absence or an axiom, never silently dropped.
namespace Lambek

/-- Emit a sequent with the evaluated value on the right. -/
def emitSequentValue (name : String) (arg value : Int) : String :=
  s!"theorem sequence0 : ({name} {arg}) = {value} := rfl"

theorem sequent_carries_value :
    emitSequentValue "add" 3 4
      = "theorem sequence0 : (add 3) = 4 := rfl" := rfl

/-- The value is the evaluator's, checked on the tree. -/
theorem add_three_is_four :
    (evalS [] [lit 3]
      (SExpr.add (SExpr.var 0) (SExpr.lit 1))).get
        ⟨trivial, trivial⟩
      = Value.val 4 := rfl

/-- Untranslatable: emitted as an axiom in the ledger,
    never dropped. -/
def emitUntranslatable (name : String) : String :=
  s!"axiom {name}_open : Sign Int"

theorem untranslatable_is_axiom :
    emitUntranslatable "mystery" = "axiom mystery_open : Sign Int"
    := rfl

#print axioms add_three_is_four
#print axioms sequent_carries_value

end Lambek
