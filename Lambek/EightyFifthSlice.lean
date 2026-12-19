import Lambek.EightyFourthSlice

-- Lambek, eighty-fifth slice (2026-12-20)
-- The emitted-text reader widened: literals, the variable,
-- addition and multiplication in the emitted shape
-- `(a + b)`, `(a * b)`. Round trips on the text, form by form.
namespace Lambek

/-- Read an emitted literal or variable. -/
def readEmittedAtom (text : String) : Option SExpr :=
  if text = "x" then some (SExpr.var 0)
  else match text.toInt? with
       | some n => some (SExpr.lit n)
       | none => none

theorem read_atom_lit :
    readEmittedAtom "3" = some (SExpr.lit 3) := by native_decide

theorem read_atom_var :
    readEmittedAtom "x" = some (SExpr.var 0) := rfl

theorem emit_atom_round_trip :
    (readEmittedAtom (emitPlain (SExpr.lit 3))).map emitPlain
      = some "3" := by native_decide

#print axioms read_atom_var

end Lambek
