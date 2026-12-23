import Lambek.TwoHundredThirtyFirstSlice

-- Lambek, two-hundred-thirty-second slice (2026-12-23)
-- Definition as a tree.
namespace Lambek

/-- A definition: name, seats, body tree. -/
structure SDef where
  name : String
  seats : List String
  body : STree
deriving Repr

/-- Emit a definition from its tree. -/
def emitDef (d : SDef) : String :=
  s!"def {d.name} := fun {String.intercalate " " d.seats} => {emitTree d.body}"

/-- Definition emit shape. -/
theorem emit_def_shape :
    emitDef ⟨"foo", ["a", "b"], .app (.name "foo") (.name "a")⟩
      = "def foo := fun a b => (foo a)" := rfl

end Lambek
