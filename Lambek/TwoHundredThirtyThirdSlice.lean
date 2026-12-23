import Lambek.TwoHundredThirtySecondSlice

-- Lambek, two-hundred-thirty-third slice (2026-12-23)
-- A file is a list of definition trees.
namespace Lambek

/-- Emit a whole file from its trees. -/
def emitFile (defs : List SDef) : String :=
  String.intercalate "\n" (defs.map emitDef)

/-- File emit shape. -/
theorem emit_file_shape :
    emitFile [⟨"foo", ["a"], .name "a"⟩, ⟨"bar", ["b"], .name "b"⟩]
      = "def foo := fun a => a\ndef bar := fun b => b" := rfl

end Lambek
