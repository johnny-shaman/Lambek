import Lambek.TwentyFifthSlice

-- Lambek, twenty-sixth slice (2026-12-18)
-- Modules: one file, one scope. A neighbouring file or a standard
-- library is named by its identifier — `io@` — not by a string.
-- Selective import keeps the binding form: `say : say @ io@` binds
-- the name; a bare `say @ io@` is an expression that binds nothing,
-- so it is not a declaration form. The entry point is `main.sn`,
-- a file, not a function.
namespace Lambek

/-- A module: a name and its definitions. One file, one scope. -/
structure Module where
  name : String
  defs : Program

/-- Selective import: take one name out of a module, bind it here.
    The binding form is the declaration; there is no bare form. -/
def importOne (m : Module) (name : String) : Program :=
  match lookup m.defs name with
  | some arrow => [(name, arrow)]
  | none => []

theorem import_one_binds :
    call (importOne ⟨"io", [("say", Arrow.addN 1)]⟩ "say") "say" (lit 41)
      = lit 42 := rfl

/-- Importing a name the module does not have binds nothing;
    calling it is `!_`, as with any unknown name. -/
theorem import_missing :
    call (importOne ⟨"io", [("say", Arrow.addN 1)]⟩ "shout") "shout"
        (lit 41)
      = voidSign := rfl

/-- Direction 1: a module as Lean text — a namespace, one file's
    scope made visible. -/
def emitModule (m : Module) : String :=
  s!"namespace {m.name}\n" ++ emitDefs m.defs ++ s!"end {m.name}\n"

set_option maxRecDepth 8192 in
theorem emitModule_example :
    emitModule ⟨"io", [("say", Arrow.addN 1)]⟩
      = "namespace io\ndef say : Sign Int → Sign Int := (fun x => x.map (addValue (Value.val 1)))\nend io\n"
      := rfl

#print axioms import_one_binds
#print axioms import_missing

end Lambek
