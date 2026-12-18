import Lambek.ThirtiethSlice

-- Lambek, thirty-first slice (2026-12-18)
-- Sign text in, Lean text out, end to end:
--   succ : [+ 1]   -->   def succ : Sign Int → Sign Int :=
--                          (fun x => (addSign x (lit 1)))
-- The type is emitted directly; no ledger is consulted. What is
-- open would be emitted as an axiom and named in the ledger, but
-- this program is closed, so the ledger is empty.
namespace Lambek

/-- Transpile one definition from Sign text to Lean text. -/
def transpileDef (text : String) : Option String :=
  match parseDef 100 (tokenize 1000 text.toList) with
  | some (name, body) =>
      some s!"def {name} : Sign Int → Sign Int := {emitS body}"
  | none => none

/-- Transpile one expression from Sign text to Lean text. -/
def transpileExpr (text : String) : Option String :=
  match parseApp 100 (tokenize 1000 text.toList) with
  | some (expr, _) => some (emitS expr)
  | none => none

set_option maxRecDepth 65536 in
theorem transpile_succ :
    transpileDef "succ : [+ 1]"
      = some "def succ : Sign Int → Sign Int := (fun x => (addSign x (lit 1)))"
      := rfl

set_option maxRecDepth 65536 in
theorem transpile_call :
    transpileExpr "succ 0" = some "(succ (lit 0))" := rfl

-- Spec reading, end to end: `f 3 + 1` emits `f (3 + 1)`.
set_option maxRecDepth 65536 in
theorem transpile_spec_reading :
    transpileExpr "f 3 + 1"
      = some "(f (addSign (lit 3) (lit 1)))" := rfl

#print axioms transpile_succ
#print axioms transpile_spec_reading

end Lambek
