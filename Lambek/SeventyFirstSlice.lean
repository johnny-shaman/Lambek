import Lambek.SeventiethSlice

-- Lambek, seventy-first slice (2026-12-19)
-- Wiring the extended reader into the program reader: mouths,
-- products, and vessels in definitions, not only in isolation.
-- The mouth's parameter becomes the variable in its body.
namespace Lambek

/-- Replace a parameter name's bare occurrence by the variable. -/
def substParam (param : String) : SExpr → SExpr
  | SExpr.call name SExpr.void =>
      if name = param then SExpr.var 0 else SExpr.call name SExpr.void
  | SExpr.add a b => SExpr.add (substParam param a) (substParam param b)
  | SExpr.mul a b => SExpr.mul (substParam param a) (substParam param b)
  | SExpr.pow a b => SExpr.pow (substParam param a) (substParam param b)
  | SExpr.pair a b => SExpr.pair (substParam param a) (substParam param b)
  | SExpr.seqCons a b =>
      SExpr.seqCons (substParam param a) (substParam param b)
  | SExpr.call name arg => SExpr.call name (substParam param arg)
  | SExpr.mouth p body => SExpr.mouth p (substParam param body)
  | e => e

/-- Read a definition body with the extended reader. -/
def parseDefExt (toks : List Tok) : Option Line :=
  match toks with
  | Tok.name name :: Tok.colon :: rest =>
      match parseExt 100 rest with
      | some (SExpr.mouth param body, _) =>
          some (Line.defn name (SExpr.mouth param (substParam param body)))
      | some (body, _) => some (Line.defn name body)
      | none => none
  | _ =>
      match parseExt 100 toks with
      | some (expr, _) => some (Line.bare expr)
      | none => none

/-- Transpile a whole file through the extended reader. -/
def transpileFileExt (text : String) : String :=
  emitProgramLines
    ((splitLines text).filterMap
      (fun line => parseDefExt (tokenize 1000 line.toList)))

theorem mouth_def_transpiles :
    transpileFileExt "add : x? x + 1\nadd 3"
      = "def add : Int → Int := (fun x => (x + 1))\ntheorem sequence0 : (add 3) = (add 3) := rfl\n"
    := by native_decide

theorem product_def_transpiles :
    transpileFileExt "p : 3, 4"
      = "def p : Int → Int := (3, 4)\n"
    := by native_decide

end Lambek
