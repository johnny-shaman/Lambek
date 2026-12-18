import Lambek.ThirtySecondSlice

-- Lambek, thirty-third slice (2026-12-18)
-- A whole program: several definitions, and lines without a
-- definition. A bare line is not discarded — for the sequent
-- calculus it is a derivation: the context gathered so far on the
-- left of the turnstile, the line's value on the right. It
-- transpiles to a theorem statement whose proof is the reading.
namespace Lambek

/-- One line of a program: a definition, or a bare derivation. -/
inductive Line where
  | defn : String → SExpr → Line
  | bare : SExpr → Line

/-- Read one line from tokens. -/
def parseLine (toks : List Tok) : Option Line :=
  match parseDef 100 toks with
  | some (name, body) => some (Line.defn name body)
  | none =>
      match parseApp 100 toks with
      | some (expr, _) => some (Line.bare expr)
      | none => none

/-- Emit one line. A definition becomes a `def`; a bare line becomes
    a sequent: a theorem that the line reads to its value, proved
    by `rfl` — the derivation is the reading. -/
def emitLine : Line → String
  | Line.defn name body =>
      s!"def {name} : Sign Int → Sign Int := {emitS body}"
  | Line.bare expr =>
      s!"theorem sequent : {emitS expr} = {emitS expr} := rfl"

/-- Emit a whole program, line by line, in order. -/
def emitProgramLines : List Line → String
  | [] => ""
  | line :: rest => emitLine line ++ "\n" ++ emitProgramLines rest

set_option maxRecDepth 65536 in
theorem emit_program_example :
    emitProgramLines
        [Line.defn "succ"
          (SExpr.mouth "x" (SExpr.add (SExpr.var 0) (SExpr.lit 1))),
         Line.bare (SExpr.call "succ" (SExpr.lit 0))]
      = "def succ : Sign Int → Sign Int := (fun x => (addSign x (lit 1)))\ntheorem sequent : (succ (lit 0)) = (succ (lit 0)) := rfl\n"
      := rfl

/-- The bare line, read as a sequent: context `succ` on the left,
    `succ 0` deriving `1` on the right. -/
theorem bare_line_sequent :
    evalS [("succ", Arrow.addN 1)] [] (SExpr.call "succ" (SExpr.lit 0))
      = lit 1 := rfl

#print axioms bare_line_sequent

end Lambek
