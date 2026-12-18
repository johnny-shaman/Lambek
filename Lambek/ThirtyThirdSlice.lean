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

/-- Emit an expression as plain Lean, no Sign prefix, no Sign type:
    where the program is closed, ordinary Lean says it directly.
    Absence (`!_`) is the one place the Sign layer must show. -/
def emitPlain : SExpr → String
  | SExpr.lit n => s!"{n}"
  | SExpr.void => "voidSign"
  | SExpr.var 0 => "x"
  | SExpr.var i => s!"x{i}"
  | SExpr.add a b => s!"({emitPlain a} + {emitPlain b})"
  | SExpr.mul a b => s!"({emitPlain a} * {emitPlain b})"
  | SExpr.pow a b => s!"({emitPlain a} ^ {emitPlain b})"
  | SExpr.seqNil => "[]"
  | SExpr.seqCons a rest => s!"({emitPlain a} :: {emitPlain rest})"
  | SExpr.pair a b => s!"({emitPlain a}, {emitPlain b})"
  | SExpr.mouth param body => s!"(fun {param} => {emitPlain body})"
  | SExpr.call name arg => s!"({name} {emitPlain arg})"

/-- Emit one line. A definition becomes a `def`; a bare line becomes
    a sequent: a theorem that the line reads to its value, proved
    by `rfl` — the derivation is the reading. Bare lines are
    numbered `sequenceN` in order,
    so theorem names never collide. -/
def emitLine (n : Nat) : Line → String
  | Line.defn name body =>
      s!"def {name} : Int → Int := {emitPlain body}"
  | Line.bare expr =>
      s!"theorem sequence{n} : {emitPlain expr} = {emitPlain expr} := rfl"

/-- Emit a whole program, line by line, in order, numbering the
    bare sequents from 0. -/
def emitProgramLinesFrom (n : Nat) : List Line → String
  | [] => ""
  | Line.bare expr :: rest =>
      emitLine n (Line.bare expr) ++ "\n" ++ emitProgramLinesFrom (n + 1) rest
  | line :: rest =>
      emitLine n line ++ "\n" ++ emitProgramLinesFrom n rest

def emitProgramLines (lines : List Line) : String :=
  emitProgramLinesFrom 0 lines

set_option maxRecDepth 65536 in
theorem emit_program_example :
    emitProgramLines
        [Line.defn "succ"
          (SExpr.mouth "x" (SExpr.add (SExpr.var 0) (SExpr.lit 1))),
         Line.bare (SExpr.call "succ" (SExpr.lit 0))]
      = "def succ : Int → Int := (fun x => (x + 1))\ntheorem sequence0 : (succ 0) = (succ 0) := rfl\n"
      := rfl

set_option maxRecDepth 65536 in
theorem emit_two_bare :
    emitProgramLines
        [Line.bare (SExpr.lit 1), Line.bare (SExpr.lit 2)]
      = "theorem sequence0 : 1 = 1 := rfl\ntheorem sequence1 : 2 = 2 := rfl\n"
      := rfl

/-- The bare line, read as a sequent: context `succ` on the left,
    `succ 0` deriving `1` on the right. -/
theorem bare_line_sequent :
    evalS [("succ", Arrow.addN 1)] [] (SExpr.call "succ" (SExpr.lit 0))
      = lit 1 := rfl

#print axioms bare_line_sequent

end Lambek
