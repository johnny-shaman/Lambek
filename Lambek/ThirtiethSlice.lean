import Lambek.TwentyNinthSlice

-- Lambek, thirtieth slice (2026-12-18)
-- The reader proper: tokens to tree, spec reading normative.
-- Application binds weakest, inside the coproduct: the sequence
-- gathers first, `+` binds tighter than application, so
-- `f 3 + 1` reads as `f (3 + 1)`. A definition is `name : body`.
namespace Lambek

/-- Parse a primary: number, `!_`, name, or `[+ n]` point-free. -/
def parsePrimary : List Tok → Option (SExpr × List Tok)
  | Tok.num n :: rest => some (SExpr.lit n, rest)
  | Tok.void :: rest => some (SExpr.void, rest)
  | Tok.name name :: rest => some (SExpr.call name (SExpr.void), rest)
  | Tok.lbrack :: Tok.plus :: Tok.num n :: Tok.rbrack :: rest =>
      some (SExpr.mouth "x" (SExpr.add (SExpr.var 0) (SExpr.lit n)), rest)
  | _ => none

/-- Parse `a + b`, tighter than application. -/
def parseAdd (fuel : Nat) : List Tok → Option (SExpr × List Tok)
  | [] => none
  | toks =>
      match parsePrimary toks with
      | none => none
      | some (lhs, Tok.plus :: rest) =>
          match fuel with
          | 0 => some (lhs, Tok.plus :: rest)
          | fuel + 1 =>
              match parseAdd fuel rest with
              | some (rhs, rest') => some (SExpr.add lhs rhs, rest')
              | none => some (lhs, Tok.plus :: rest)
      | some result => some result

/-- Parse application: a name followed by an argument expression.
    Weakest binding: the argument is read whole, `+` and all. -/
def parseApp (fuel : Nat) : List Tok → Option (SExpr × List Tok)
  | toks@(Tok.name _ :: Tok.plus :: _) => parseAdd fuel toks
  | Tok.name name :: rest =>
      match parseAdd fuel rest with
      | some (arg, rest') => some (SExpr.call name arg, rest')
      | none => some (SExpr.call name SExpr.void, rest)
  | toks => parseAdd fuel toks

/-- Parse a definition: `name : body`. -/
def parseDef (fuel : Nat) : List Tok → Option (String × SExpr)
  | Tok.name name :: Tok.colon :: rest =>
      match parseApp fuel rest with
      | some (body, _) => some (name, body)
      | none => none
  | _ => none

/-- `succ 0` reads as a call. -/
theorem parse_succ_call :
    parseApp 10 [Tok.name "succ", Tok.num 0]
      = some (SExpr.call "succ" (SExpr.lit 0), []) := rfl

/-- Spec reading: `f 3 + 1` is `f (3 + 1)`, application weakest. -/
theorem parse_spec_reading :
    parseApp 10 [Tok.name "f", Tok.num 3, Tok.plus, Tok.num 1]
      = some (SExpr.call "f" (SExpr.add (SExpr.lit 3) (SExpr.lit 1)), [])
      := rfl

/-- `succ : [+ 1]` reads as a definition whose body is a mouth. -/
theorem parse_succ_def :
    parseDef 10 [Tok.name "succ", Tok.colon, Tok.lbrack, Tok.plus,
        Tok.num 1, Tok.rbrack]
      = some ("succ",
          SExpr.mouth "x" (SExpr.add (SExpr.var 0) (SExpr.lit 1)))
      := rfl

#print axioms parse_succ_call
#print axioms parse_spec_reading
#print axioms parse_succ_def

end Lambek
