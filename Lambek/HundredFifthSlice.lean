import Lambek.HundredFourthSlice

-- Lambek, hundred-fifth slice (2026-12-21)
-- Nested calls read: `h : x ? f (g x)` as a body and
-- `f (g 3)` as a bare line. The sequent still carries
-- the evaluated value, now through the definitions:
-- (f (g 3)) = 8 and (h 3) = 8. Composition is the
-- arrow form, so this is the reader catching up with
-- the category, one form at a time.
namespace Lambek

/-- `name : p ? f (g a)` — a nested call body. -/
def parseNestedBody : List Tok → Option Line
  | [Tok.name name, Tok.colon, Tok.name p, Tok.question,
     Tok.name f, Tok.lparen, Tok.name g, Tok.name a, Tok.rparen] =>
      some (Line.defn name
        (SExpr.mouth p
          (substParam p
            (SExpr.call f (SExpr.call g (SExpr.call a SExpr.void))))))
  | _ => none

/-- One line through the nested reader. -/
def parseLineNested (toks : List Tok) : Option Line :=
  match parseNestedBody toks with
  | some line => some line
  | none => parseLineWider toks

/-- `f (g n)` as a bare line. -/
def parseBareNested : List Tok → Option (String × String × Int)
  | [Tok.name f, Tok.lparen, Tok.name g, Tok.num n, Tok.rparen] =>
      some (f, g, n)
  | _ => none

/-- Emit with call and named variables. -/
def emitCall (names : List String) : SExpr → String
  | SExpr.var i => names.getD i "x"
  | SExpr.lit n => s!"{n}"
  | SExpr.mul a b => s!"({emitCall names a} * {emitCall names b})"
  | SExpr.add a b => s!"({emitCall names a} + {emitCall names b})"
  | SExpr.mouth param body =>
      s!"(fun {param} => {emitCall (param :: names) body})"
  | SExpr.call name SExpr.void => name
  | SExpr.call name arg => s!"({name} {emitCall names arg})"
  | e => emitPlain e

/-- Evaluate through definitions, fuel-bounded. -/
def evalWithDefs (defs : List (String × SExpr)) :
    Nat → List Int → SExpr → Option Int
  | 0, _, _ => none
  | _ + 1, _, SExpr.lit n => some n
  | _ + 1, env, SExpr.var i => env[i]?
  | fuel + 1, env, SExpr.add a b =>
      match evalWithDefs defs fuel env a,
          evalWithDefs defs fuel env b with
      | some x, some y => some (x + y)
      | _, _ => none
  | fuel + 1, env, SExpr.mul a b =>
      match evalWithDefs defs fuel env a,
          evalWithDefs defs fuel env b with
      | some x, some y => some (x * y)
      | _, _ => none
  | fuel + 1, env, SExpr.call name arg =>
      match lookupBody defs name,
          evalWithDefs defs fuel env arg with
      | some (SExpr.mouth _ body), some value =>
          evalWithDefs defs fuel [value] body
      | _, _ => none
  | _ + 1, _, _ => none

/-- Evaluate a definition body at literal arguments,
    through nested calls. -/
def evalBodyNested (defs : List (String × SExpr))
    (body : SExpr) (args : List Int) : Option Int :=
  let inner := match body with
    | SExpr.mouth _ (SExpr.mouth _ b) => b
    | SExpr.mouth _ b => b
    | b => b
  evalWithDefs defs 100 (args.reverse) inner

/-- Emit lines through the nested reader. -/
def emitNestedLines (defs : List (String × SExpr)) :
    Nat → List String → List String
  | _, [] => []
  | n, raw :: rest =>
    if isBlankLine raw then
      emitNestedLines defs n rest
    else
      let toks := tokenize 1000 raw.toList
      match parseBareNested toks with
      | some (f, g, arg) =>
        match evalWithDefs defs 100 []
            (SExpr.call f (SExpr.call g (SExpr.lit arg))) with
        | some value =>
          s!"theorem sequence{n} : ({f} ({g} {arg})) = {value} := rfl"
            :: emitNestedLines defs (n + 1) rest
        | none =>
          s!"axiom unread{n}_open : Sign Int"
            :: emitNestedLines defs (n + 1) rest
      | none =>
      match parseBareCall toks with
      | some (name, args) =>
        match lookupBody defs name with
        | some body =>
          match evalBodyNested defs body args with
          | some value =>
            s!"theorem sequence{n} : ({name} {String.intercalate " " (args.map toString)}) = {value} := rfl"
              :: emitNestedLines defs (n + 1) rest
          | none =>
            s!"theorem sequence{n} : (voidSign : Sign Int) = (voidSign : Sign Int) := rfl"
              :: emitNestedLines defs (n + 1) rest
        | none =>
          s!"-- warning: undefined name, absence\ntheorem sequence{n} : (voidSign : Sign Int) = (voidSign : Sign Int) := rfl"
            :: emitNestedLines defs (n + 1) rest
      | none =>
        match parseLineNested toks with
        | some (Line.defn name body) =>
          s!"def {name} : {typeOfBody body} := {emitCall [] body}"
            :: emitNestedLines defs n rest
        | some (Line.bare expr) =>
          s!"theorem sequence{n} : {emitPlain expr} = {emitPlain expr} := rfl"
            :: emitNestedLines defs (n + 1) rest
        | none =>
          s!"axiom unread{n}_open : Sign Int"
            :: emitNestedLines defs (n + 1) rest

/-- The nested-call file path. -/
def transpileFileNested (text : String) : String :=
  let rawLines := splitLines text
  let defs := rawLines.filterMap (fun raw =>
    match parseLineNested (tokenize 1000 raw.toList) with
    | some (Line.defn name body) => some (name, body)
    | _ => none)
  "import Lambek\nopen Lambek\nnamespace Signet\n"
    ++ String.intercalate "\n" (emitNestedLines defs 0 rawLines)
    ++ "\nend Signet\n"

/-- Indentation included, nested reader. -/
def transpileFileIndentedNested (text : String) : String :=
  transpileFileNested
    (String.intercalate "\n"
      ((groupIndented (splitLines text)).flatMap joinGroupChecked))

/-- A nested call body reads and evaluates. -/
theorem nested_body_reads :
    transpileFileNested
        "g : x ? x + 1\nf : x ? x * 2\nh : x ? f (g x)\nh 3\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\ndef g : Int → Int := (fun x => (x + 1))\ndef f : Int → Int := (fun x => (x * 2))\ndef h : Int → Int := (fun x => (f (g x)))\ntheorem sequence0 : (h 3) = 8 := rfl\nend Signet\n"
    := by native_decide

/-- A bare nested call carries its value. -/
theorem nested_bare_reads :
    transpileFileNested "g : x ? x + 1\nf : x ? x * 2\nf (g 3)\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\ndef g : Int → Int := (fun x => (x + 1))\ndef f : Int → Int := (fun x => (x * 2))\ntheorem sequence0 : (f (g 3)) = 8 := rfl\nend Signet\n"
    := by native_decide

end Lambek
