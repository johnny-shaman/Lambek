import Lambek.HundredFifthSlice

-- Lambek, hundred-sixth slice (2026-12-21)
-- Composition without parentheses: `f g x` reads as
-- `g (f x)`. Adjacent arrows apply left to right:
-- f first, then g. The body form `h : x ? f g x` and
-- the bare form `f g 3` both carry the value 7
-- (g after f: (3 * 2) + 1), through the definitions,
-- as slice 105 did for the parenthesized form.
namespace Lambek

/-- `name : p ? f g a` — composition body. -/
def parseComposeBody : List Tok → Option Line
  | [Tok.name name, Tok.colon, Tok.name p, Tok.question,
     Tok.name f, Tok.name g, Tok.name a] =>
      some (Line.defn name
        (SExpr.mouth p
          (substParam p
            (SExpr.call g (SExpr.call f (SExpr.call a SExpr.void))))))
  | _ => none

/-- One line through the composition reader. -/
def parseLineCompose (toks : List Tok) : Option Line :=
  match parseComposeBody toks with
  | some line => some line
  | none => parseLineNested toks

/-- `f g n` as a bare line. -/
def parseBareCompose : List Tok → Option (String × String × Int)
  | [Tok.name f, Tok.name g, Tok.num n] => some (f, g, n)
  | _ => none

/-- Emit lines through the composition reader. -/
def emitComposeLines (defs : List (String × SExpr)) :
    Nat → List String → List String
  | _, [] => []
  | n, raw :: rest =>
    if isBlankLine raw then
      emitComposeLines defs n rest
    else
      let toks := tokenize 1000 raw.toList
      match parseBareCompose toks with
      | some (f, g, arg) =>
        match evalWithDefs defs 100 []
            (SExpr.call g (SExpr.call f (SExpr.lit arg))) with
        | some value =>
          s!"theorem sequence{n} : ({g} ({f} {arg})) = {value} := rfl"
            :: emitComposeLines defs (n + 1) rest
        | none =>
          s!"axiom unread{n}_open : Sign Int"
            :: emitComposeLines defs (n + 1) rest
      | none =>
      match parseBareNested toks with
      | some (f, g, arg) =>
        match evalWithDefs defs 100 []
            (SExpr.call f (SExpr.call g (SExpr.lit arg))) with
        | some value =>
          s!"theorem sequence{n} : ({f} ({g} {arg})) = {value} := rfl"
            :: emitComposeLines defs (n + 1) rest
        | none =>
          s!"axiom unread{n}_open : Sign Int"
            :: emitComposeLines defs (n + 1) rest
      | none =>
      match parseBareCall toks with
      | some (name, args) =>
        match lookupBody defs name with
        | some body =>
          match evalBodyNested defs body args with
          | some value =>
            s!"theorem sequence{n} : ({name} {String.intercalate " " (args.map toString)}) = {value} := rfl"
              :: emitComposeLines defs (n + 1) rest
          | none =>
            s!"theorem sequence{n} : (voidSign : Sign Int) = (voidSign : Sign Int) := rfl"
              :: emitComposeLines defs (n + 1) rest
        | none =>
          s!"-- warning: undefined name, absence\ntheorem sequence{n} : (voidSign : Sign Int) = (voidSign : Sign Int) := rfl"
            :: emitComposeLines defs (n + 1) rest
      | none =>
        match parseLineCompose toks with
        | some (Line.defn name body) =>
          s!"def {name} : {typeOfBody body} := {emitCall [] body}"
            :: emitComposeLines defs n rest
        | some (Line.bare expr) =>
          s!"theorem sequence{n} : {emitPlain expr} = {emitPlain expr} := rfl"
            :: emitComposeLines defs (n + 1) rest
        | none =>
          s!"axiom unread{n}_open : Sign Int"
            :: emitComposeLines defs (n + 1) rest

/-- The composition file path. -/
def transpileFileCompose (text : String) : String :=
  let rawLines := splitLines text
  let defs := rawLines.filterMap (fun raw =>
    match parseLineCompose (tokenize 1000 raw.toList) with
    | some (Line.defn name body) => some (name, body)
    | _ => none)
  "import Lambek\nopen Lambek\nnamespace Signet\n"
    ++ String.intercalate "\n" (emitComposeLines defs 0 rawLines)
    ++ "\nend Signet\n"

/-- Indentation included, composition reader. -/
def transpileFileIndentedCompose (text : String) : String :=
  transpileFileCompose
    (String.intercalate "\n"
      ((groupIndented (splitLines text)).flatMap joinGroupChecked))

/-- Composition body reads as the nested arrow. -/
theorem compose_body_reads :
    transpileFileCompose
        "g : x ? x + 1\nf : x ? x * 2\nh : x ? f g x\nh 3\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\ndef g : Int → Int := (fun x => (x + 1))\ndef f : Int → Int := (fun x => (x * 2))\ndef h : Int → Int := (fun x => (g (f x)))\ntheorem sequence0 : (h 3) = 7 := rfl\nend Signet\n"
    := by native_decide

/-- Bare composition carries its value. -/
theorem compose_bare_reads :
    transpileFileCompose "g : x ? x + 1\nf : x ? x * 2\nf g 3\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\ndef g : Int → Int := (fun x => (x + 1))\ndef f : Int → Int := (fun x => (x * 2))\ntheorem sequence0 : (g (f 3)) = 7 := rfl\nend Signet\n"
    := by native_decide

end Lambek
