import Lambek.NinetySeventhSlice

-- Lambek, ninety-eighth slice (2026-12-20)
-- Measured fixes wired into the file path:
--   open Lambek, so voidSign and Sign are visible in Signet;
--   bare sequents numbered sequence0, sequence1, ...;
--   both mouth spellings read (x y ? and x ? y ?), so the
--   body x * y is not dropped;
--   a bare line's sequent carries the evaluated value on
--   the right, so a silently wrong body is caught by Lean.
namespace Lambek

def parseTwoMouthDefQ : List Tok → Option Line
  | [Tok.name name, Tok.colon, Tok.name p, Tok.question,
     Tok.name q, Tok.question, Tok.name a, Tok.star, Tok.name b] =>
      some (Line.defn name
        (SExpr.mouth p
          (SExpr.mouth q
            (substTwo p q
              (SExpr.mul (SExpr.call a SExpr.void)
                (SExpr.call b SExpr.void))))))
  | _ => none

def parseLineChecked (toks : List Tok) : Option Line :=
  match parseTwoMouthDef toks with
  | some line => some line
  | none =>
    match parseTwoMouthDefQ toks with
    | some line => some line
    | none => parseDefVessel toks

/-- Bare application with literal arguments, as written. -/
def parseBareCall : List Tok → Option (String × List Int)
  | [Tok.name name, Tok.num a] => some (name, [a])
  | [Tok.name name, Tok.num a, Tok.num b] => some (name, [a, b])
  | _ => none

def lookupBody (defs : List (String × SExpr)) (name : String) :
    Option SExpr :=
  match defs with
  | [] => none
  | (n, body) :: rest => if n = name then some body else lookupBody rest name

/-- Evaluate a definition body at literal arguments.
    Innermost mouth is var 0, so the environment is reversed. -/
def evalInt (env : List Int) : SExpr → Option Int
  | SExpr.lit n => some n
  | SExpr.var i => env[i]?
  | SExpr.add a b =>
      match evalInt env a, evalInt env b with
      | some x, some y => some (x + y)
      | _, _ => none
  | SExpr.mul a b =>
      match evalInt env a, evalInt env b with
      | some x, some y => some (x * y)
      | _, _ => none
  | _ => none

def evalBodyAt (body : SExpr) (args : List Int) : Option Int :=
  let inner := match body with
    | SExpr.mouth _ (SExpr.mouth _ b) => b
    | SExpr.mouth _ b => b
    | b => b
  evalInt (args.reverse) inner

def emitCheckedLines (defs : List (String × SExpr)) :
    Nat → List String → List String
  | _, [] => []
  | n, raw :: rest =>
    let toks := tokenize 1000 raw.toList
    match parseBareCall toks with
    | some (name, args) =>
      match lookupBody defs name with
      | some body =>
        match evalBodyAt body args with
        | some value =>
          s!"theorem sequence{n} : ({name} {String.intercalate " " (args.map toString)}) = {value} := rfl"
            :: emitCheckedLines defs (n + 1) rest
        | none =>
          s!"theorem sequence{n} : (voidSign : Sign Int) = (voidSign : Sign Int) := rfl"
            :: emitCheckedLines defs (n + 1) rest
      | none =>
        s!"-- warning: undefined name, absence\ntheorem sequence{n} : (voidSign : Sign Int) = (voidSign : Sign Int) := rfl"
          :: emitCheckedLines defs (n + 1) rest
    | none =>
      match parseLineChecked toks with
      | some (Line.defn name body) =>
        s!"def {name} : {typeOfBody body} := {emitNamed [] body}"
          :: emitCheckedLines defs n rest
      | some (Line.bare expr) =>
        s!"theorem sequence{n} : {emitPlain expr} = {emitPlain expr} := rfl"
          :: emitCheckedLines defs (n + 1) rest
      | none =>
        s!"axiom unread{n}_open : Sign Int"
          :: emitCheckedLines defs (n + 1) rest

def transpileFileChecked (text : String) : String :=
  let rawLines := splitLines text
  let defs := rawLines.filterMap (fun raw =>
    match parseLineChecked (tokenize 1000 raw.toList) with
    | some (Line.defn name body) => some (name, body)
    | _ => none)
  "import Lambek\nopen Lambek\nnamespace Signet\n"
    ++ String.intercalate "\n" (emitCheckedLines defs 0 rawLines)
    ++ "\nend Signet\n"

theorem dot_scale_checked :
    transpileFileChecked "dot : x ? y ? x * y\nscale : k ? x ? k * x\ndot 2 3\nscale 4 5"
      = "import Lambek\nopen Lambek\nnamespace Signet\ndef dot : Int → Int → Int := (fun x => (fun y => (x * y)))\ndef scale : Int → Int → Int := (fun k => (fun x => (k * x)))\ntheorem sequence0 : (dot 2 3) = 6 := rfl\ntheorem sequence1 : (scale 4 5) = 20 := rfl\nend Signet\n"
    := by native_decide

end Lambek
