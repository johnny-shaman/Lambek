import Lambek.HundredFirstSlice

-- Lambek, hundred-second slice (2026-12-21)
-- Same root, second face: leftover tokens dropped.
--   m : x ? x - 1
--   m 5
-- emitted def m := (fun x => x) and (m 5) = 5,
-- because parseDefExt read the mouth body x and
-- ignored the remaining `- 1`. The reader accepted
-- a prefix of the line as the whole line.
--
-- A line now counts as read only when the reader
-- consumes every token. A partly read line is
-- unread, and the checked path ledgers it as an
-- axiom instead of emitting the prefix as a
-- definition. Subtraction has no tree form yet,
-- so `x - 1` is honestly unread, not identity.
namespace Lambek

/-- Read a definition body, requiring full consumption. -/
def parseDefExtFull (toks : List Tok) : Option Line :=
  match toks with
  | Tok.name name :: Tok.colon :: rest =>
      match parseExt 100 rest with
      | some (SExpr.mouth param body, []) =>
          some (Line.defn name (SExpr.mouth param (substParam param body)))
      | some (body, []) => some (Line.defn name body)
      | _ => none
  | _ =>
      match parseExt 100 toks with
      | some (expr, []) => some (Line.bare expr)
      | _ => none

/-- Vessel definitions, requiring full consumption. -/
def parseDefVesselFull (toks : List Tok) : Option Line :=
  match toks with
  | Tok.name name :: Tok.colon :: rest =>
      match parseVessel 100 rest with
      | some (body, []) => some (Line.defn name body)
      | some _ => none
      | none => parseDefExtFull toks
  | _ => parseDefExtFull toks

/-- One line, read whole or not at all. -/
def parseLineFull (toks : List Tok) : Option Line :=
  match parseTwoMouthDef toks with
  | some line => some line
  | none => parseDefVesselFull toks

/-- Emit lines through the full-consumption reader. -/
def emitFullLines (defs : List (String × SExpr)) :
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
            :: emitFullLines defs (n + 1) rest
        | none =>
          s!"theorem sequence{n} : (voidSign : Sign Int) = (voidSign : Sign Int) := rfl"
            :: emitFullLines defs (n + 1) rest
      | none =>
        s!"-- warning: undefined name, absence\ntheorem sequence{n} : (voidSign : Sign Int) = (voidSign : Sign Int) := rfl"
          :: emitFullLines defs (n + 1) rest
    | none =>
      match parseLineFull toks with
      | some (Line.defn name body) =>
        s!"def {name} : {typeOfBody body} := {emitNamed [] body}"
          :: emitFullLines defs n rest
      | some (Line.bare expr) =>
        s!"theorem sequence{n} : {emitPlain expr} = {emitPlain expr} := rfl"
          :: emitFullLines defs (n + 1) rest
      | none =>
        s!"axiom unread{n}_open : Sign Int"
          :: emitFullLines defs (n + 1) rest

/-- The file path where every line is read whole. -/
def transpileFileFull (text : String) : String :=
  let rawLines := splitLines text
  let defs := rawLines.filterMap (fun raw =>
    match parseLineFull (tokenize 1000 raw.toList) with
    | some (Line.defn name body) => some (name, body)
    | _ => none)
  "import Lambek\nopen Lambek\nnamespace Signet\n"
    ++ String.intercalate "\n" (emitFullLines defs 0 rawLines)
    ++ "\nend Signet\n"

/-- Indentation included, branches and partly read
    lines both ledgered. -/
def transpileFileIndentedFull (text : String) : String :=
  transpileFileFull
    (String.intercalate "\n"
      ((groupIndented (splitLines text)).flatMap joinGroupChecked))

/-- Whole lines still read: dot and scale unchanged. -/
theorem full_dot_scale :
    transpileFileFull "dot : x y ? x * y\nscale : k x ? k * x\ndot 2 3\nscale 4 5"
      = "import Lambek\nopen Lambek\nnamespace Signet\ndef dot : Int → Int → Int := (fun x => (fun y => (x * y)))\ndef scale : Int → Int → Int := (fun k => (fun x => (k * x)))\ntheorem sequence0 : (dot 2 3) = 6 := rfl\ntheorem sequence1 : (scale 4 5) = 20 := rfl\nend Signet\n"
    := by native_decide

/-- The partly read line is ledgered, not identity. -/
theorem full_minus_ledgered :
    transpileFileFull "m : x ? x - 1\nm 5"
      = "import Lambek\nopen Lambek\nnamespace Signet\naxiom unread0_open : Sign Int\n-- warning: undefined name, absence\ntheorem sequence1 : (voidSign : Sign Int) = (voidSign : Sign Int) := rfl\nend Signet\n"
    := by native_decide

/-- An indented single body still joins and reads. -/
theorem full_indented_succ :
    transpileFileIndentedFull "succ :\n    [+ 1]\nsucc 0"
      = "import Lambek\nopen Lambek\nnamespace Signet\ndef succ : Int → Int := (fun x => (x + 1))\ntheorem sequence0 : (succ 0) = 1 := rfl\nend Signet\n"
    := by native_decide

end Lambek
