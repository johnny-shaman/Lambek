import Lambek.HundredSecondSlice

-- Lambek, hundred-third slice (2026-12-21)
-- The opposite face of the ledger: openness written
-- where nothing is open. A trailing newline, which
-- every real file has, split into a final empty line,
-- and the full-consumption path ledgered it:
--   succ : x ? x + 1
--   succ 0
--   <newline>
-- emitted `axiom unread1_open : Sign Int` after the
-- sequent. Blank lines between definitions did the
-- same. The ledger is the audit surface, so a blank
-- line must not enter it: nothing was left unread.
--
-- Blank lines now emit nothing and take no sequence
-- number. Partly read lines and branch bodies are
-- unchanged: `x - 1` and the fib branches still
-- ledger, exactly as slices 101-102 left them.
namespace Lambek

/-- A line with nothing on it. -/
def isBlankLine (raw : String) : Bool :=
  raw.toList.all (fun c => c == ' ' || c == '\t' || c == '\r')

/-- Emit lines through the full-consumption reader,
    skipping blank lines. -/
def emitCleanLines (defs : List (String × SExpr)) :
    Nat → List String → List String
  | _, [] => []
  | n, raw :: rest =>
    if isBlankLine raw then
      emitCleanLines defs n rest
    else
      let toks := tokenize 1000 raw.toList
      match parseBareCall toks with
      | some (name, args) =>
        match lookupBody defs name with
        | some body =>
          match evalBodyAt body args with
          | some value =>
            s!"theorem sequence{n} : ({name} {String.intercalate " " (args.map toString)}) = {value} := rfl"
              :: emitCleanLines defs (n + 1) rest
          | none =>
            s!"theorem sequence{n} : (voidSign : Sign Int) = (voidSign : Sign Int) := rfl"
              :: emitCleanLines defs (n + 1) rest
        | none =>
          s!"-- warning: undefined name, absence\ntheorem sequence{n} : (voidSign : Sign Int) = (voidSign : Sign Int) := rfl"
            :: emitCleanLines defs (n + 1) rest
      | none =>
        match parseLineFull toks with
        | some (Line.defn name body) =>
          s!"def {name} : {typeOfBody body} := {emitNamed [] body}"
            :: emitCleanLines defs n rest
        | some (Line.bare expr) =>
          s!"theorem sequence{n} : {emitPlain expr} = {emitPlain expr} := rfl"
            :: emitCleanLines defs (n + 1) rest
        | none =>
          s!"axiom unread{n}_open : Sign Int"
            :: emitCleanLines defs (n + 1) rest

/-- The full-consumption file path, blank lines clean. -/
def transpileFileClean (text : String) : String :=
  let rawLines := splitLines text
  let defs := rawLines.filterMap (fun raw =>
    match parseLineFull (tokenize 1000 raw.toList) with
    | some (Line.defn name body) => some (name, body)
    | _ => none)
  "import Lambek\nopen Lambek\nnamespace Signet\n"
    ++ String.intercalate "\n" (emitCleanLines defs 0 rawLines)
    ++ "\nend Signet\n"

/-- Indentation included, blank lines clean. -/
def transpileFileIndentedClean (text : String) : String :=
  transpileFileClean
    (String.intercalate "\n"
      ((groupIndented (splitLines text)).flatMap joinGroupChecked))

/-- A trailing newline opens nothing. -/
theorem clean_trailing_newline :
    transpileFileClean "succ : x ? x + 1\nsucc 0\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\ndef succ : Int → Int := (fun x => (x + 1))\ntheorem sequence0 : (succ 0) = 1 := rfl\nend Signet\n"
    := by native_decide

/-- Blank lines between definitions open nothing and
    take no sequence number. -/
theorem clean_blank_lines :
    transpileFileClean "\nsucc : x ? x + 1\n\nsucc 0\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\ndef succ : Int → Int := (fun x => (x + 1))\ntheorem sequence0 : (succ 0) = 1 := rfl\nend Signet\n"
    := by native_decide

/-- The partly read line still ledgers: blank-line
    cleaning does not weaken full consumption. -/
theorem clean_minus_still_ledgered :
    transpileFileClean "m : x ? x - 1\nm 5\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\naxiom unread0_open : Sign Int\n-- warning: undefined name, absence\ntheorem sequence1 : (voidSign : Sign Int) = (voidSign : Sign Int) := rfl\nend Signet\n"
    := by native_decide

end Lambek
