import Lambek.HundredThirdSlice

-- Lambek, hundred-fourth slice (2026-12-21)
-- Reading a little more, one form at a time.
-- Two-seat mouths read only `a * b`; `x + y` ledgered.
-- One-seat mouths read `x + 1` and `x + x`, but not
-- `x * 2`. Both now read, through the same
-- full-consumption, blank-clean path. Nothing else
-- widens: `x - 1` still ledgers, branches still
-- ledger.
namespace Lambek

/-- `name : p q ? a + b` and `name : p q ? a * b`. -/
def parseTwoSeatBody : List Tok → Option Line
  | [Tok.name name, Tok.colon, Tok.name p, Tok.name q,
     Tok.question, Tok.name a, Tok.plus, Tok.name b] =>
      some (Line.defn name
        (SExpr.mouth p
          (SExpr.mouth q
            (substTwo p q
              (SExpr.add (SExpr.call a SExpr.void)
                (SExpr.call b SExpr.void))))))
  | [Tok.name name, Tok.colon, Tok.name p, Tok.name q,
     Tok.question, Tok.name a, Tok.star, Tok.name b] =>
      some (Line.defn name
        (SExpr.mouth p
          (SExpr.mouth q
            (substTwo p q
              (SExpr.mul (SExpr.call a SExpr.void)
                (SExpr.call b SExpr.void))))))
  | _ => none

/-- `name : p ? a * n` and `name : p ? n * a`. -/
def parseOneSeatMul : List Tok → Option Line
  | [Tok.name name, Tok.colon, Tok.name p,
     Tok.question, Tok.name a, Tok.star, Tok.num n] =>
      some (Line.defn name
        (SExpr.mouth p
          (substParam p
            (SExpr.mul (SExpr.call a SExpr.void) (SExpr.lit n)))))
  | [Tok.name name, Tok.colon, Tok.name p,
     Tok.question, Tok.num n, Tok.star, Tok.name a] =>
      some (Line.defn name
        (SExpr.mouth p
          (substParam p
            (SExpr.mul (SExpr.lit n) (SExpr.call a SExpr.void)))))
  | _ => none

/-- One line through the widened reader. -/
def parseLineWider (toks : List Tok) : Option Line :=
  match parseTwoSeatBody toks with
  | some line => some line
  | none =>
    match parseOneSeatMul toks with
    | some line => some line
    | none => parseLineFull toks

/-- Emit lines through the widened reader. -/
def emitWiderLines (defs : List (String × SExpr)) :
    Nat → List String → List String
  | _, [] => []
  | n, raw :: rest =>
    if isBlankLine raw then
      emitWiderLines defs n rest
    else
      let toks := tokenize 1000 raw.toList
      match parseBareCall toks with
      | some (name, args) =>
        match lookupBody defs name with
        | some body =>
          match evalBodyAt body args with
          | some value =>
            s!"theorem sequence{n} : ({name} {String.intercalate " " (args.map toString)}) = {value} := rfl"
              :: emitWiderLines defs (n + 1) rest
          | none =>
            s!"theorem sequence{n} : (voidSign : Sign Int) = (voidSign : Sign Int) := rfl"
              :: emitWiderLines defs (n + 1) rest
        | none =>
          s!"-- warning: undefined name, absence\ntheorem sequence{n} : (voidSign : Sign Int) = (voidSign : Sign Int) := rfl"
            :: emitWiderLines defs (n + 1) rest
      | none =>
        match parseLineWider toks with
        | some (Line.defn name body) =>
          s!"def {name} : {typeOfBody body} := {emitNamed [] body}"
            :: emitWiderLines defs n rest
        | some (Line.bare expr) =>
          s!"theorem sequence{n} : {emitPlain expr} = {emitPlain expr} := rfl"
            :: emitWiderLines defs (n + 1) rest
        | none =>
          s!"axiom unread{n}_open : Sign Int"
            :: emitWiderLines defs (n + 1) rest

/-- The widened file path. -/
def transpileFileWider (text : String) : String :=
  let rawLines := splitLines text
  let defs := rawLines.filterMap (fun raw =>
    match parseLineWider (tokenize 1000 raw.toList) with
    | some (Line.defn name body) => some (name, body)
    | _ => none)
  "import Lambek\nopen Lambek\nnamespace Signet\n"
    ++ String.intercalate "\n" (emitWiderLines defs 0 rawLines)
    ++ "\nend Signet\n"

/-- Indentation included, widened reader. -/
def transpileFileIndentedWider (text : String) : String :=
  transpileFileWider
    (String.intercalate "\n"
      ((groupIndented (splitLines text)).flatMap joinGroupChecked))

/-- Two seats, addition body, value on the right. -/
theorem wider_two_seat_add :
    transpileFileWider "f : x y ? x + y\nf 2 3\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\ndef f : Int → Int → Int := (fun x => (fun y => (x + y)))\ntheorem sequence0 : (f 2 3) = 5 := rfl\nend Signet\n"
    := by native_decide

/-- One seat, multiplication by a literal. -/
theorem wider_one_seat_mul :
    transpileFileWider "f : x ? x * 2\nf 3\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\ndef f : Int → Int := (fun x => (x * 2))\ntheorem sequence0 : (f 3) = 6 := rfl\nend Signet\n"
    := by native_decide

/-- Widening does not weaken the ledger: `x - 1`
    still does not read. -/
theorem wider_minus_still_ledgered :
    transpileFileWider "m : x ? x - 1\nm 5\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\naxiom unread0_open : Sign Int\n-- warning: undefined name, absence\ntheorem sequence1 : (voidSign : Sign Int) = (voidSign : Sign Int) := rfl\nend Signet\n"
    := by native_decide

end Lambek
