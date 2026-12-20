import Lambek.HundredSixthSlice

-- Lambek, hundred-seventh slice (2026-12-21)
-- Point-free composition: `h : f g` is the same arrow
-- as `hh : x ? g (f x)`, so h x = hh x. The reader
-- had taken `f g` as a bare application value,
-- emitting def h : Int := (f g) — a wrong type that
-- Lean would reject, and (h 3) fell to absence.
-- A definition whose body is two adjacent names now
-- reads as their composition, left to right.
namespace Lambek

/-- `name : f g` — point-free composition. -/
def parsePointFree : List Tok → Option Line
  | [Tok.name name, Tok.colon, Tok.name f, Tok.name g] =>
      some (Line.defn name
        (SExpr.mouth "x"
          (SExpr.call g (SExpr.call f (SExpr.var 0)))))
  | _ => none

/-- One line through the point-free reader. -/
def parseLinePointFree (toks : List Tok) : Option Line :=
  match parsePointFree toks with
  | some line => some line
  | none => parseLineCompose toks

/-- Emit lines through the point-free reader. -/
def emitPointFreeLines (defs : List (String × SExpr)) :
    Nat → List String → List String
  | _, [] => []
  | n, raw :: rest =>
    if isBlankLine raw then
      emitPointFreeLines defs n rest
    else
      let toks := tokenize 1000 raw.toList
      match parseBareCompose toks with
      | some (f, g, arg) =>
        match evalWithDefs defs 100 []
            (SExpr.call g (SExpr.call f (SExpr.lit arg))) with
        | some value =>
          s!"theorem sequence{n} : ({g} ({f} {arg})) = {value} := rfl"
            :: emitPointFreeLines defs (n + 1) rest
        | none =>
          s!"axiom unread{n}_open : Sign Int"
            :: emitPointFreeLines defs (n + 1) rest
      | none =>
      match parseBareNested toks with
      | some (f, g, arg) =>
        match evalWithDefs defs 100 []
            (SExpr.call f (SExpr.call g (SExpr.lit arg))) with
        | some value =>
          s!"theorem sequence{n} : ({f} ({g} {arg})) = {value} := rfl"
            :: emitPointFreeLines defs (n + 1) rest
        | none =>
          s!"axiom unread{n}_open : Sign Int"
            :: emitPointFreeLines defs (n + 1) rest
      | none =>
      match parseBareCall toks with
      | some (name, args) =>
        match lookupBody defs name with
        | some body =>
          match evalBodyNested defs body args with
          | some value =>
            s!"theorem sequence{n} : ({name} {String.intercalate " " (args.map toString)}) = {value} := rfl"
              :: emitPointFreeLines defs (n + 1) rest
          | none =>
            s!"theorem sequence{n} : (voidSign : Sign Int) = (voidSign : Sign Int) := rfl"
              :: emitPointFreeLines defs (n + 1) rest
        | none =>
          s!"-- warning: undefined name, absence\ntheorem sequence{n} : (voidSign : Sign Int) = (voidSign : Sign Int) := rfl"
            :: emitPointFreeLines defs (n + 1) rest
      | none =>
        match parseLinePointFree toks with
        | some (Line.defn name body) =>
          s!"def {name} : {typeOfBody body} := {emitCall [] body}"
            :: emitPointFreeLines defs n rest
        | some (Line.bare expr) =>
          s!"theorem sequence{n} : {emitPlain expr} = {emitPlain expr} := rfl"
            :: emitPointFreeLines defs (n + 1) rest
        | none =>
          s!"axiom unread{n}_open : Sign Int"
            :: emitPointFreeLines defs (n + 1) rest

/-- The point-free file path. -/
def transpileFilePointFree (text : String) : String :=
  let rawLines := splitLines text
  let defs := rawLines.filterMap (fun raw =>
    match parseLinePointFree (tokenize 1000 raw.toList) with
    | some (Line.defn name body) => some (name, body)
    | _ => none)
  "import Lambek\nopen Lambek\nnamespace Signet\n"
    ++ String.intercalate "\n" (emitPointFreeLines defs 0 rawLines)
    ++ "\nend Signet\n"

/-- Indentation included, point-free reader. -/
def transpileFileIndentedPointFree (text : String) : String :=
  transpileFilePointFree
    (String.intercalate "\n"
      ((groupIndented (splitLines text)).flatMap joinGroupChecked))

/-- `h : f g` and `hh : x ? g (f x)` are the same
    arrow: same emission, same value. -/
theorem point_free_same_arrow :
    transpileFilePointFree
        "g : x ? x + 1\nf : x ? x * 2\nh : f g\nhh : x ? g(f x)\nh 3\nhh 3\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\ndef g : Int → Int := (fun x => (x + 1))\ndef f : Int → Int := (fun x => (x * 2))\ndef h : Int → Int := (fun x => (g (f x)))\ndef hh : Int → Int := (fun x => (g (f x)))\ntheorem sequence0 : (h 3) = 7 := rfl\ntheorem sequence1 : (hh 3) = 7 := rfl\nend Signet\n"
    := by native_decide

end Lambek
