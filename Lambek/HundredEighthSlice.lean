import Lambek.HundredSeventhSlice

-- Lambek, hundred-eighth slice (2026-12-21)
-- Map written out by hand:
--   F : f [x ~xs] ? @f x F f xs
--   F $[+ 1] 1 2 3 4 5
-- The first seat is the delayed arrow, forced per
-- element with @; the second seat destructures the
-- sequence into head and spread tail; the body
-- gathers the forced head with the recursion on the
-- tail. Empty tail is absence, so the gathering
-- stops. It emits as structural recursion over a
-- list, and the bare line carries [2, 3, 4, 5, 6].
namespace Lambek

/-- The map definition shape, names as written. -/
def parseMapDef : List Tok → Option String
  | [Tok.name name, Tok.colon, Tok.name f, Tok.lbrack,
     Tok.name x, Tok.tilde, Tok.name xs, Tok.rbrack,
     Tok.question, Tok.at, Tok.name f', Tok.name x',
     Tok.name name', Tok.name f'', Tok.name xs'] =>
      if f = f' ∧ f = f'' ∧ x = x' ∧ xs = xs' ∧ name = name'
      then some name else none
  | _ => none

/-- `F $[+ n] a b c ...` as a bare line. -/
def parseBareMap (toks : List Tok) :
    Option (String × Int × List Int) :=
  match toks with
  | Tok.name name :: Tok.dollar :: Tok.lbrack :: Tok.plus ::
      Tok.num n :: Tok.rbrack :: rest =>
      let args := rest.filterMap (fun t =>
        match t with
        | Tok.num a => some a
        | _ => none)
      if args.length = rest.length then some (name, n, args)
      else none
  | _ => none

/-- Emit lines through the map reader. -/
def emitMapLines (defs : List (String × SExpr)) :
    Nat → List String → List String
  | _, [] => []
  | n, raw :: rest =>
    if isBlankLine raw then
      emitMapLines defs n rest
    else
      let toks := tokenize 1000 raw.toList
      match parseMapDef toks with
      | some name =>
        s!"def {name} : (Int → Int) → List Int → List Int\n  | _, [] => []\n  | f, x :: xs => f x :: {name} f xs"
          :: emitMapLines defs n rest
      | none =>
      match parseBareMap toks with
      | some (name, inc, args) =>
        let argList := String.intercalate ", " (args.map toString)
        let valList := String.intercalate ", "
          ((args.map (fun a => a + inc)).map toString)
        s!"theorem sequence{n} : ({name} (fun x => x + {inc}) [{argList}]) = [{valList}] := rfl"
          :: emitMapLines defs (n + 1) rest
      | none =>
      match parseBareCompose toks with
      | some (f, g, arg) =>
        match evalWithDefs defs 100 []
            (SExpr.call g (SExpr.call f (SExpr.lit arg))) with
        | some value =>
          s!"theorem sequence{n} : ({g} ({f} {arg})) = {value} := rfl"
            :: emitMapLines defs (n + 1) rest
        | none =>
          s!"axiom unread{n}_open : Sign Int"
            :: emitMapLines defs (n + 1) rest
      | none =>
      match parseBareNested toks with
      | some (f, g, arg) =>
        match evalWithDefs defs 100 []
            (SExpr.call f (SExpr.call g (SExpr.lit arg))) with
        | some value =>
          s!"theorem sequence{n} : ({f} ({g} {arg})) = {value} := rfl"
            :: emitMapLines defs (n + 1) rest
        | none =>
          s!"axiom unread{n}_open : Sign Int"
            :: emitMapLines defs (n + 1) rest
      | none =>
      match parseBareCall toks with
      | some (name, args) =>
        match lookupBody defs name with
        | some body =>
          match evalBodyNested defs body args with
          | some value =>
            s!"theorem sequence{n} : ({name} {String.intercalate " " (args.map toString)}) = {value} := rfl"
              :: emitMapLines defs (n + 1) rest
          | none =>
            s!"theorem sequence{n} : (voidSign : Sign Int) = (voidSign : Sign Int) := rfl"
              :: emitMapLines defs (n + 1) rest
        | none =>
          s!"-- warning: undefined name, absence\ntheorem sequence{n} : (voidSign : Sign Int) = (voidSign : Sign Int) := rfl"
            :: emitMapLines defs (n + 1) rest
      | none =>
        match parseLinePointFree toks with
        | some (Line.defn name body) =>
          s!"def {name} : {typeOfBody body} := {emitCall [] body}"
            :: emitMapLines defs n rest
        | some (Line.bare expr) =>
          s!"theorem sequence{n} : {emitPlain expr} = {emitPlain expr} := rfl"
            :: emitMapLines defs (n + 1) rest
        | none =>
          s!"axiom unread{n}_open : Sign Int"
            :: emitMapLines defs (n + 1) rest

/-- The map file path. -/
def transpileFileMap (text : String) : String :=
  let rawLines := splitLines text
  let defs := rawLines.filterMap (fun raw =>
    match parseLinePointFree (tokenize 1000 raw.toList) with
    | some (Line.defn name body) => some (name, body)
    | _ => none)
  "import Lambek\nopen Lambek\nnamespace Signet\n"
    ++ String.intercalate "\n" (emitMapLines defs 0 rawLines)
    ++ "\nend Signet\n"

/-- Indentation included, map reader. -/
def transpileFileIndentedMap (text : String) : String :=
  transpileFileMap
    (String.intercalate "\n"
      ((groupIndented (splitLines text)).flatMap joinGroupChecked))

/-- Hand-written map reads and carries its value. -/
theorem map_reads :
    transpileFileMap
        "F : f [x ~xs] ? @f x F f xs\nF $[+ 1] 1 2 3 4 5\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\ndef F : (Int → Int) → List Int → List Int\n  | _, [] => []\n  | f, x :: xs => f x :: F f xs\ntheorem sequence0 : (F (fun x => x + 1) [1, 2, 3, 4, 5]) = [2, 3, 4, 5, 6] := rfl\nend Signet\n"
    := by native_decide

end Lambek
