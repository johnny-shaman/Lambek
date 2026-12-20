import Lambek.HundredThirteenthSlice

-- Lambek, hundred-fourteenth slice (2026-12-21)
-- Ranges as bare lines: `[1 ~ 4]` gathers 1 2 3,
-- end excluded, as slice 14 pinned. The descriptor
-- is not materialized beyond the gathering; the
-- sequent carries the gathered list.
namespace Lambek

/-- `[lo ~ hi]` as a bare line. -/
def parseBareRange : List Tok → Option (Int × Int)
  | [Tok.lbrack, Tok.num lo, Tok.tilde, Tok.num hi, Tok.rbrack] =>
      some (lo, hi)
  | _ => none

/-- Emit lines through the range reader. -/
def emitRangeLines (defs : List (String × SExpr)) :
    Nat → List String → List String
  | _, [] => []
  | n, raw :: rest =>
    if isBlankLine raw then
      emitRangeLines defs n rest
    else
      let toks := tokenize 1000 raw.toList
      match parseBareRange toks with
      | some (lo, hi) =>
        let vals := (List.range (hi - lo).toNat).map
          (fun i => lo + Int.ofNat i)
        let valList := String.intercalate ", " (vals.map toString)
        s!"theorem sequence{n} : (List.range' {lo} {(hi - lo).toNat}) = [{valList}] := rfl"
          :: emitRangeLines defs (n + 1) rest
      | none =>
      match parseStructDef toks with
      | some emitStr =>
        emitStr :: emitRangeLines defs n rest
      | none =>
      match parseSubDef toks with
      | some (name, emitStr) =>
        emitStr :: emitRangeLines defs n rest
      | none =>
      match parseBareSub toks with
      | some (a, b) =>
        s!"theorem sequence{n} : ({a} - {b}) = {a - b} := rfl"
          :: emitRangeLines defs (n + 1) rest
      | none =>
      match parseBareGather toks with
      | some (op, args) =>
        let argList := String.intercalate ", " (args.map toString)
        let fnStr := if op = "+" then "(fun a x => a + x)" else "(fun a x => a * x)"
        let init := if op = "+" then 0 else 1
        let value := args.foldl (fun a x => if op = "+" then a + x else a * x) init
        s!"theorem sequence{n} : (List.foldl {fnStr} {init} [{argList}]) = {value} := rfl"
          :: emitRangeLines defs (n + 1) rest
      | none =>
      match parseBareMark toks with
      | some (op, k, args) =>
        let argList := String.intercalate ", " (args.map toString)
        let valList := String.intercalate ", "
          ((args.map (fun a => if op = "+" then a + k else a * k)).map toString)
        let fnStr := if op = "+" then s!"(fun x => x + {k})" else s!"(fun x => x * {k})"
        s!"theorem sequence{n} : (List.map {fnStr} [{argList}]) = [{valList}] := rfl"
          :: emitRangeLines defs (n + 1) rest
      | none =>
      match parseFoldDef toks with
      | some name =>
        s!"def {name} : (Int → Int → Int) → Int → List Int → Int\n  | _, a, [] => a\n  | f, a, x :: xs => {name} f (f a x) xs"
          :: emitRangeLines defs n rest
      | none =>
      match parseBareFold toks with
      | some (name, op, init, args) =>
        let argList := String.intercalate ", " (args.map toString)
        let opStr := if op = "+" then "(fun a x => a + x)" else "(fun a x => a * x)"
        let value := args.foldl (fun a x => if op = "+" then a + x else a * x) init
        s!"theorem sequence{n} : ({name} {opStr} {init} [{argList}]) = {value} := rfl"
          :: emitRangeLines defs (n + 1) rest
      | none =>
      match parseMapDef toks with
      | some name =>
        s!"def {name} : (Int → Int) → List Int → List Int\n  | _, [] => []\n  | f, x :: xs => f x :: {name} f xs"
          :: emitRangeLines defs n rest
      | none =>
      match parseBareMap toks with
      | some (name, inc, args) =>
        let argList := String.intercalate ", " (args.map toString)
        let valList := String.intercalate ", "
          ((args.map (fun a => a + inc)).map toString)
        s!"theorem sequence{n} : ({name} (fun x => x + {inc}) [{argList}]) = [{valList}] := rfl"
          :: emitRangeLines defs (n + 1) rest
      | none =>
      match parseBareCompose toks with
      | some (f, g, arg) =>
        match evalWithDefs defs 100 []
            (SExpr.call g (SExpr.call f (SExpr.lit arg))) with
        | some value =>
          s!"theorem sequence{n} : ({g} ({f} {arg})) = {value} := rfl"
            :: emitRangeLines defs (n + 1) rest
        | none =>
          s!"axiom unread{n}_open : Sign Int"
            :: emitRangeLines defs (n + 1) rest
      | none =>
      match parseBareNested toks with
      | some (f, g, arg) =>
        match evalWithDefs defs 100 []
            (SExpr.call f (SExpr.call g (SExpr.lit arg))) with
        | some value =>
          s!"theorem sequence{n} : ({f} ({g} {arg})) = {value} := rfl"
            :: emitRangeLines defs (n + 1) rest
        | none =>
          s!"axiom unread{n}_open : Sign Int"
            :: emitRangeLines defs (n + 1) rest
      | none =>
      match parseBareCall toks with
      | some (name, args) =>
        match lookupBody defs name with
        | some body =>
          match evalBodyNested defs body args with
          | some value =>
            s!"theorem sequence{n} : ({name} {String.intercalate " " (args.map toString)}) = {value} := rfl"
              :: emitRangeLines defs (n + 1) rest
          | none =>
            s!"theorem sequence{n} : (voidSign : Sign Int) = (voidSign : Sign Int) := rfl"
              :: emitRangeLines defs (n + 1) rest
        | none =>
          s!"-- warning: undefined name, absence\ntheorem sequence{n} : (voidSign : Sign Int) = (voidSign : Sign Int) := rfl"
            :: emitRangeLines defs (n + 1) rest
      | none =>
        match parseLinePointFree toks with
        | some (Line.defn name body) =>
          s!"def {name} : {typeOfBody body} := {emitCall [] body}"
            :: emitRangeLines defs n rest
        | some (Line.bare expr) =>
          s!"theorem sequence{n} : {emitPlain expr} = {emitPlain expr} := rfl"
            :: emitRangeLines defs (n + 1) rest
        | none =>
          s!"axiom unread{n}_open : Sign Int"
            :: emitRangeLines defs (n + 1) rest

/-- The range file path. -/
def transpileFileRange (text : String) : String :=
  let rawLines := splitLines text
  let defs := rawLines.filterMap (fun raw =>
    match parseSubBody (tokenize 1000 raw.toList) with
    | some entry => some entry
    | none =>
    match parseLinePointFree (tokenize 1000 raw.toList) with
    | some (Line.defn name body) => some (name, body)
    | _ => none)
  "import Lambek\nopen Lambek\nnamespace Signet\n"
    ++ String.intercalate "\n" (emitRangeLines defs 0 rawLines)
    ++ "\nend Signet\n"

/-- Indentation included, range reader. -/
def transpileFileIndentedRange (text : String) : String :=
  transpileFileRange
    (String.intercalate "\n"
      ((groupIndented (splitLines text)).flatMap joinGroupChecked))







/-- The range gathers, end excluded. -/
theorem range_reads :
    transpileFileRange "[1 ~ 4]\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\ntheorem sequence0 : (List.range' 1 3) = [1, 2, 3] := rfl\nend Signet\n"
    := by native_decide

end Lambek
