import Lambek.HundredTenthSlice

-- Lambek, hundred-eleventh slice (2026-12-21)
-- The gather vessel: `[*] 1 2 3` folds the seats
-- with multiplication, 6; `[+] 1 2 3` folds with
-- addition, 6. No comma, no map: the operator alone
-- in the vessel is the gathering arrow, and void
-- seats drop before it fires, as with the map mark.
namespace Lambek

/-- `[op] seats...`, void seats dropped. -/
def parseBareGather (toks : List Tok) :
    Option (String × List Int) :=
  match toks with
  | Tok.lbrack :: Tok.plus :: Tok.rbrack :: rest =>
      let args := rest.filterMap (fun t =>
        match t with
        | Tok.num a => some a
        | _ => none)
      let seats := rest.filter (fun t =>
        match t with
        | Tok.num _ => true
        | Tok.void => true
        | _ => false)
      if seats.length = rest.length ∧ ¬rest.isEmpty
      then some ("+", args) else none
  | Tok.lbrack :: Tok.star :: Tok.rbrack :: rest =>
      let args := rest.filterMap (fun t =>
        match t with
        | Tok.num a => some a
        | _ => none)
      let seats := rest.filter (fun t =>
        match t with
        | Tok.num _ => true
        | Tok.void => true
        | _ => false)
      if seats.length = rest.length ∧ ¬rest.isEmpty
      then some ("*", args) else none
  | _ => none

/-- Emit lines through the gather reader. -/
def emitGatherLines (defs : List (String × SExpr)) :
    Nat → List String → List String
  | _, [] => []
  | n, raw :: rest =>
    if isBlankLine raw then
      emitGatherLines defs n rest
    else
      let toks := tokenize 1000 raw.toList
      match parseBareGather toks with
      | some (op, args) =>
        let argList := String.intercalate ", " (args.map toString)
        let fnStr := if op = "+" then "(fun a x => a + x)" else "(fun a x => a * x)"
        let init := if op = "+" then 0 else 1
        let value := args.foldl (fun a x => if op = "+" then a + x else a * x) init
        s!"theorem sequence{n} : (List.foldl {fnStr} {init} [{argList}]) = {value} := rfl"
          :: emitGatherLines defs (n + 1) rest
      | none =>
      match parseBareMark toks with
      | some (op, k, args) =>
        let argList := String.intercalate ", " (args.map toString)
        let valList := String.intercalate ", "
          ((args.map (fun a => if op = "+" then a + k else a * k)).map toString)
        let fnStr := if op = "+" then s!"(fun x => x + {k})" else s!"(fun x => x * {k})"
        s!"theorem sequence{n} : (List.map {fnStr} [{argList}]) = [{valList}] := rfl"
          :: emitGatherLines defs (n + 1) rest
      | none =>
      match parseFoldDef toks with
      | some name =>
        s!"def {name} : (Int → Int → Int) → Int → List Int → Int\n  | _, a, [] => a\n  | f, a, x :: xs => {name} f (f a x) xs"
          :: emitGatherLines defs n rest
      | none =>
      match parseBareFold toks with
      | some (name, op, init, args) =>
        let argList := String.intercalate ", " (args.map toString)
        let opStr := if op = "+" then "(fun a x => a + x)" else "(fun a x => a * x)"
        let value := args.foldl (fun a x => if op = "+" then a + x else a * x) init
        s!"theorem sequence{n} : ({name} {opStr} {init} [{argList}]) = {value} := rfl"
          :: emitGatherLines defs (n + 1) rest
      | none =>
      match parseMapDef toks with
      | some name =>
        s!"def {name} : (Int → Int) → List Int → List Int\n  | _, [] => []\n  | f, x :: xs => f x :: {name} f xs"
          :: emitGatherLines defs n rest
      | none =>
      match parseBareMap toks with
      | some (name, inc, args) =>
        let argList := String.intercalate ", " (args.map toString)
        let valList := String.intercalate ", "
          ((args.map (fun a => a + inc)).map toString)
        s!"theorem sequence{n} : ({name} (fun x => x + {inc}) [{argList}]) = [{valList}] := rfl"
          :: emitGatherLines defs (n + 1) rest
      | none =>
      match parseBareCompose toks with
      | some (f, g, arg) =>
        match evalWithDefs defs 100 []
            (SExpr.call g (SExpr.call f (SExpr.lit arg))) with
        | some value =>
          s!"theorem sequence{n} : ({g} ({f} {arg})) = {value} := rfl"
            :: emitGatherLines defs (n + 1) rest
        | none =>
          s!"axiom unread{n}_open : Sign Int"
            :: emitGatherLines defs (n + 1) rest
      | none =>
      match parseBareNested toks with
      | some (f, g, arg) =>
        match evalWithDefs defs 100 []
            (SExpr.call f (SExpr.call g (SExpr.lit arg))) with
        | some value =>
          s!"theorem sequence{n} : ({f} ({g} {arg})) = {value} := rfl"
            :: emitGatherLines defs (n + 1) rest
        | none =>
          s!"axiom unread{n}_open : Sign Int"
            :: emitGatherLines defs (n + 1) rest
      | none =>
      match parseBareCall toks with
      | some (name, args) =>
        match lookupBody defs name with
        | some body =>
          match evalBodyNested defs body args with
          | some value =>
            s!"theorem sequence{n} : ({name} {String.intercalate " " (args.map toString)}) = {value} := rfl"
              :: emitGatherLines defs (n + 1) rest
          | none =>
            s!"theorem sequence{n} : (voidSign : Sign Int) = (voidSign : Sign Int) := rfl"
              :: emitGatherLines defs (n + 1) rest
        | none =>
          s!"-- warning: undefined name, absence\ntheorem sequence{n} : (voidSign : Sign Int) = (voidSign : Sign Int) := rfl"
            :: emitGatherLines defs (n + 1) rest
      | none =>
        match parseLinePointFree toks with
        | some (Line.defn name body) =>
          s!"def {name} : {typeOfBody body} := {emitCall [] body}"
            :: emitGatherLines defs n rest
        | some (Line.bare expr) =>
          s!"theorem sequence{n} : {emitPlain expr} = {emitPlain expr} := rfl"
            :: emitGatherLines defs (n + 1) rest
        | none =>
          s!"axiom unread{n}_open : Sign Int"
            :: emitGatherLines defs (n + 1) rest

/-- The gather file path. -/
def transpileFileGather (text : String) : String :=
  let rawLines := splitLines text
  let defs := rawLines.filterMap (fun raw =>
    match parseLinePointFree (tokenize 1000 raw.toList) with
    | some (Line.defn name body) => some (name, body)
    | _ => none)
  "import Lambek\nopen Lambek\nnamespace Signet\n"
    ++ String.intercalate "\n" (emitGatherLines defs 0 rawLines)
    ++ "\nend Signet\n"

/-- Indentation included, gather reader. -/
def transpileFileIndentedGather (text : String) : String :=
  transpileFileGather
    (String.intercalate "\n"
      ((groupIndented (splitLines text)).flatMap joinGroupChecked))




/-- The gather vessel folds, value on the right. -/
theorem gather_reads :
    transpileFileGather "[*] 1 2 3\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\ntheorem sequence0 : (List.foldl (fun a x => a * x) 1 [1, 2, 3]) = 6 := rfl\nend Signet\n"
    := by native_decide

/-- Addition gathers the same seats to the same 6. -/
theorem gather_add_reads :
    transpileFileGather "[+] 1 2 3\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\ntheorem sequence0 : (List.foldl (fun a x => a + x) 0 [1, 2, 3]) = 6 := rfl\nend Signet\n"
    := by native_decide

end Lambek
