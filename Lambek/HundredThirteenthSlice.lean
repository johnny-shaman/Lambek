import Lambek.HundredTwelfthSlice

-- Lambek, hundred-thirteenth slice (2026-12-21)
-- Struct definitions read: `h : [x: 1 y: 2]` is the
-- anonymous product whose field pairs carry the type.
-- It emits as a Lean structure value through a
-- generated structure type named for the definition,
-- fields in written order. Projection stays the lens
-- side; set stays the prism side, as slice 72 noted.
namespace Lambek

/-- Field pairs `name: value` inside the vessel. -/
def parseStructFields : List Tok → Option (List (String × Int))
  | [] => some []
  | Tok.name field :: Tok.colon :: Tok.num value :: rest =>
      match parseStructFields rest with
      | some fields => some ((field, value) :: fields)
      | none => none
  | _ => none

/-- `name : [field: value ...]` as a definition. -/
def parseStructDef (toks : List Tok) : Option String :=
  match toks with
  | Tok.name name :: Tok.colon :: Tok.lbrack :: rest =>
      match rest.reverse with
      | Tok.rbrack :: innerRev =>
          match parseStructFields innerRev.reverse with
          | some fields =>
              if fields.isEmpty then none
              else
                let typeName := name ++ "Struct"
                let fieldDecls := String.intercalate "\n  "
                  (fields.map (fun fv => s!"{fv.1} : Int"))
                let fieldVals := String.intercalate ", "
                  (fields.map (fun fv => s!"{fv.1} := {fv.2}"))
                some s!"structure {typeName} where\n  {fieldDecls}\ndef {name} : {typeName} := \u007b {fieldVals} \u007d"
          | none => none
      | _ => none
  | _ => none

/-- Emit lines through the struct reader. -/
def emitStructLines (defs : List (String × SExpr)) :
    Nat → List String → List String
  | _, [] => []
  | n, raw :: rest =>
    if isBlankLine raw then
      emitStructLines defs n rest
    else
      let toks := tokenize 1000 raw.toList
      match parseStructDef toks with
      | some emitStr =>
        emitStr :: emitStructLines defs n rest
      | none =>
      match parseSubDef toks with
      | some (name, emitStr) =>
        emitStr :: emitStructLines defs n rest
      | none =>
      match parseBareSub toks with
      | some (a, b) =>
        s!"theorem sequence{n} : ({a} - {b}) = {a - b} := rfl"
          :: emitStructLines defs (n + 1) rest
      | none =>
      match parseBareGather toks with
      | some (op, args) =>
        let argList := String.intercalate ", " (args.map toString)
        let fnStr := if op = "+" then "(fun a x => a + x)" else "(fun a x => a * x)"
        let init := if op = "+" then 0 else 1
        let value := args.foldl (fun a x => if op = "+" then a + x else a * x) init
        s!"theorem sequence{n} : (List.foldl {fnStr} {init} [{argList}]) = {value} := rfl"
          :: emitStructLines defs (n + 1) rest
      | none =>
      match parseBareMark toks with
      | some (op, k, args) =>
        let argList := String.intercalate ", " (args.map toString)
        let valList := String.intercalate ", "
          ((args.map (fun a => if op = "+" then a + k else a * k)).map toString)
        let fnStr := if op = "+" then s!"(fun x => x + {k})" else s!"(fun x => x * {k})"
        s!"theorem sequence{n} : (List.map {fnStr} [{argList}]) = [{valList}] := rfl"
          :: emitStructLines defs (n + 1) rest
      | none =>
      match parseFoldDef toks with
      | some name =>
        s!"def {name} : (Int → Int → Int) → Int → List Int → Int\n  | _, a, [] => a\n  | f, a, x :: xs => {name} f (f a x) xs"
          :: emitStructLines defs n rest
      | none =>
      match parseBareFold toks with
      | some (name, op, init, args) =>
        let argList := String.intercalate ", " (args.map toString)
        let opStr := if op = "+" then "(fun a x => a + x)" else "(fun a x => a * x)"
        let value := args.foldl (fun a x => if op = "+" then a + x else a * x) init
        s!"theorem sequence{n} : ({name} {opStr} {init} [{argList}]) = {value} := rfl"
          :: emitStructLines defs (n + 1) rest
      | none =>
      match parseMapDef toks with
      | some name =>
        s!"def {name} : (Int → Int) → List Int → List Int\n  | _, [] => []\n  | f, x :: xs => f x :: {name} f xs"
          :: emitStructLines defs n rest
      | none =>
      match parseBareMap toks with
      | some (name, inc, args) =>
        let argList := String.intercalate ", " (args.map toString)
        let valList := String.intercalate ", "
          ((args.map (fun a => a + inc)).map toString)
        s!"theorem sequence{n} : ({name} (fun x => x + {inc}) [{argList}]) = [{valList}] := rfl"
          :: emitStructLines defs (n + 1) rest
      | none =>
      match parseBareCompose toks with
      | some (f, g, arg) =>
        match evalWithDefs defs 100 []
            (SExpr.call g (SExpr.call f (SExpr.lit arg))) with
        | some value =>
          s!"theorem sequence{n} : ({g} ({f} {arg})) = {value} := rfl"
            :: emitStructLines defs (n + 1) rest
        | none =>
          s!"axiom unread{n}_open : Sign Int"
            :: emitStructLines defs (n + 1) rest
      | none =>
      match parseBareNested toks with
      | some (f, g, arg) =>
        match evalWithDefs defs 100 []
            (SExpr.call f (SExpr.call g (SExpr.lit arg))) with
        | some value =>
          s!"theorem sequence{n} : ({f} ({g} {arg})) = {value} := rfl"
            :: emitStructLines defs (n + 1) rest
        | none =>
          s!"axiom unread{n}_open : Sign Int"
            :: emitStructLines defs (n + 1) rest
      | none =>
      match parseBareCall toks with
      | some (name, args) =>
        match lookupBody defs name with
        | some body =>
          match evalBodyNested defs body args with
          | some value =>
            s!"theorem sequence{n} : ({name} {String.intercalate " " (args.map toString)}) = {value} := rfl"
              :: emitStructLines defs (n + 1) rest
          | none =>
            s!"theorem sequence{n} : (voidSign : Sign Int) = (voidSign : Sign Int) := rfl"
              :: emitStructLines defs (n + 1) rest
        | none =>
          s!"-- warning: undefined name, absence\ntheorem sequence{n} : (voidSign : Sign Int) = (voidSign : Sign Int) := rfl"
            :: emitStructLines defs (n + 1) rest
      | none =>
        match parseLinePointFree toks with
        | some (Line.defn name body) =>
          s!"def {name} : {typeOfBody body} := {emitCall [] body}"
            :: emitStructLines defs n rest
        | some (Line.bare expr) =>
          s!"theorem sequence{n} : {emitPlain expr} = {emitPlain expr} := rfl"
            :: emitStructLines defs (n + 1) rest
        | none =>
          s!"axiom unread{n}_open : Sign Int"
            :: emitStructLines defs (n + 1) rest

/-- The struct file path. -/
def transpileFileStruct (text : String) : String :=
  let rawLines := splitLines text
  let defs := rawLines.filterMap (fun raw =>
    match parseSubBody (tokenize 1000 raw.toList) with
    | some entry => some entry
    | none =>
    match parseLinePointFree (tokenize 1000 raw.toList) with
    | some (Line.defn name body) => some (name, body)
    | _ => none)
  "import Lambek\nopen Lambek\nnamespace Signet\n"
    ++ String.intercalate "\n" (emitStructLines defs 0 rawLines)
    ++ "\nend Signet\n"

/-- Indentation included, struct reader. -/
def transpileFileIndentedStruct (text : String) : String :=
  transpileFileStruct
    (String.intercalate "\n"
      ((groupIndented (splitLines text)).flatMap joinGroupChecked))






/-- A struct definition reads, fields in order. -/
theorem struct_reads :
    transpileFileStruct "h : [x: 1 y: 2]\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\nstructure hStruct where\n  x : Int\n  y : Int\ndef h : hStruct := \u007b x := 1, y := 2 \u007d\nend Signet\n"
    := by native_decide

end Lambek
