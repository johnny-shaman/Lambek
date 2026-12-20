import Lambek.HundredFifteenthSlice

-- Lambek, hundred-sixteenth slice (2026-12-21)
-- The range family as bare lines, end mouth written:
--   [1 ~+ 2 ~ 7]  gathers 1 3 5 7
--   [7 ~- 2 ~ 1]  gathers 7 5 3 1
--   [1 ~* 2 ~ 8]  gathers 1 2 4 8
--   [8 ~/ 2 ~ 1]  gathers 8 4 2 1
-- The end mouth is included when the gathering
-- lands on it, as with [1 ~ 4] = 1 2 3 4.
namespace Lambek

/-- `[a ~op d ~ end]` as a bare line. -/
def parseBareRangeFamily : List Tok →
    Option (String × Int × Int × Int)
  | [Tok.lbrack, Tok.num a, Tok.tilde, Tok.plus, Tok.num d,
     Tok.tilde, Tok.num e, Tok.rbrack] => some ("~+", a, d, e)
  | [Tok.lbrack, Tok.num a, Tok.tilde, Tok.minus, Tok.num d,
     Tok.tilde, Tok.num e, Tok.rbrack] => some ("~-", a, d, e)
  | [Tok.lbrack, Tok.num a, Tok.tilde, Tok.star, Tok.num d,
     Tok.tilde, Tok.num e, Tok.rbrack] => some ("~*", a, d, e)
  | [Tok.lbrack, Tok.num a, Tok.tilde, Tok.slash, Tok.num d,
     Tok.tilde, Tok.num e, Tok.rbrack] => some ("~/", a, d, e)
  | _ => none

/-- Gather until the end mouth, fuel-bounded. -/
def rangeFamilyGo (form : String) (d e : Int) :
    Nat → Int → List Int
  | 0, _ => []
  | fuel + 1, a =>
      let before : Bool := match form with
        | "~-" => a >= e
        | "~/" => a >= e
        | _ => a <= e
      if before then
        let next := match form with
          | "~+" => a + d
          | "~-" => a - d
          | "~*" => a * d
          | _ => a / d
        a :: rangeFamilyGo form d e fuel next
      else []

/-- The gathered seats of a range-family form. -/
def rangeFamilyVals (form : String) (a d e : Int) : List Int :=
  rangeFamilyGo form d e 1000 a

/-- Emit lines through the range-family reader. -/
def emitFamilyLines (defs : List (String × SExpr)) :
    Nat → List String → List String
  | _, [] => []
  | n, raw :: rest =>
    if isBlankLine raw then
      emitFamilyLines defs n rest
    else
      let toks := tokenize 1000 raw.toList
      match parseBareRangeFamily toks with
      | some (form, a, d, end_) =>
        let vals := rangeFamilyVals form a d end_
        let valList := String.intercalate ", " (vals.map toString)
        s!"theorem sequence{n} : (rangeFamilyVals \"{form}\" {a} {d} {end_}) = [{valList}] := rfl"
          :: emitFamilyLines defs (n + 1) rest
      | none =>
      match parseBareGet toks with
      | some (name, idx) =>
        match lookupBody defs name with
        | some body =>
          match seqValues body with
          | some vals =>
            match vals[idx.toNat]? with
            | some value =>
              s!"theorem sequence{n} : ({name}[{idx}]?) = some {value} := rfl"
                :: emitFamilyLines defs (n + 1) rest
            | none =>
              s!"theorem sequence{n} : (voidSign : Sign Int) = (voidSign : Sign Int) := rfl"
                :: emitFamilyLines defs (n + 1) rest
          | none =>
            s!"axiom unread{n}_open : Sign Int"
              :: emitFamilyLines defs (n + 1) rest
        | none =>
          s!"-- warning: undefined name, absence\ntheorem sequence{n} : (voidSign : Sign Int) = (voidSign : Sign Int) := rfl"
            :: emitFamilyLines defs (n + 1) rest
      | none =>
      match parseBareRange toks with
      | some (lo, hi) =>
        let vals := (List.range (hi - lo + 1).toNat).map
          (fun i => lo + Int.ofNat i)
        let valList := String.intercalate ", " (vals.map toString)
        s!"theorem sequence{n} : (List.range' {lo} {(hi - lo + 1).toNat}) = [{valList}] := rfl"
          :: emitFamilyLines defs (n + 1) rest
      | none =>
      match parseStructDef toks with
      | some emitStr =>
        emitStr :: emitFamilyLines defs n rest
      | none =>
      match parseSubDef toks with
      | some (name, emitStr) =>
        emitStr :: emitFamilyLines defs n rest
      | none =>
      match parseBareSub toks with
      | some (a, b) =>
        s!"theorem sequence{n} : ({a} - {b}) = {a - b} := rfl"
          :: emitFamilyLines defs (n + 1) rest
      | none =>
      match parseBareGather toks with
      | some (op, args) =>
        let argList := String.intercalate ", " (args.map toString)
        let fnStr := if op = "+" then "(fun a x => a + x)" else "(fun a x => a * x)"
        let init := if op = "+" then 0 else 1
        let value := args.foldl (fun a x => if op = "+" then a + x else a * x) init
        s!"theorem sequence{n} : (List.foldl {fnStr} {init} [{argList}]) = {value} := rfl"
          :: emitFamilyLines defs (n + 1) rest
      | none =>
      match parseBareMark toks with
      | some (op, k, args) =>
        let argList := String.intercalate ", " (args.map toString)
        let valList := String.intercalate ", "
          ((args.map (fun a => if op = "+" then a + k else a * k)).map toString)
        let fnStr := if op = "+" then s!"(fun x => x + {k})" else s!"(fun x => x * {k})"
        s!"theorem sequence{n} : (List.map {fnStr} [{argList}]) = [{valList}] := rfl"
          :: emitFamilyLines defs (n + 1) rest
      | none =>
      match parseFoldDef toks with
      | some name =>
        s!"def {name} : (Int → Int → Int) → Int → List Int → Int\n  | _, a, [] => a\n  | f, a, x :: xs => {name} f (f a x) xs"
          :: emitFamilyLines defs n rest
      | none =>
      match parseBareFold toks with
      | some (name, op, init, args) =>
        let argList := String.intercalate ", " (args.map toString)
        let opStr := if op = "+" then "(fun a x => a + x)" else "(fun a x => a * x)"
        let value := args.foldl (fun a x => if op = "+" then a + x else a * x) init
        s!"theorem sequence{n} : ({name} {opStr} {init} [{argList}]) = {value} := rfl"
          :: emitFamilyLines defs (n + 1) rest
      | none =>
      match parseMapDef toks with
      | some name =>
        s!"def {name} : (Int → Int) → List Int → List Int\n  | _, [] => []\n  | f, x :: xs => f x :: {name} f xs"
          :: emitFamilyLines defs n rest
      | none =>
      match parseBareMap toks with
      | some (name, inc, args) =>
        let argList := String.intercalate ", " (args.map toString)
        let valList := String.intercalate ", "
          ((args.map (fun a => a + inc)).map toString)
        s!"theorem sequence{n} : ({name} (fun x => x + {inc}) [{argList}]) = [{valList}] := rfl"
          :: emitFamilyLines defs (n + 1) rest
      | none =>
      match parseBareCompose toks with
      | some (f, g, arg) =>
        match evalWithDefs defs 100 []
            (SExpr.call g (SExpr.call f (SExpr.lit arg))) with
        | some value =>
          s!"theorem sequence{n} : ({g} ({f} {arg})) = {value} := rfl"
            :: emitFamilyLines defs (n + 1) rest
        | none =>
          s!"axiom unread{n}_open : Sign Int"
            :: emitFamilyLines defs (n + 1) rest
      | none =>
      match parseBareNested toks with
      | some (f, g, arg) =>
        match evalWithDefs defs 100 []
            (SExpr.call f (SExpr.call g (SExpr.lit arg))) with
        | some value =>
          s!"theorem sequence{n} : ({f} ({g} {arg})) = {value} := rfl"
            :: emitFamilyLines defs (n + 1) rest
        | none =>
          s!"axiom unread{n}_open : Sign Int"
            :: emitFamilyLines defs (n + 1) rest
      | none =>
      match parseBareCall toks with
      | some (name, args) =>
        match lookupBody defs name with
        | some body =>
          match evalBodyNested defs body args with
          | some value =>
            s!"theorem sequence{n} : ({name} {String.intercalate " " (args.map toString)}) = {value} := rfl"
              :: emitFamilyLines defs (n + 1) rest
          | none =>
            s!"theorem sequence{n} : (voidSign : Sign Int) = (voidSign : Sign Int) := rfl"
              :: emitFamilyLines defs (n + 1) rest
        | none =>
          s!"-- warning: undefined name, absence\ntheorem sequence{n} : (voidSign : Sign Int) = (voidSign : Sign Int) := rfl"
            :: emitFamilyLines defs (n + 1) rest
      | none =>
        match parseLinePointFree toks with
        | some (Line.defn name body) =>
          s!"def {name} : {typeOfBody body} := {emitCall [] body}"
            :: emitFamilyLines defs n rest
        | some (Line.bare expr) =>
          s!"theorem sequence{n} : {emitPlain expr} = {emitPlain expr} := rfl"
            :: emitFamilyLines defs (n + 1) rest
        | none =>
          s!"axiom unread{n}_open : Sign Int"
            :: emitFamilyLines defs (n + 1) rest

/-- The range-family file path. -/
def transpileFileFamily (text : String) : String :=
  let rawLines := splitLines text
  let defs := rawLines.filterMap (fun raw =>
    match parseSubBody (tokenize 1000 raw.toList) with
    | some entry => some entry
    | none =>
    match parseLinePointFree (tokenize 1000 raw.toList) with
    | some (Line.defn name body) => some (name, body)
    | _ => none)
  "import Lambek\nopen Lambek\nnamespace Signet\n"
    ++ String.intercalate "\n" (emitFamilyLines defs 0 rawLines)
    ++ "\nend Signet\n"

/-- Indentation included, range-family reader. -/
def transpileFileIndentedFamily (text : String) : String :=
  transpileFileFamily
    (String.intercalate "\n"
      ((groupIndented (splitLines text)).flatMap joinGroupChecked))









/-- Arithmetic range gathers to the end mouth. -/
theorem range_family_arith_reads :
    transpileFileFamily "[1 ~+ 2 ~ 7]\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\ntheorem sequence0 : (rangeFamilyVals \"~+\" 1 2 7) = [1, 3, 5, 7] := rfl\nend Signet\n"
    := by native_decide

/-- Geometric range gathers to the end mouth. -/
theorem range_family_geom_reads :
    transpileFileFamily "[1 ~* 2 ~ 9]\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\ntheorem sequence0 : (rangeFamilyVals \"~*\" 1 2 9) = [1, 2, 4, 8] := rfl\nend Signet\n"
    := by native_decide

end Lambek
