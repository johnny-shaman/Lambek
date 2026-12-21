import Lambek.HundredEighteenthSlice

-- Lambek, hundred-nineteenth slice (2026-12-21)
-- Fraction definitions read: attached `q : 3/4` is born
-- as a fraction, emitted as a Fraction value, not as
-- division. Spaced `3 / 4` stays division and does not
-- take this path.
namespace Lambek

/-- `name : num/den` with the fraction attached. -/
def parseFracDef : List Tok → Option (String × Int × Int)
  | [Tok.name name, Tok.colon, Tok.fracLit num den] =>
      some (name, num, den)
  | _ => none

/-- Emit lines through the fraction reader. -/
def emitFracLines (defs : List (String × SExpr)) :
    Nat → List String → List String
  | _, [] => []
  | n, raw :: rest =>
    if isBlankLine raw then
      emitFracLines defs n rest
    else
      let toks := tokenize 1000 raw.toList
      match parseFracDef toks with
      | some (name, num, den) =>
        s!"def {name} : Fraction := ⟨{num}, {den}⟩"
          :: emitFracLines defs n rest
      | none =>
      match parseStringDef toks with
      | some (name, str) =>
        s!"def {name} : String := \"{str}\""
          :: emitFracLines defs n rest
      | none =>
      match parseBareChain toks with
      | some (a, b, c) =>
        if a < b ∧ b < c then
          s!"theorem sequence{n} : (chainMid {a} {b} {c}) = some {b} := rfl"
            :: emitFracLines defs (n + 1) rest
        else
          s!"theorem sequence{n} : (chainMid {a} {b} {c}) = none := rfl"
            :: emitFracLines defs (n + 1) rest
      | none =>
      match parseBareRangeFamily toks with
      | some (form, a, d, end_) =>
        let vals := rangeFamilyVals form a d end_
        let valList := String.intercalate ", " (vals.map toString)
        s!"theorem sequence{n} : (rangeFamilyVals \"{form}\" {a} {d} {end_}) = [{valList}] := rfl"
          :: emitFracLines defs (n + 1) rest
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
                :: emitFracLines defs (n + 1) rest
            | none =>
              s!"theorem sequence{n} : (voidSign : Sign Int) = (voidSign : Sign Int) := rfl"
                :: emitFracLines defs (n + 1) rest
          | none =>
            s!"axiom unread{n}_open : Sign Int"
              :: emitFracLines defs (n + 1) rest
        | none =>
          s!"-- warning: undefined name, absence\ntheorem sequence{n} : (voidSign : Sign Int) = (voidSign : Sign Int) := rfl"
            :: emitFracLines defs (n + 1) rest
      | none =>
      match parseBareRange toks with
      | some (lo, hi) =>
        let vals := (List.range (hi - lo + 1).toNat).map
          (fun i => lo + Int.ofNat i)
        let valList := String.intercalate ", " (vals.map toString)
        s!"theorem sequence{n} : (List.range' {lo} {(hi - lo + 1).toNat}) = [{valList}] := rfl"
          :: emitFracLines defs (n + 1) rest
      | none =>
      match parseStructDef toks with
      | some emitStr =>
        emitStr :: emitFracLines defs n rest
      | none =>
      match parseSubDef toks with
      | some (name, emitStr) =>
        emitStr :: emitFracLines defs n rest
      | none =>
      match parseBareSub toks with
      | some (a, b) =>
        s!"theorem sequence{n} : ({a} - {b}) = {a - b} := rfl"
          :: emitFracLines defs (n + 1) rest
      | none =>
      match parseBareGather toks with
      | some (op, args) =>
        let argList := String.intercalate ", " (args.map toString)
        let fnStr := if op = "+" then "(fun a x => a + x)" else "(fun a x => a * x)"
        let init := if op = "+" then 0 else 1
        let value := args.foldl (fun a x => if op = "+" then a + x else a * x) init
        s!"theorem sequence{n} : (List.foldl {fnStr} {init} [{argList}]) = {value} := rfl"
          :: emitFracLines defs (n + 1) rest
      | none =>
      match parseBareMark toks with
      | some (op, k, args) =>
        let argList := String.intercalate ", " (args.map toString)
        let valList := String.intercalate ", "
          ((args.map (fun a => if op = "+" then a + k else a * k)).map toString)
        let fnStr := if op = "+" then s!"(fun x => x + {k})" else s!"(fun x => x * {k})"
        s!"theorem sequence{n} : (List.map {fnStr} [{argList}]) = [{valList}] := rfl"
          :: emitFracLines defs (n + 1) rest
      | none =>
      match parseFoldDef toks with
      | some name =>
        s!"def {name} : (Int → Int → Int) → Int → List Int → Int\n  | _, a, [] => a\n  | f, a, x :: xs => {name} f (f a x) xs"
          :: emitFracLines defs n rest
      | none =>
      match parseBareFold toks with
      | some (name, op, init, args) =>
        let argList := String.intercalate ", " (args.map toString)
        let opStr := if op = "+" then "(fun a x => a + x)" else "(fun a x => a * x)"
        let value := args.foldl (fun a x => if op = "+" then a + x else a * x) init
        s!"theorem sequence{n} : ({name} {opStr} {init} [{argList}]) = {value} := rfl"
          :: emitFracLines defs (n + 1) rest
      | none =>
      match parseMapDef toks with
      | some name =>
        s!"def {name} : (Int → Int) → List Int → List Int\n  | _, [] => []\n  | f, x :: xs => f x :: {name} f xs"
          :: emitFracLines defs n rest
      | none =>
      match parseBareMap toks with
      | some (name, inc, args) =>
        let argList := String.intercalate ", " (args.map toString)
        let valList := String.intercalate ", "
          ((args.map (fun a => a + inc)).map toString)
        s!"theorem sequence{n} : ({name} (fun x => x + {inc}) [{argList}]) = [{valList}] := rfl"
          :: emitFracLines defs (n + 1) rest
      | none =>
      match parseBareCompose toks with
      | some (f, g, arg) =>
        match evalWithDefs defs 100 []
            (SExpr.call g (SExpr.call f (SExpr.lit arg))) with
        | some value =>
          s!"theorem sequence{n} : ({g} ({f} {arg})) = {value} := rfl"
            :: emitFracLines defs (n + 1) rest
        | none =>
          s!"axiom unread{n}_open : Sign Int"
            :: emitFracLines defs (n + 1) rest
      | none =>
      match parseBareNested toks with
      | some (f, g, arg) =>
        match evalWithDefs defs 100 []
            (SExpr.call f (SExpr.call g (SExpr.lit arg))) with
        | some value =>
          s!"theorem sequence{n} : ({f} ({g} {arg})) = {value} := rfl"
            :: emitFracLines defs (n + 1) rest
        | none =>
          s!"axiom unread{n}_open : Sign Int"
            :: emitFracLines defs (n + 1) rest
      | none =>
      match parseBareCall toks with
      | some (name, args) =>
        match lookupBody defs name with
        | some body =>
          match evalBodyNested defs body args with
          | some value =>
            s!"theorem sequence{n} : ({name} {String.intercalate " " (args.map toString)}) = {value} := rfl"
              :: emitFracLines defs (n + 1) rest
          | none =>
            s!"theorem sequence{n} : (voidSign : Sign Int) = (voidSign : Sign Int) := rfl"
              :: emitFracLines defs (n + 1) rest
        | none =>
          s!"-- warning: undefined name, absence\ntheorem sequence{n} : (voidSign : Sign Int) = (voidSign : Sign Int) := rfl"
            :: emitFracLines defs (n + 1) rest
      | none =>
        match parseLinePointFree toks with
        | some (Line.defn name body) =>
          s!"def {name} : {typeOfBody body} := {emitCall [] body}"
            :: emitFracLines defs n rest
        | some (Line.bare expr) =>
          s!"theorem sequence{n} : {emitPlain expr} = {emitPlain expr} := rfl"
            :: emitFracLines defs (n + 1) rest
        | none =>
          s!"axiom unread{n}_open : Sign Int"
            :: emitFracLines defs (n + 1) rest


/-- The fraction file path. -/
def transpileFileFrac (text : String) : String :=
  let rawLines := splitLines text
  let defs := rawLines.filterMap (fun raw =>
    match parseSubBody (tokenize 1000 raw.toList) with
    | some entry => some entry
    | none =>
    match parseLinePointFree (tokenize 1000 raw.toList) with
    | some (Line.defn name body) => some (name, body)
    | _ => none)
  "import Lambek\nopen Lambek\nnamespace Signet\n"
    ++ String.intercalate "\n" (emitFracLines defs 0 rawLines)
    ++ "\nend Signet\n"

/-- Indentation included, fraction reader. -/
def transpileFileIndentedFrac (text : String) : String :=
  transpileFileFrac
    (String.intercalate "\n"
      ((groupIndented (splitLines text)).flatMap joinGroupChecked))

/-- An attached fraction definition reads as a fraction. -/
theorem fraction_reads :
    transpileFileFrac "q : 3/4\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\ndef q : Fraction := ⟨3, 4⟩\nend Signet\n"
    := by native_decide

/-- The trace stays: `3/0` is born as written. -/
theorem fraction_zero_den_reads :
    transpileFileFrac "q : 3/0\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\ndef q : Fraction := ⟨3, 0⟩\nend Signet\n"
    := by native_decide

end Lambek
