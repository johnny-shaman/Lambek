import Lambek.HundredSixteenthSlice

-- Lambek, hundred-seventeenth slice (2026-12-21)
-- Comparison chains as bare lines: `1 < 2 < 3`
-- answers the middle, 2, when the chain holds;
-- a broken chain is absence. Order comparison is
-- the left-folding domain of slice 17; the oriented
-- three-term chain takes the middle.
namespace Lambek

/-- `a < b < c` as a bare line. -/
def parseBareChain : List Tok → Option (Int × Int × Int)
  | [Tok.num a, Tok.lt, Tok.num b, Tok.lt, Tok.num c] =>
      some (a, b, c)
  | _ => none

/-- The middle of a holding chain, absence otherwise. -/
def chainMid (a b c : Int) : Option Int :=
  if a < b ∧ b < c then some b else none

/-- Emit lines through the comparison-chain reader. -/
def emitChainLines (defs : List (String × SExpr)) :
    Nat → List String → List String
  | _, [] => []
  | n, raw :: rest =>
    if isBlankLine raw then
      emitChainLines defs n rest
    else
      let toks := tokenize 1000 raw.toList
      match parseBareChain toks with
      | some (a, b, c) =>
        if a < b ∧ b < c then
          s!"theorem sequence{n} : (chainMid {a} {b} {c}) = some {b} := rfl"
            :: emitChainLines defs (n + 1) rest
        else
          s!"theorem sequence{n} : (chainMid {a} {b} {c}) = none := rfl"
            :: emitChainLines defs (n + 1) rest
      | none =>
      match parseBareRangeFamily toks with
      | some (form, a, d, end_) =>
        let vals := rangeFamilyVals form a d end_
        let valList := String.intercalate ", " (vals.map toString)
        s!"theorem sequence{n} : (rangeFamilyVals \"{form}\" {a} {d} {end_}) = [{valList}] := rfl"
          :: emitChainLines defs (n + 1) rest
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
                :: emitChainLines defs (n + 1) rest
            | none =>
              s!"theorem sequence{n} : (voidSign : Sign Int) = (voidSign : Sign Int) := rfl"
                :: emitChainLines defs (n + 1) rest
          | none =>
            s!"axiom unread{n}_open : Sign Int"
              :: emitChainLines defs (n + 1) rest
        | none =>
          s!"-- warning: undefined name, absence\ntheorem sequence{n} : (voidSign : Sign Int) = (voidSign : Sign Int) := rfl"
            :: emitChainLines defs (n + 1) rest
      | none =>
      match parseBareRange toks with
      | some (lo, hi) =>
        let vals := (List.range (hi - lo + 1).toNat).map
          (fun i => lo + Int.ofNat i)
        let valList := String.intercalate ", " (vals.map toString)
        s!"theorem sequence{n} : (List.range' {lo} {(hi - lo + 1).toNat}) = [{valList}] := rfl"
          :: emitChainLines defs (n + 1) rest
      | none =>
      match parseStructDef toks with
      | some emitStr =>
        emitStr :: emitChainLines defs n rest
      | none =>
      match parseSubDef toks with
      | some (name, emitStr) =>
        emitStr :: emitChainLines defs n rest
      | none =>
      match parseBareSub toks with
      | some (a, b) =>
        s!"theorem sequence{n} : ({a} - {b}) = {a - b} := rfl"
          :: emitChainLines defs (n + 1) rest
      | none =>
      match parseBareGather toks with
      | some (op, args) =>
        let argList := String.intercalate ", " (args.map toString)
        let fnStr := if op = "+" then "(fun a x => a + x)" else "(fun a x => a * x)"
        let init := if op = "+" then 0 else 1
        let value := args.foldl (fun a x => if op = "+" then a + x else a * x) init
        s!"theorem sequence{n} : (List.foldl {fnStr} {init} [{argList}]) = {value} := rfl"
          :: emitChainLines defs (n + 1) rest
      | none =>
      match parseBareMark toks with
      | some (op, k, args) =>
        let argList := String.intercalate ", " (args.map toString)
        let valList := String.intercalate ", "
          ((args.map (fun a => if op = "+" then a + k else a * k)).map toString)
        let fnStr := if op = "+" then s!"(fun x => x + {k})" else s!"(fun x => x * {k})"
        s!"theorem sequence{n} : (List.map {fnStr} [{argList}]) = [{valList}] := rfl"
          :: emitChainLines defs (n + 1) rest
      | none =>
      match parseFoldDef toks with
      | some name =>
        s!"def {name} : (Int → Int → Int) → Int → List Int → Int\n  | _, a, [] => a\n  | f, a, x :: xs => {name} f (f a x) xs"
          :: emitChainLines defs n rest
      | none =>
      match parseBareFold toks with
      | some (name, op, init, args) =>
        let argList := String.intercalate ", " (args.map toString)
        let opStr := if op = "+" then "(fun a x => a + x)" else "(fun a x => a * x)"
        let value := args.foldl (fun a x => if op = "+" then a + x else a * x) init
        s!"theorem sequence{n} : ({name} {opStr} {init} [{argList}]) = {value} := rfl"
          :: emitChainLines defs (n + 1) rest
      | none =>
      match parseMapDef toks with
      | some name =>
        s!"def {name} : (Int → Int) → List Int → List Int\n  | _, [] => []\n  | f, x :: xs => f x :: {name} f xs"
          :: emitChainLines defs n rest
      | none =>
      match parseBareMap toks with
      | some (name, inc, args) =>
        let argList := String.intercalate ", " (args.map toString)
        let valList := String.intercalate ", "
          ((args.map (fun a => a + inc)).map toString)
        s!"theorem sequence{n} : ({name} (fun x => x + {inc}) [{argList}]) = [{valList}] := rfl"
          :: emitChainLines defs (n + 1) rest
      | none =>
      match parseBareCompose toks with
      | some (f, g, arg) =>
        match evalWithDefs defs 100 []
            (SExpr.call g (SExpr.call f (SExpr.lit arg))) with
        | some value =>
          s!"theorem sequence{n} : ({g} ({f} {arg})) = {value} := rfl"
            :: emitChainLines defs (n + 1) rest
        | none =>
          s!"axiom unread{n}_open : Sign Int"
            :: emitChainLines defs (n + 1) rest
      | none =>
      match parseBareNested toks with
      | some (f, g, arg) =>
        match evalWithDefs defs 100 []
            (SExpr.call f (SExpr.call g (SExpr.lit arg))) with
        | some value =>
          s!"theorem sequence{n} : ({f} ({g} {arg})) = {value} := rfl"
            :: emitChainLines defs (n + 1) rest
        | none =>
          s!"axiom unread{n}_open : Sign Int"
            :: emitChainLines defs (n + 1) rest
      | none =>
      match parseBareCall toks with
      | some (name, args) =>
        match lookupBody defs name with
        | some body =>
          match evalBodyNested defs body args with
          | some value =>
            s!"theorem sequence{n} : ({name} {String.intercalate " " (args.map toString)}) = {value} := rfl"
              :: emitChainLines defs (n + 1) rest
          | none =>
            s!"theorem sequence{n} : (voidSign : Sign Int) = (voidSign : Sign Int) := rfl"
              :: emitChainLines defs (n + 1) rest
        | none =>
          s!"-- warning: undefined name, absence\ntheorem sequence{n} : (voidSign : Sign Int) = (voidSign : Sign Int) := rfl"
            :: emitChainLines defs (n + 1) rest
      | none =>
        match parseLinePointFree toks with
        | some (Line.defn name body) =>
          s!"def {name} : {typeOfBody body} := {emitCall [] body}"
            :: emitChainLines defs n rest
        | some (Line.bare expr) =>
          s!"theorem sequence{n} : {emitPlain expr} = {emitPlain expr} := rfl"
            :: emitChainLines defs (n + 1) rest
        | none =>
          s!"axiom unread{n}_open : Sign Int"
            :: emitChainLines defs (n + 1) rest

/-- The comparison-chain file path. -/
def transpileFileChain (text : String) : String :=
  let rawLines := splitLines text
  let defs := rawLines.filterMap (fun raw =>
    match parseSubBody (tokenize 1000 raw.toList) with
    | some entry => some entry
    | none =>
    match parseLinePointFree (tokenize 1000 raw.toList) with
    | some (Line.defn name body) => some (name, body)
    | _ => none)
  "import Lambek\nopen Lambek\nnamespace Signet\n"
    ++ String.intercalate "\n" (emitChainLines defs 0 rawLines)
    ++ "\nend Signet\n"

/-- Indentation included, comparison-chain reader. -/
def transpileFileIndentedChain (text : String) : String :=
  transpileFileChain
    (String.intercalate "\n"
      ((groupIndented (splitLines text)).flatMap joinGroupChecked))










/-- The chain answers its middle. -/
theorem chain_reads :
    transpileFileChain "1 < 2 < 3\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\ntheorem sequence0 : (chainMid 1 2 3) = some 2 := rfl\nend Signet\n"
    := by native_decide

/-- A broken chain is absence. -/
theorem chain_broken_absent :
    transpileFileChain "3 < 2 < 1\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\ntheorem sequence0 : (chainMid 3 2 1) = none := rfl\nend Signet\n"
    := by native_decide

end Lambek
