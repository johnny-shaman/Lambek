import Lambek.HundredEleventhSlice

-- Lambek, hundred-twelfth slice (2026-12-21)
-- Subtraction reads: `m : x ? x - 1`, two seats
-- `x - y`, and the bare line `5 - 2`. The tree has
-- no subtraction form yet, so the body is carried
-- as addition of the negated operand for evaluation
-- and emitted as subtraction. A void operand is not
-- in these forms; survival for `-` waits for the
-- tree form.
namespace Lambek

/-- Subtraction body as an evaluable tree. -/
def parseSubBody : List Tok → Option (String × SExpr)
  | [Tok.name name, Tok.colon, Tok.name p, Tok.question,
     Tok.name a, Tok.minus, Tok.num k] =>
      if a = p then
        some (name, SExpr.mouth p
          (SExpr.add (SExpr.var 0) (SExpr.lit (-k))))
      else none
  | [Tok.name name, Tok.colon, Tok.name p, Tok.name q,
     Tok.question, Tok.name a, Tok.minus, Tok.name b] =>
      if a = p ∧ b = q then
        some (name, SExpr.mouth p
          (SExpr.mouth q
            (SExpr.add (SExpr.var 1)
              (SExpr.mul (SExpr.lit (-1)) (SExpr.var 0)))))
      else none
  | _ => none

/-- Subtraction definition, emitted as subtraction. -/
def parseSubDef : List Tok → Option (String × String)
  | [Tok.name name, Tok.colon, Tok.name p, Tok.question,
     Tok.name a, Tok.minus, Tok.num k] =>
      if a = p then
        some (name,
          s!"def {name} : Int → Int := (fun {p} => ({p} - {k}))")
      else none
  | [Tok.name name, Tok.colon, Tok.name p, Tok.name q,
     Tok.question, Tok.name a, Tok.minus, Tok.name b] =>
      if a = p ∧ b = q then
        some (name,
          s!"def {name} : Int → Int → Int := (fun {p} => (fun {q} => ({p} - {q})))")
      else none
  | _ => none

/-- `a - b` as a bare line. -/
def parseBareSub : List Tok → Option (Int × Int)
  | [Tok.num a, Tok.minus, Tok.num b] => some (a, b)
  | _ => none

/-- Emit lines through the subtraction reader. -/
def emitSubLines (defs : List (String × SExpr)) :
    Nat → List String → List String
  | _, [] => []
  | n, raw :: rest =>
    if isBlankLine raw then
      emitSubLines defs n rest
    else
      let toks := tokenize 1000 raw.toList
      match parseSubDef toks with
      | some (name, emitStr) =>
        emitStr :: emitSubLines defs n rest
      | none =>
      match parseBareSub toks with
      | some (a, b) =>
        s!"theorem sequence{n} : ({a} - {b}) = {a - b} := rfl"
          :: emitSubLines defs (n + 1) rest
      | none =>
      match parseBareGather toks with
      | some (op, args) =>
        let argList := String.intercalate ", " (args.map toString)
        let fnStr := if op = "+" then "(fun a x => a + x)" else "(fun a x => a * x)"
        let init := if op = "+" then 0 else 1
        let value := args.foldl (fun a x => if op = "+" then a + x else a * x) init
        s!"theorem sequence{n} : (List.foldl {fnStr} {init} [{argList}]) = {value} := rfl"
          :: emitSubLines defs (n + 1) rest
      | none =>
      match parseBareMark toks with
      | some (op, k, args) =>
        let argList := String.intercalate ", " (args.map toString)
        let valList := String.intercalate ", "
          ((args.map (fun a => if op = "+" then a + k else a * k)).map toString)
        let fnStr := if op = "+" then s!"(fun x => x + {k})" else s!"(fun x => x * {k})"
        s!"theorem sequence{n} : (List.map {fnStr} [{argList}]) = [{valList}] := rfl"
          :: emitSubLines defs (n + 1) rest
      | none =>
      match parseFoldDef toks with
      | some name =>
        s!"def {name} : (Int → Int → Int) → Int → List Int → Int\n  | _, a, [] => a\n  | f, a, x :: xs => {name} f (f a x) xs"
          :: emitSubLines defs n rest
      | none =>
      match parseBareFold toks with
      | some (name, op, init, args) =>
        let argList := String.intercalate ", " (args.map toString)
        let opStr := if op = "+" then "(fun a x => a + x)" else "(fun a x => a * x)"
        let value := args.foldl (fun a x => if op = "+" then a + x else a * x) init
        s!"theorem sequence{n} : ({name} {opStr} {init} [{argList}]) = {value} := rfl"
          :: emitSubLines defs (n + 1) rest
      | none =>
      match parseMapDef toks with
      | some name =>
        s!"def {name} : (Int → Int) → List Int → List Int\n  | _, [] => []\n  | f, x :: xs => f x :: {name} f xs"
          :: emitSubLines defs n rest
      | none =>
      match parseBareMap toks with
      | some (name, inc, args) =>
        let argList := String.intercalate ", " (args.map toString)
        let valList := String.intercalate ", "
          ((args.map (fun a => a + inc)).map toString)
        s!"theorem sequence{n} : ({name} (fun x => x + {inc}) [{argList}]) = [{valList}] := rfl"
          :: emitSubLines defs (n + 1) rest
      | none =>
      match parseBareCompose toks with
      | some (f, g, arg) =>
        match evalWithDefs defs 100 []
            (SExpr.call g (SExpr.call f (SExpr.lit arg))) with
        | some value =>
          s!"theorem sequence{n} : ({g} ({f} {arg})) = {value} := rfl"
            :: emitSubLines defs (n + 1) rest
        | none =>
          s!"axiom unread{n}_open : Sign Int"
            :: emitSubLines defs (n + 1) rest
      | none =>
      match parseBareNested toks with
      | some (f, g, arg) =>
        match evalWithDefs defs 100 []
            (SExpr.call f (SExpr.call g (SExpr.lit arg))) with
        | some value =>
          s!"theorem sequence{n} : ({f} ({g} {arg})) = {value} := rfl"
            :: emitSubLines defs (n + 1) rest
        | none =>
          s!"axiom unread{n}_open : Sign Int"
            :: emitSubLines defs (n + 1) rest
      | none =>
      match parseBareCall toks with
      | some (name, args) =>
        match lookupBody defs name with
        | some body =>
          match evalBodyNested defs body args with
          | some value =>
            s!"theorem sequence{n} : ({name} {String.intercalate " " (args.map toString)}) = {value} := rfl"
              :: emitSubLines defs (n + 1) rest
          | none =>
            s!"theorem sequence{n} : (voidSign : Sign Int) = (voidSign : Sign Int) := rfl"
              :: emitSubLines defs (n + 1) rest
        | none =>
          s!"-- warning: undefined name, absence\ntheorem sequence{n} : (voidSign : Sign Int) = (voidSign : Sign Int) := rfl"
            :: emitSubLines defs (n + 1) rest
      | none =>
        match parseLinePointFree toks with
        | some (Line.defn name body) =>
          s!"def {name} : {typeOfBody body} := {emitCall [] body}"
            :: emitSubLines defs n rest
        | some (Line.bare expr) =>
          s!"theorem sequence{n} : {emitPlain expr} = {emitPlain expr} := rfl"
            :: emitSubLines defs (n + 1) rest
        | none =>
          s!"axiom unread{n}_open : Sign Int"
            :: emitSubLines defs (n + 1) rest

/-- The subtraction file path. -/
def transpileFileSub (text : String) : String :=
  let rawLines := splitLines text
  let defs := rawLines.filterMap (fun raw =>
    match parseSubBody (tokenize 1000 raw.toList) with
    | some entry => some entry
    | none =>
    match parseLinePointFree (tokenize 1000 raw.toList) with
    | some (Line.defn name body) => some (name, body)
    | _ => none)
  "import Lambek\nopen Lambek\nnamespace Signet\n"
    ++ String.intercalate "\n" (emitSubLines defs 0 rawLines)
    ++ "\nend Signet\n"

/-- Indentation included, subtraction reader. -/
def transpileFileIndentedSub (text : String) : String :=
  transpileFileSub
    (String.intercalate "\n"
      ((groupIndented (splitLines text)).flatMap joinGroupChecked))





/-- Subtraction body reads and carries its value. -/
theorem sub_reads :
    transpileFileSub "m : x ? x - 1\nm 5\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\ndef m : Int → Int := (fun x => (x - 1))\ntheorem sequence0 : (m 5) = 4 := rfl\nend Signet\n"
    := by native_decide

/-- Two-seat subtraction and the bare line. -/
theorem sub_two_seat_and_bare :
    transpileFileSub "d : x y ? x - y\nd 7 2\n5 - 2\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\ndef d : Int → Int → Int := (fun x => (fun y => (x - y)))\ntheorem sequence0 : (d 7 2) = 5 := rfl\ntheorem sequence1 : (5 - 2) = 3 := rfl\nend Signet\n"
    := by native_decide

end Lambek
