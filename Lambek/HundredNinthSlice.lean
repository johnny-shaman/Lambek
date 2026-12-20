import Lambek.HundredEighthSlice

-- Lambek, hundred-ninth slice (2026-12-21)
-- Fold written out by hand, beside map:
--   G : f a [x ~xs] ? G f (@f a x) xs
--   G $[+] 0 1 2 3 4 5
-- The accumulator seat carries the fold so far; the
-- delayed arrow is forced on accumulator and head;
-- empty tail leaves the accumulator as the answer.
-- It emits as structural recursion, and the bare
-- line carries 15.
namespace Lambek

/-- The fold definition shape, names as written. -/
def parseFoldDef : List Tok → Option String
  | [Tok.name name, Tok.colon, Tok.name f, Tok.name a, Tok.lbrack,
     Tok.name x, Tok.tilde, Tok.name xs, Tok.rbrack,
     Tok.question, Tok.name name', Tok.name f', Tok.lparen,
     Tok.at, Tok.name f'', Tok.name a', Tok.name x', Tok.rparen,
     Tok.name xs'] =>
      if f = f' ∧ f = f'' ∧ a = a' ∧ x = x' ∧ xs = xs' ∧ name = name'
      then some name else none
  | _ => none

/-- `G $[+] init a b c ...` and `G $[*] ...` bare. -/
def parseBareFold (toks : List Tok) :
    Option (String × String × Int × List Int) :=
  match toks with
  | Tok.name name :: Tok.dollar :: Tok.lbrack :: Tok.plus ::
      Tok.rbrack :: Tok.num init :: rest =>
      let args := rest.filterMap (fun t =>
        match t with
        | Tok.num a => some a
        | _ => none)
      if args.length = rest.length then some (name, "+", init, args)
      else none
  | Tok.name name :: Tok.dollar :: Tok.lbrack :: Tok.star ::
      Tok.rbrack :: Tok.num init :: rest =>
      let args := rest.filterMap (fun t =>
        match t with
        | Tok.num a => some a
        | _ => none)
      if args.length = rest.length then some (name, "*", init, args)
      else none
  | _ => none

/-- Emit lines through the fold reader. -/
def emitFoldLines (defs : List (String × SExpr)) :
    Nat → List String → List String
  | _, [] => []
  | n, raw :: rest =>
    if isBlankLine raw then
      emitFoldLines defs n rest
    else
      let toks := tokenize 1000 raw.toList
      match parseFoldDef toks with
      | some name =>
        s!"def {name} : (Int → Int → Int) → Int → List Int → Int\n  | _, a, [] => a\n  | f, a, x :: xs => {name} f (f a x) xs"
          :: emitFoldLines defs n rest
      | none =>
      match parseBareFold toks with
      | some (name, op, init, args) =>
        let argList := String.intercalate ", " (args.map toString)
        let opStr := if op = "+" then "(fun a x => a + x)" else "(fun a x => a * x)"
        let value := args.foldl (fun a x => if op = "+" then a + x else a * x) init
        s!"theorem sequence{n} : ({name} {opStr} {init} [{argList}]) = {value} := rfl"
          :: emitFoldLines defs (n + 1) rest
      | none =>
      match parseMapDef toks with
      | some name =>
        s!"def {name} : (Int → Int) → List Int → List Int\n  | _, [] => []\n  | f, x :: xs => f x :: {name} f xs"
          :: emitFoldLines defs n rest
      | none =>
      match parseBareMap toks with
      | some (name, inc, args) =>
        let argList := String.intercalate ", " (args.map toString)
        let valList := String.intercalate ", "
          ((args.map (fun a => a + inc)).map toString)
        s!"theorem sequence{n} : ({name} (fun x => x + {inc}) [{argList}]) = [{valList}] := rfl"
          :: emitFoldLines defs (n + 1) rest
      | none =>
      match parseBareCompose toks with
      | some (f, g, arg) =>
        match evalWithDefs defs 100 []
            (SExpr.call g (SExpr.call f (SExpr.lit arg))) with
        | some value =>
          s!"theorem sequence{n} : ({g} ({f} {arg})) = {value} := rfl"
            :: emitFoldLines defs (n + 1) rest
        | none =>
          s!"axiom unread{n}_open : Sign Int"
            :: emitFoldLines defs (n + 1) rest
      | none =>
      match parseBareNested toks with
      | some (f, g, arg) =>
        match evalWithDefs defs 100 []
            (SExpr.call f (SExpr.call g (SExpr.lit arg))) with
        | some value =>
          s!"theorem sequence{n} : ({f} ({g} {arg})) = {value} := rfl"
            :: emitFoldLines defs (n + 1) rest
        | none =>
          s!"axiom unread{n}_open : Sign Int"
            :: emitFoldLines defs (n + 1) rest
      | none =>
      match parseBareCall toks with
      | some (name, args) =>
        match lookupBody defs name with
        | some body =>
          match evalBodyNested defs body args with
          | some value =>
            s!"theorem sequence{n} : ({name} {String.intercalate " " (args.map toString)}) = {value} := rfl"
              :: emitFoldLines defs (n + 1) rest
          | none =>
            s!"theorem sequence{n} : (voidSign : Sign Int) = (voidSign : Sign Int) := rfl"
              :: emitFoldLines defs (n + 1) rest
        | none =>
          s!"-- warning: undefined name, absence\ntheorem sequence{n} : (voidSign : Sign Int) = (voidSign : Sign Int) := rfl"
            :: emitFoldLines defs (n + 1) rest
      | none =>
        match parseLinePointFree toks with
        | some (Line.defn name body) =>
          s!"def {name} : {typeOfBody body} := {emitCall [] body}"
            :: emitFoldLines defs n rest
        | some (Line.bare expr) =>
          s!"theorem sequence{n} : {emitPlain expr} = {emitPlain expr} := rfl"
            :: emitFoldLines defs (n + 1) rest
        | none =>
          s!"axiom unread{n}_open : Sign Int"
            :: emitFoldLines defs (n + 1) rest

/-- The fold file path. -/
def transpileFileFold (text : String) : String :=
  let rawLines := splitLines text
  let defs := rawLines.filterMap (fun raw =>
    match parseLinePointFree (tokenize 1000 raw.toList) with
    | some (Line.defn name body) => some (name, body)
    | _ => none)
  "import Lambek\nopen Lambek\nnamespace Signet\n"
    ++ String.intercalate "\n" (emitFoldLines defs 0 rawLines)
    ++ "\nend Signet\n"

/-- Indentation included, fold reader. -/
def transpileFileIndentedFold (text : String) : String :=
  transpileFileFold
    (String.intercalate "\n"
      ((groupIndented (splitLines text)).flatMap joinGroupChecked))


/-- Hand-written fold reads and carries its value. -/
theorem fold_reads :
    transpileFileFold
        "G : f a [x ~xs] ? G f (@f a x) xs\nG $[+] 0 1 2 3 4 5\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\ndef G : (Int → Int → Int) → Int → List Int → Int\n  | _, a, [] => a\n  | f, a, x :: xs => G f (f a x) xs\ntheorem sequence0 : (G (fun a x => a + x) 0 [1, 2, 3, 4, 5]) = 15 := rfl\nend Signet\n"
    := by native_decide

/-- Map still reads through the fold path. -/
theorem fold_path_map_still_reads :
    transpileFileFold
        "F : f [x ~xs] ? @f x F f xs\nF $[+ 1] 1 2 3 4 5\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\ndef F : (Int → Int) → List Int → List Int\n  | _, [] => []\n  | f, x :: xs => f x :: F f xs\ntheorem sequence0 : (F (fun x => x + 1) [1, 2, 3, 4, 5]) = [2, 3, 4, 5, 6] := rfl\nend Signet\n"
    := by native_decide

end Lambek
