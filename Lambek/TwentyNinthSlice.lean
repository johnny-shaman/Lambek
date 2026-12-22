import Lambek.TwentyEighthSlice

-- Lambek, twenty-ninth slice (2026-12-18)
-- Reading actual Sign text. A small reader for the fragment:
-- numbers, `!_`, names, `[+ n]` point-free arrows, application by
-- adjacency (weakest, inside the coproduct), and definitions
-- `name : body`. The spec reading is normative: application binds
-- weakest, so `f 3 + 1` reads as `f (3 + 1)`.
namespace Lambek

/-- Tokens of the fragment. -/
inductive Tok where
  | num : Int → Tok
  | name : String → Tok
  | void : Tok
  | plus : Tok
  | colon : Tok
  | lbrack : Tok
  | rbrack : Tok
  | comma : Tok
  | question : Tok
  | tilde : Tok
  | lt : Tok
  | apos : Tok
  | hash : Tok
  | at : Tok
  | minus : Tok
  | star : Tok
  | slash : Tok
  | caret : Tok
  | dollar : Tok
  | lparen : Tok
  | rparen : Tok
  | charLit : Nat → Tok
  | addrLit : Nat → Tok
  | wordLit : Nat → Tok
  | stringLit : String → Tok
  | eq : Tok
  | amp : Tok
  | gt : Tok
  | bar : Tok
  | percent : Tok
  | fracLit : Int → Int → Tok
deriving DecidableEq, Repr

/-- Is this character part of a name? -/
def isNameChar (c : Char) : Bool :=
  c.isAlpha || c == '_'

/-- Tokenize, fuel-bounded. Whitespace is adjacency, not a token:
    the coproduct gathers by position, not by a symbol. -/
def tokenize : Nat → List Char → List Tok
  | 0, _ => []
  | _ + 1, [] => []
  | fuel + 1, c :: rest =>
      if c.isWhitespace then tokenize fuel rest
      else if c == '0' then
        match rest with
        | 'u' :: rest' =>
            let (ds, rest'') := rest'.span (fun ch => ch.isDigit || ('a' <= ch && ch <= 'f') || ('A' <= ch && ch <= 'F'))
            Tok.charLit (ds.foldl (fun acc ch => acc * 16 + (if ch.isDigit then ch.toNat - 48 else if 'a' <= ch then ch.toNat - 87 else ch.toNat - 55)) 0) :: tokenize fuel rest''
        | 'x' :: rest' =>
            let (ds, rest'') := rest'.span (fun ch => ch.isDigit || ('a' <= ch && ch <= 'f') || ('A' <= ch && ch <= 'F'))
            Tok.addrLit (ds.foldl (fun acc ch => acc * 16 + (if ch.isDigit then ch.toNat - 48 else if 'a' <= ch then ch.toNat - 87 else ch.toNat - 55)) 0) :: tokenize fuel rest''
        | 'r' :: rest' =>
            let (ds, rest'') := rest'.span (fun ch => ch.isDigit || ('a' <= ch && ch <= 'f') || ('A' <= ch && ch <= 'F'))
            Tok.wordLit (ds.foldl (fun acc ch => acc * 16 + (if ch.isDigit then ch.toNat - 48 else if 'a' <= ch then ch.toNat - 87 else ch.toNat - 55)) 0) :: tokenize fuel rest''
        | 'b' :: rest' =>
            let (ds, rest'') := rest'.span (fun ch => ch == '0' || ch == '1')
            Tok.wordLit (ds.foldl (fun acc ch => acc * 2 + (ch.toNat - 48)) 0) :: tokenize fuel rest''
        | _ =>
            let (ds, rest') := rest.span Char.isDigit
            let n := (c :: ds).foldl (fun acc ch => acc * 10 + (ch.toNat - 48)) 0
            match rest' with
            | '/' :: d :: rest2 =>
                if d.isDigit then
                  let (es, rest3) := rest2.span Char.isDigit
                  let m := (d :: es).foldl (fun acc ch => acc * 10 + (ch.toNat - 48)) 0
                  Tok.fracLit (Int.ofNat n) (Int.ofNat m) :: tokenize fuel rest3
                else Tok.num (Int.ofNat n) :: tokenize fuel rest'
            | _ => Tok.num (Int.ofNat n) :: tokenize fuel rest'
      else if c.isDigit then
        let (ds, rest') := rest.span Char.isDigit
        let n := (c :: ds).foldl (fun acc ch => acc * 10 + (ch.toNat - 48)) 0
        match rest' with
        | '/' :: d :: rest2 =>
            if d.isDigit then
              let (es, rest3) := rest2.span Char.isDigit
              let m := (d :: es).foldl (fun acc ch => acc * 10 + (ch.toNat - 48)) 0
              Tok.fracLit (Int.ofNat n) (Int.ofNat m) :: tokenize fuel rest3
            else Tok.num (Int.ofNat n) :: tokenize fuel rest'
        | _ => Tok.num (Int.ofNat n) :: tokenize fuel rest'
      else if isNameChar c then
        let (ns, rest') := rest.span isNameChar
        Tok.name (String.ofList (c :: ns)) :: tokenize fuel rest'
      else if c == '!' then
        match rest with
        | '_' :: rest' => Tok.void :: tokenize fuel rest'
        | _ => tokenize fuel rest
      else if c == '+' then Tok.plus :: tokenize fuel rest
      else if c == ':' then Tok.colon :: tokenize fuel rest
      else if c == '[' then Tok.lbrack :: tokenize fuel rest
      else if c == ']' then Tok.rbrack :: tokenize fuel rest
      else if c == ',' then Tok.comma :: tokenize fuel rest
      else if c == '?' then Tok.question :: tokenize fuel rest
      else if c == '~' then Tok.tilde :: tokenize fuel rest
      else if c == '<' then Tok.lt :: tokenize fuel rest
      else if c == '>' then Tok.gt :: tokenize fuel rest
      else if c == '&' then Tok.amp :: tokenize fuel rest
      else if c == '|' then Tok.bar :: tokenize fuel rest
      else if c == '%' then Tok.percent :: tokenize fuel rest
      else if c == '=' then Tok.eq :: tokenize fuel rest
      else if c == '\'' then Tok.apos :: tokenize fuel rest
      else if c == '#' then Tok.hash :: tokenize fuel rest
      else if c == '@' then Tok.at :: tokenize fuel rest
      else if c == '-' then
        match rest with
        | d :: rest' =>
            if d.isDigit then
              let (ds, rest'') := rest'.span Char.isDigit
              let n := (d :: ds).foldl (fun acc ch => acc * 10 + (ch.toNat - 48)) 0
              Tok.num (-(Int.ofNat n)) :: tokenize fuel rest''
            else Tok.minus :: tokenize fuel rest
        | [] => [Tok.minus]
      else if c == '*' then Tok.star :: tokenize fuel rest
      else if c == '/' then Tok.slash :: tokenize fuel rest
      else if c == '^' then Tok.caret :: tokenize fuel rest
      else if c == '$' then Tok.dollar :: tokenize fuel rest
      else if c == '"' then
        let (ds, rest') := rest.span (fun ch => ch != '"')
        Tok.stringLit (String.ofList ds) :: tokenize fuel (rest'.drop 1)
      else if c == '(' then Tok.lparen :: tokenize fuel rest
      else if c == ')' then Tok.rparen :: tokenize fuel rest
      else tokenize fuel rest

theorem tokenize_succ :
    tokenize 100 "succ : [+ 1]".toList
      = [Tok.name "succ", Tok.colon, Tok.lbrack, Tok.plus,
         Tok.num 1, Tok.rbrack] := rfl

theorem tokenize_call :
    tokenize 100 "succ 0".toList = [Tok.name "succ", Tok.num 0] := rfl

theorem tokenize_void :
    tokenize 100 "[+ 2,] !_ 7".toList
      = [Tok.lbrack, Tok.plus, Tok.num 2, Tok.comma, Tok.rbrack,
         Tok.void, Tok.num 7] := rfl

#print axioms tokenize_succ
#print axioms tokenize_call

end Lambek
