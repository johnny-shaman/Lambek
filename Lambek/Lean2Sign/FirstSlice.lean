import Lambek.HundredTwentyNinthSlice

-- Lean2Sign, first slice (2026-12-21)
-- The reverse direction, starting where the
-- information still is: the Lean text Lambek
-- emits. This reader is independent of the
-- emitter: it shares no tree with it, only the
-- text. It reads the emitted dialect only --
-- fully parenthesised arithmetic, `fun` seats,
-- `theorem sequenceN` bare lines -- and refuses
-- anything else by name instead of dropping it.
-- Binary and WASM come later, where what was
-- lost can be measured against this baseline.
--
-- Measured on the way in: the entrances disagree.
-- The current entrance (slice 126, transpileFileEntrance)
-- numbers sequents counting definition lines too
-- (sequence2, sequence3 below) and reads a trailing
-- newline cleanly; the older checked entrance
-- numbers bare lines only and ledgers the trailing
-- empty line as an unread axiom. The reader does
-- not care about sequent names, so it reads both,
-- but the round trip is pinned against the current
-- entrance only.
--
-- One finding already: emit is many-to-one.
-- `succ : [+ 1]` and `succ : x ? x + 1` emit the
-- same Lean, so the way back picks one canonical
-- writing (the seat form). The triangle therefore
-- closes on canonical Sign text, not on whatever
-- spelling went in. That is the "one writing for
-- one thing" principle seen from the other side.
namespace Lambek
namespace Lean2Sign

/-- A Lean expression in the emitted dialect. -/
inductive LExpr where
  | num : Int → LExpr
  | var : String → LExpr
  | bin : String → LExpr → LExpr → LExpr
  | app : LExpr → LExpr → LExpr
deriving DecidableEq, Repr

/-- Tokenise Lean text. Own tokeniser: the reader
    shares no machinery with the emitter. -/
def tokenize : Nat → List Char → List String
  | 0, _ => []
  | _ + 1, [] => []
  | fuel + 1, c :: cs =>
      if c.isWhitespace then tokenize fuel cs
      else if c.isAlpha || c == '_' then
        let (w, rest) := (c :: cs).span
          (fun d => d.isAlphanum || d == '_' || d == '\'')
        String.ofList w :: tokenize fuel rest
      else if c.isDigit then
        let (w, rest) := (c :: cs).span (fun d => d.isDigit)
        String.ofList w :: tokenize fuel rest
      else if c == ':' then
        match cs with
        | '=' :: rest => ":=" :: tokenize fuel rest
        | _ => ":" :: tokenize fuel cs
      else if c == '=' then
        match cs with
        | '>' :: rest => "=>" :: tokenize fuel rest
        | _ => "=" :: tokenize fuel cs
      else String.ofList [c] :: tokenize fuel cs

def isNumTok (t : String) : Bool :=
  !t.isEmpty && t.toList.all (fun c => c.isDigit)

def isVarTok (t : String) : Bool :=
  match t.toList with
  | c :: _ => c.isAlpha || c == '_'
  | [] => false

/-- Parse one emitted expression: a numeral, a
    name, or a parenthesised binary operation or
    application. Unparenthesised Lean is outside
    the dialect and does not read. -/
def parseExpr : Nat → List String → Option (LExpr × List String)
  | 0, _ => none
  | _ + 1, [] => none
  | fuel + 1, "(" :: rest => do
      let (e, rest₁) ← parseExpr fuel rest
      match rest₁ with
      | op :: rest₂ =>
          if op == "+" || op == "-" || op == "*" || op == "^" then do
            let (e₂, rest₃) ← parseExpr fuel rest₂
            match rest₃ with
            | ")" :: rest₄ => some (.bin op e e₂, rest₄)
            | _ => none
          else if op == ")" then some (e, rest₂)
          else parseAppArgs fuel e rest₁
      | [] => none
  | _ + 1, t :: rest =>
      if isNumTok t then some (.num t.toInt!, rest)
      else if isVarTok t then some (.var t, rest)
      else none
where
  /-- More application arguments up to `)`. -/
  parseAppArgs : Nat → LExpr → List String →
      Option (LExpr × List String)
    | 0, _, _ => none
    | _ + 1, _, [] => none
    | _fuel + 1, f, ")" :: rest => some (f, rest)
    | fuel + 1, f, toks => do
        let (a, rest) ← parseExpr fuel toks
        parseAppArgs fuel (.app f a) rest

/-- Parse a definition body: nested `fun` seats
    around an expression. Returns the seats in
    order and the body. -/
def parseBody : Nat → List String →
    Option (List String × LExpr × List String)
  | 0, _ => none
  | fuel + 1, "(" :: "fun" :: x :: "=>" :: rest => do
      let (seats, body, rest₁) ← parseBody fuel rest
      match rest₁ with
      | ")" :: rest₂ => some (x :: seats, body, rest₂)
      | _ => none
  | fuel + 1, toks => do
      let (e, rest) ← parseExpr fuel toks
      some ([], e, rest)

/-- Print an expression as Sign. Compound operands
    keep their parentheses: in Sign `f x + 1`
    reads as `f (x + 1)`, so an application used
    as an operand must stay grouped. -/
def printExpr : LExpr → String
  | .num n => s!"{n}"
  | .var x => x
  | .bin op a b => s!"{printOperand a} {op} {printOperand b}"
  | .app f a => s!"{printHead f} {printOperand a}"
where
  printOperand : LExpr → String
    | .num n => s!"{n}"
    | .var x => x
    | e => s!"({printExpr e})"
  printHead : LExpr → String
    | .app f a => s!"{printHead f} {printOperand a}"
    | e => printOperand e

/-- The type ascription of an emitted definition:
    `Int → … → Int`. Returns the arrow count. -/
def arrowCount : List String → Option Nat
  | ["Int"] => some 0
  | "Int" :: "→" :: rest => (arrowCount rest).map (· + 1)
  | _ => none

/-- Read one emitted line back to a Sign line.
    Header lines read as nothing; anything outside
    the dialect is refused by name, never dropped
    silently. -/
def readLine (line : String) : Except String (Option String) :=
  let toks := tokenize 10000 line.toList
  match toks with
  | [] => .ok none
  | ["import", "Lambek"] => .ok none
  | ["open", "Lambek"] => .ok none
  | ["namespace", "Signet"] => .ok none
  | ["end", "Signet"] => .ok none
  | "def" :: name :: ":" :: rest =>
      let typeToks := rest.takeWhile (· != ":=")
      let bodyToks := (rest.dropWhile (· != ":=")).drop 1
      match arrowCount typeToks, parseBody 1000 bodyToks with
      | some arrows, some (seats, body, []) =>
          if seats.isEmpty then
            .error s!"lean2sign: value definition not yet: {line}"
          else if seats.length != arrows then
            .error s!"lean2sign: seats do not match type: {line}"
          else
            .ok (some s!"{name} : {String.intercalate " " seats} ? {printExpr body}")
      | _, _ => .error s!"lean2sign: unreadable definition: {line}"
  | "theorem" :: _name :: ":" :: rest =>
      match parseExpr 1000 rest with
      | some (e, "=" :: valueToks) =>
          -- The sequent value is not trusted or
          -- dropped quietly: re-emitting the Sign
          -- line recomputes it, and the round-trip
          -- pins below compare the whole text.
          let valueOk := match valueToks with
            | [v, ":=", "rfl"] => isNumTok v
            | ["-", v, ":=", "rfl"] => isNumTok v
            | _ => false
          if valueOk then .ok (some (printExpr e))
          else .error s!"lean2sign: unreadable sequent: {line}"
      | _ => .error s!"lean2sign: unreadable sequent: {line}"
  | _ => .error s!"lean2sign: unreadable line: {line}"

/-- Read emitted Lean text back to Sign text. -/
def lean2sign (text : String) : Except String String :=
  (text.splitOn "\n").foldlM
    (fun acc line =>
      (readLine line).map (fun
        | some s => acc ++ s ++ "\n"
        | none => acc))
    ""

instance : DecidableEq (Except String String)
  | .ok a, .ok b =>
      match decEq a b with
      | .isTrue h => .isTrue (by rw [h])
      | .isFalse h => .isFalse (fun hh => h (Except.ok.inj hh))
  | .error a, .error b =>
      match decEq a b with
      | .isTrue h => .isTrue (by rw [h])
      | .isFalse h => .isFalse (fun hh => h (Except.error.inj hh))
  | .ok _, .error _ => .isFalse (by simp)
  | .error _, .ok _ => .isFalse (by simp)

/-- The dot/scale emission, read back. -/
theorem lean2sign_dot_scale :
    lean2sign "import Lambek\nopen Lambek\nnamespace Signet\ndef dot : Int → Int → Int := (fun x => (fun y => (x * y)))\ndef scale : Int → Int → Int := (fun k => (fun x => (k * x)))\ntheorem sequence0 : (dot 2 3) = 6 := rfl\ntheorem sequence1 : (scale 4 5) = 20 := rfl\nend Signet\n"
      = .ok "dot : x y ? x * y\nscale : k x ? k * x\ndot 2 3\nscale 4 5\n"
    := by native_decide

/-- The triangle on this shape: Sign to Lean to
    Sign to Lean is the same text. The reader
    shared no tree with the emitter, so this is a
    measurement, not a restatement. -/
theorem roundtrip_dot_scale :
    (lean2sign "import Lambek\nopen Lambek\nnamespace Signet\ndef dot : Int → Int → Int := (fun x => (fun y => (x * y)))\ndef scale : Int → Int → Int := (fun k => (fun x => (k * x)))\ntheorem sequence0 : (dot 2 3) = 6 := rfl\ntheorem sequence1 : (scale 4 5) = 20 := rfl\nend Signet\n").map
        transpileFileEntrance
      = .ok "import Lambek\nopen Lambek\nnamespace Signet\ndef dot : Int → Int → Int := (fun x => (fun y => (x * y)))\ndef scale : Int → Int → Int := (fun k => (fun x => (k * x)))\ntheorem sequence0 : (dot 2 3) = 6 := rfl\ntheorem sequence1 : (scale 4 5) = 20 := rfl\nend Signet\n"
    := by native_decide

/-- Outside the dialect is refused by name. A
    value definition is the first named opening. -/
theorem lean2sign_refuses_value_def :
    lean2sign "def answer : Int := 42\n"
      = .error "lean2sign: value definition not yet: def answer : Int := 42"
    := by native_decide

theorem lean2sign_refuses_unparenthesised :
    lean2sign "theorem t : 3 + 4 = 7 := rfl\n"
      = .error "lean2sign: unreadable sequent: theorem t : 3 + 4 = 7 := rfl"
    := by native_decide

/-- The many-to-one point, measured: point-free
    `[+ 1]` goes in, the seat form comes back.
    Same arrow, canonical writing. -/
theorem point_free_canonicalises :
    lean2sign (transpileFileEntrance "succ : [+ 1]\nsucc 0")
      = .ok "succ : x ? x + 1\nsucc 0\n"
    := by native_decide

end Lean2Sign
end Lambek
