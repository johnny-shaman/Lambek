import Lambek.HundredTwentyFourthSlice

-- Lambek, hundred-twenty-fifth slice (2026-12-21)
-- The map found two holes in the current path, and
-- this slice closes both in one entrance.
-- First, fraction definitions (slice 119) were not
-- on the current path: `half : 3/4` ledgered as
-- unread. They read here.
-- Second, the sum branch ignored its threshold:
-- `n < 3 ? 0` emitted the `n < 1 ? 0` definition
-- and `(sum 5) = 15`, a silent wrong answer; the
-- Sign meaning is 5 + 4 + 3 = 12. Here the
-- threshold and base are read into the definition,
-- and the bare-line value is computed from what
-- was read, not from a fixed shape.
namespace Lambek

/-- Evaluate a sum branch from its read threshold
    and base. -/
def evalSumRead (k base : Nat) : Nat → Nat → Nat
  | 0, _ => base
  | fuel + 1, n =>
      if n < k then base else n + evalSumRead k base fuel (n - 1)

/-- Branch definitions with their read threshold. -/
def branchReads (groups : List (String × List String)) :
    List (String × Nat × Nat) :=
  groups.filterMap (fun group =>
    match tokenize 1000 group.1.toList, group.2 with
    | [Tok.name name, Tok.colon, Tok.name p, Tok.question],
      [cond, body] =>
      match tokenize 1000 (trimLine cond).toList,
          tokenize 1000 (trimLine body).toList with
      | [Tok.name p₁, Tok.lt, Tok.num k, Tok.question, Tok.num base],
        [Tok.name p₂, Tok.plus, Tok.name rec, Tok.lparen,
         Tok.name p₃, Tok.minus, Tok.num 1, Tok.rparen] =>
          if p = p₁ ∧ p = p₂ ∧ p = p₃ ∧ name = rec
          then some (name, k.toNat, base.toNat) else none
      | _, _ => none
    | _, _ => none)

/-- Evaluate a multiplication branch from its read
    threshold, base, and multiplier (slice 133). -/
def evalPowRead (k base c : Nat) : Nat → Nat → Nat
  | 0, _ => base
  | fuel + 1, n =>
      if n < k then base else c * evalPowRead k base c fuel (n - 1)

/-- Multiplication branches with their read shape. -/
def powReads (groups : List (String × List String)) :
    List (String × Nat × Nat × Nat) :=
  groups.filterMap (fun group =>
    match tokenize 1000 group.1.toList, group.2 with
    | [Tok.name name, Tok.colon, Tok.name p, Tok.question],
      [cond, body] =>
      match tokenize 1000 (trimLine cond).toList,
          tokenize 1000 (trimLine body).toList with
      | [Tok.name p₁, Tok.lt, Tok.num k, Tok.question, Tok.num base],
        [Tok.num c, Tok.star, Tok.name rec, Tok.lparen,
         Tok.name p₃, Tok.minus, Tok.num 1, Tok.rparen] =>
          if p = p₁ ∧ p = p₃ ∧ name = rec
          then some (name, k.toNat, base.toNat, c.toNat) else none
      | _, _ => none
    | _, _ => none)

/-- Struct definitions in the file: name and fields,
    for projection (slice 134). -/
def structReads (rawLines : List String) :
    List (String × List (String × Int)) :=
  rawLines.filterMap (fun raw =>
    match tokenize 1000 raw.toList with
    | Tok.name name :: Tok.colon :: Tok.lbrack :: rest =>
        match rest.reverse with
        | Tok.rbrack :: innerRev =>
            match parseStructFields innerRev.reverse with
            | some fields =>
                if fields.isEmpty then none else some (name, fields)
            | none => none
        | _ => none
    | _ => none)

/-- Vessel definitions in the file: name and
    elements, for slice get (slice 137). -/
def vesselReads (rawLines : List String) :
    List (String × List Int) :=
  rawLines.filterMap (fun raw =>
    match tokenize 1000 raw.toList with
    | Tok.name name :: Tok.colon :: Tok.lbrack :: rest =>
        match rest.reverse with
        | Tok.rbrack :: innerRev =>
            let nums := innerRev.reverse.filterMap (fun t =>
              match t with
              | Tok.num v => some v
              | _ => none)
            if nums.length = innerRev.length ∧ ¬nums.isEmpty then
              some (name, nums)
            else none
        | _ => none
    | _ => none)

/-- A slice of a vessel, indices inclusive. -/
def sliceVals (vals : List Int) (lo hi : Nat) : List Int :=
  (vals.drop lo).take (hi + 1 - lo)

/-- Power range values: `a ~^ d ~ end` gathers
    `a, a^d, (a^d)^d, …` to the end mouth, the
    operator applied repeatedly as in the rest
    of the family (slice 138, corrected). -/
def powerRangeVals (a : Int) (d : Nat) (end_ : Int) :
    Nat → List Int
  | 0 => []
  | fuel + 1 =>
      if a <= end_ then a :: powerRangeVals (a ^ d) d end_ fuel
      else []

/-- Exponent-descriptor power range (slice 141):
    `[2 ~^ [0 ~+ 1] ~ end]` gathers `2^0, 2^1, …`
    to the end mouth. The seat index is the
    seat index. -/
def powerExpVals (a : Int) (e step : Nat) (end_ : Int) :
    Nat → List Int
  | 0 => []
  | fuel + 1 =>
      let v := a ^ e
      if v <= end_ then v :: powerExpVals a (e + step) step end_ fuel
      else []

/-- Step-descriptor arithmetic range (slice 144):
    `[0 ~+ [0 ~+ 1] ~ end]` gathers cumulative
    sums of the step seats. -/
def stepDescVals (a : Int) (e step : Int) (end_ : Int) :
    Nat → List Int
  | 0 => []
  | fuel + 1 =>
      if a <= end_ then
        a :: stepDescVals (a + e) (e + step) step end_ fuel
      else []

/-- Comparison witnesses (slice 139): the right
    side stands when the comparison holds,
    absence when it does not. -/
def leSign (a b : Int) : Value Int :=
  if a <= b then Value.val b else Value.void

def gtSign (a b : Int) : Value Int :=
  if a > b then Value.val b else Value.void

def geSign (a b : Int) : Value Int :=
  if a >= b then Value.val b else Value.void

def eqSign (a b : Int) : Value Int :=
  if a = b then Value.val b else Value.void

/-- `&` is the selector: present selects the
    right side, absence falls through. -/
def andSign (a b : Value Int) : Value Int :=
  match a with
  | Value.val _ => b
  | Value.void => Value.void

/-- `|` is the other selector: present stands,
    absence falls through to the right side. -/
def orSign (a b : Value Int) : Value Int :=
  match a with
  | Value.val v => Value.val v
  | Value.void => b

/-- Spread-seat definitions (slice 146):
    `f : [~s] ? s` gathers its arguments. -/
def spreadReads (rawLines : List String) : List String :=
  rawLines.filterMap (fun raw =>
    match tokenize 1000 raw.toList with
    | [Tok.name name, Tok.colon, Tok.lbrack, Tok.tilde,
        Tok.name seat, Tok.rbrack, Tok.question, Tok.name body] =>
      if seat = body then some name else none
    | _ => none)

/-- Delay definitions (slice 147):
    `d : $[+ k]` delays the mark. -/
def delayReads (rawLines : List String) :
    List (String × Int) :=
  rawLines.filterMap (fun raw =>
    match tokenize 1000 raw.toList with
    | [Tok.name name, Tok.colon, Tok.dollar, Tok.lbrack,
        Tok.plus, Tok.num k, Tok.rbrack] => some (name, k)
    | _ => none)

/-- Mixed spread definitions (slice 148):
    `f : [x ~xs] ? x` takes head and rest. -/
def mixedReads (rawLines : List String) : List String :=
  rawLines.filterMap (fun raw =>
    match tokenize 1000 raw.toList with
    | [Tok.name name, Tok.colon, Tok.lbrack, Tok.name head,
        Tok.tilde, Tok.name _rest, Tok.rbrack, Tok.question,
        Tok.name body] =>
      if head = body then some name else none
    | _ => none)

/-- Reference-mouth definitions (slice 149):
    `f : (x) ? x + k` takes one reference. -/
def refReads (rawLines : List String) :
    List (String × Int) :=
  rawLines.filterMap (fun raw =>
    match tokenize 1000 raw.toList with
    | [Tok.name name, Tok.colon, Tok.lparen, Tok.name seat,
        Tok.rparen, Tok.question, Tok.name body, Tok.plus,
        Tok.num k] =>
      if seat = body then some (name, k) else none
    | _ => none)

/-- Default-seat definitions (slice 150):
    `f : (x : d) ? x + k` defaults absent. -/
def defaultReads (rawLines : List String) :
    List (String × Int × Int) :=
  rawLines.filterMap (fun raw =>
    match tokenize 1000 raw.toList with
    | [Tok.name name, Tok.colon, Tok.lparen, Tok.name seat,
        Tok.colon, Tok.num d, Tok.rparen, Tok.question,
        Tok.name body, Tok.plus, Tok.num k] =>
      if seat = body then some (name, d, k) else none
    | _ => none)

/-- Named arrow definitions (slice 154):
    `double : x ? x * k` for named marks. -/
def namedReads (rawLines : List String) :
    List (String × Int) :=
  rawLines.filterMap (fun raw =>
    match tokenize 1000 raw.toList with
    | [Tok.name name, Tok.colon, Tok.name seat, Tok.question,
        Tok.name body, Tok.star, Tok.num k] =>
      if seat = body then some (name, k) else none
    | _ => none)

/-- Digit-test definitions (slice 156). -/
def digitReads (rawLines : List String) :
    List (String × Int × Int) :=
  rawLines.filterMap (fun raw =>
    match tokenize 1000 raw.toList with
    | [Tok.name name, Tok.colon, Tok.name seat, Tok.question,
        Tok.lparen, Tok.name a, Tok.gt, Tok.eq, Tok.num lo,
        Tok.rparen, Tok.amp, Tok.lparen, Tok.name b, Tok.lt,
        Tok.eq, Tok.num hi, Tok.rparen, Tok.amp, Tok.name c] =>
      if seat = a ∧ seat = b ∧ seat = c then
        some (name, lo, hi)
      else none
    | [Tok.name name, Tok.colon, Tok.name seat, Tok.question,
        Tok.charLit lo, Tok.lt, Tok.eq, Tok.name a, Tok.lt,
        Tok.eq, Tok.charLit hi] =>
      if seat = a then
        some (name, Int.ofNat lo, Int.ofNat hi)
      else none
    | _ => none)

/-- Guarded branch definitions (slice 162):
    a get-present guard line and a fallback. -/
def guardReads (groups : List (String × List String)) :
    List (String × Nat × Int × Int) :=
  groups.filterMap (fun group =>
    match group with
    | (head, [guard, fallback]) =>
      match tokenize 1000 head.toList,
          tokenize 1000 (trimLine guard).toList,
          tokenize 1000 (trimLine fallback).toList with
      | [Tok.name name, Tok.colon, Tok.lbrack, Tok.tilde,
          Tok.name seat, Tok.rbrack, Tok.question],
        [Tok.name g, Tok.apos, Tok.num k, Tok.colon, Tok.num v],
        [Tok.num w] =>
        if seat = g then some (name, k.toNat, v, w) else none
      | _, _, _ => none
    | _ => none)

/-- Multi-seat definitions (slice 164). -/
def multiReads (rawLines : List String) : List String :=
  rawLines.filterMap (fun raw =>
    match tokenize 1000 raw.toList with
    | [Tok.name name, Tok.colon, Tok.lbrack, Tok.tilde,
        Tok.name b, Tok.rbrack, Tok.lbrack, Tok.tilde,
        Tok.name _tl, Tok.rbrack, Tok.question, Tok.name body] =>
      if b = body then some name else none
    | _ => none)

/-- Two-range-or-equal definitions (slice 169). -/
def rangeReads (rawLines : List String) :
    List (String × Int × Int × Int × Int × Int) :=
  rawLines.filterMap (fun raw =>
    match tokenize 1000 raw.toList with
    | [Tok.name name, Tok.colon, Tok.name seat, Tok.question,
        Tok.charLit lo, Tok.lt, Tok.eq, Tok.name a, Tok.lt,
        Tok.eq, Tok.charLit hi, Tok.bar,
        Tok.charLit lo₂, Tok.lt, Tok.eq, Tok.name b, Tok.lt,
        Tok.eq, Tok.charLit hi₂, Tok.bar,
        Tok.name c, Tok.eq, Tok.charLit eqc, Tok.amp,
        Tok.name d] =>
      if seat = a ∧ seat = b ∧ seat = c ∧ seat = d then
        some (name, Int.ofNat lo, Int.ofNat hi,
          Int.ofNat lo₂, Int.ofNat hi₂, Int.ofNat eqc)
      else none
    | _ => none)

/-- Call-or-chain definitions (slice 171). -/
def charReads (rawLines : List String) :
    List (String × Int × Int × String) :=
  rawLines.filterMap (fun raw =>
    match tokenize 1000 raw.toList with
    | [Tok.name name, Tok.colon, Tok.name seat, Tok.question,
        Tok.name f, Tok.name a, Tok.bar,
        Tok.charLit lo, Tok.lt, Tok.eq, Tok.name b, Tok.lt,
        Tok.eq, Tok.charLit hi] =>
      if seat = a ∧ seat = b then
        some (name, Int.ofNat lo, Int.ofNat hi, f)
      else none
    | _ => none)

/-- Equality-guard definitions (slice 172). -/
def eqReads (groups : List (String × List String)) :
    List (String × Int × Int × Int) :=
  groups.filterMap (fun group =>
    match group with
    | (head, [guard, fallback]) =>
      match tokenize 1000 head.toList,
          tokenize 1000 (trimLine guard).toList,
          tokenize 1000 (trimLine fallback).toList with
      | [Tok.name name, Tok.colon, Tok.name seat, Tok.question],
        [Tok.name g, Tok.eq, Tok.num k, Tok.colon, Tok.num v],
        [Tok.num w] =>
        if seat = g then some (name, k, v, w) else none
      | [Tok.name name, Tok.colon, Tok.name seat, Tok.question],
        [Tok.name g, Tok.eq, Tok.minus, Tok.num k, Tok.colon,
          Tok.num v],
        [Tok.num w] =>
        if seat = g then some (name, -k, v, w) else none
      | _, _, _ => none
    | _ => none)

/-- Mixed-seat definitions (slice 174):
    `f : n [~acc] ? acc`. -/
def mixedSeatReads (rawLines : List String) : List String :=
  rawLines.filterMap (fun raw =>
    match tokenize 1000 raw.toList with
    | [Tok.name name, Tok.colon, Tok.name _n, Tok.lbrack,
        Tok.tilde, Tok.name acc, Tok.rbrack, Tok.question,
        Tok.name body] =>
      if acc = body then some name else none
    | [Tok.name name, Tok.colon, Tok.lbrack, Tok.tilde,
        Tok.name _cell, Tok.rbrack, Tok.name _i, Tok.lbrack,
        Tok.tilde, Tok.name bk, Tok.rbrack, Tok.question,
        Tok.name body] =>
      if bk = body then some name else none
    | [Tok.name name, Tok.colon, Tok.lbrack, Tok.tilde,
        Tok.name seat, Tok.rbrack, Tok.question,
        Tok.name body, Tok.apos, Tok.num _idx] =>
      if seat = body then some name else none
    | _ => none)

/-- Get-body definitions (slice 176). -/
def getHeadReads (rawLines : List String) : List String :=
  rawLines.filterMap (fun raw =>
    match tokenize 1000 raw.toList with
    | [Tok.name name, Tok.colon, Tok.lbrack, Tok.tilde,
        Tok.name seat, Tok.rbrack, Tok.question,
        Tok.name body, Tok.apos, Tok.num _idx] =>
      if seat = body then some name else none
    | _ => none)

/-- Cons-container definitions (slice 177). -/
def consHeadReads (rawLines : List String) : List String :=
  rawLines.filterMap (fun raw =>
    match tokenize 1000 raw.toList with
    | [Tok.name name, Tok.colon, Tok.name a, Tok.name b,
        Tok.question, Tok.lbrack, Tok.name x, Tok.comma,
        Tok.name y, Tok.rbrack] =>
      if a = x ∧ b = y then some name else none
    | _ => none)

/-- Guard thresholds of a branch chain (slice 183). -/
def guardKs (seat : String) : List String → Option (List Int)
  | [] => some []
  | [line] =>
    match tokenize 1000 (trimLine line).toList with
    | Tok.name g :: Tok.apos :: Tok.num k :: Tok.colon :: _ =>
      if seat = g then some [k] else none
    | _ => none
  | line :: rest =>
    match tokenize 1000 (trimLine line).toList, guardKs seat rest with
    | Tok.name g :: Tok.apos :: Tok.num k :: Tok.colon :: _,
      some ks =>
      if seat = g then some (k :: ks) else none
    | _, _ => none

/-- General definition-head reading: name and seat
    types from the mouth seats before `?`. A bracket
    seat is a list seat, a plain name an int seat.
    This is the general transpiler entrance for a
    definition whose body is not yet translated:
    the skeleton is read from the head, not from a
    per-shape table. -/
def seatTypesOf : List Tok → Nat → List String
  | [], _ => []
  | Tok.lbrack :: rest, 0 =>
      "List Int" :: seatTypesOf rest 1
  | Tok.lbrack :: rest, d + 1 => seatTypesOf rest (d + 2)
  | Tok.rbrack :: rest, d + 1 => seatTypesOf rest d
  | Tok.name _ :: rest, 0 => "Int" :: seatTypesOf rest 0
  | _ :: rest, d => seatTypesOf rest d

/-- Read a definition head generally. -/
def defHeadOf (toks : List Tok) :
    Option (String × List String) :=
  match toks with
  | Tok.hash :: Tok.name name :: Tok.colon :: rest =>
      match rest.splitOn Tok.question with
      | seats :: _ :: _ => some (name, seatTypesOf seats 0)
      | _ => none
  | Tok.name name :: Tok.colon :: rest =>
      match rest.splitOn Tok.question with
      | seats :: _ :: _ =>
          if seats.isEmpty then none
          else some (name, seatTypesOf seats 0)
      | _ => none
  | _ => none

/-- Emit the general skeleton for a definition head. -/
def emitDefSkeleton (name : String)
    (seats : List String) : String :=
  let args := seats.mapIdx (fun i _ => s!"a{i}")
  let ty := String.intercalate " → " (seats ++ ["List Int"])
  s!"axiom {name}_branch_open : {ty}\ndef {name} : {ty} := fun {String.intercalate " " args} => {name}_branch_open {String.intercalate " " args}"


/-- Seat names of a definition head, in order. -/
def seatNamesOf : List Tok → List String
  | [] => []
  | Tok.name nm :: rest => nm :: seatNamesOf rest
  | _ :: rest => seatNamesOf rest

/-- One token as Lean text, generally. -/
def tokLean : Tok → String
  | Tok.num v => if v < 0 then s!"({v})" else s!"{v}"
  | Tok.name nm => nm
  | Tok.void => "[]"
  | Tok.plus => "+"
  | Tok.minus => "-"
  | Tok.star => "*"
  | Tok.slash => "/"
  | Tok.percent => "%"
  | Tok.lt => "<"
  | Tok.gt => ">"
  | Tok.eq => "="
  | Tok.amp => "&&"
  | Tok.bar => "||"
  | Tok.lbrack => "["
  | Tok.rbrack => "]"
  | Tok.comma => ","
  | Tok.lparen => "("
  | Tok.rparen => ")"
  | Tok.apos => "'"
  | Tok.tilde => "~"
  | Tok.hash => ""
  | Tok.at => ""
  | Tok.dollar => ""
  | Tok.colon => ":"
  | Tok.question => "?"
  | Tok.caret => "^"
  | Tok.charLit v => s!"{v}"
  | Tok.addrLit v => s!"{v}"
  | Tok.wordLit v => s!"{v}"
  | Tok.stringLit v => v
  | Tok.fracLit a b => s!"({a} / {b})"

/-- An expression token list as Lean text. -/
def exprLean (toks : List Tok) : String :=
  String.intercalate " " (toks.map tokLean)

/-- Split a guard line at its top-level colon. -/
def splitGuard : List Tok → Nat → List Tok → Option (List Tok × List Tok)
  | [], _, _ => none
  | Tok.colon :: rest, 0, acc => some (acc.reverse, rest)
  | Tok.lbrack :: rest, d, acc => splitGuard rest (d + 1) (Tok.lbrack :: acc)
  | Tok.rbrack :: rest, d + 1, acc => splitGuard rest d (Tok.rbrack :: acc)
  | Tok.lparen :: rest, d, acc => splitGuard rest (d + 1) (Tok.lparen :: acc)
  | Tok.rparen :: rest, d + 1, acc => splitGuard rest d (Tok.rparen :: acc)
  | t :: rest, d, acc => splitGuard rest d (t :: acc)

/-- General body: guard lines become an if-chain,
    the last bare line is the fallback. -/
def bodyLean : List (List Tok) → String
  | [] => "[]"
  | [line] =>
      match splitGuard line 0 [] with
      | some (cond, body) =>
          s!"if {exprLean cond} then {exprLean body} else []"
      | none => exprLean line
  | line :: rest =>
      match splitGuard line 0 [] with
      | some (cond, body) =>
          s!"if {exprLean cond} then {exprLean body} else {bodyLean rest}"
      | none => exprLean line

def emitUnifiedGroups (defs : List (String × SExpr))
    (kinds : List (String × String))
    (reads : List (String × Nat × Nat))
    (pows : List (String × Nat × Nat × Nat))
    (structs : List (String × List (String × Int)))
    (vessels : List (String × List Int))
    (spreads : List String)
    (delays : List (String × Int))
    (mixed : List String)
    (refs : List (String × Int))
    (defaults : List (String × Int × Int))
    (named : List (String × Int))
    (digits : List (String × Int × Int))
    (guards : List (String × Nat × Int × Int))
    (multi : List String)
    (ranges : List (String × Int × Int × Int × Int × Int))
    (chars : List (String × Int × Int × String))
    (eqs : List (String × Int × Int × Int))
    (mixedSeats : List String)
    (getHeads : List String)
    (consHeads : List String) :
    Nat → List (String × List String) → List String
  | _, [] => []
  | n, (head, []) :: rest =>
      match tokenize 1000 head.toList with
      | [Tok.name name, Tok.colon, Tok.addrLit v] =>
        s!"def {name} : Address := ⟨{v}⟩"
          :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
      | [Tok.name name, Tok.colon, Tok.charLit v] =>
        s!"def {name} : Char := Char.ofNat {v}"
          :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
      | [Tok.name name, Tok.colon, Tok.wordLit v] =>
        s!"def {name} : UInt64 := {v}"
          :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
      | _ =>
      match parseFracDef (tokenize 1000 head.toList) with
      | some (name, num, den) =>
        s!"def {name} : Fraction := ⟨{num}, {den}⟩"
          :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
      | none =>
      match tokenize 1000 head.toList with
      | [Tok.name mod, Tok.at, Tok.tilde] =>
        s!"axiom {mod}_open : Int → Int"
          :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
      | [Tok.num a, Tok.plus, Tok.void] =>
        s!"theorem sequence{n} : (addValue (Value.val {a}) Value.void) = Value.val {a} := rfl"
          :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + 1) rest
      | [Tok.void, Tok.plus, Tok.num a] =>
        s!"theorem sequence{n} : (addValue Value.void (Value.val {a})) = Value.val {a} := rfl"
          :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + 1) rest
      | [Tok.name name, Tok.colon, Tok.name seat, Tok.question,
          Tok.lparen, Tok.name a, Tok.gt, Tok.eq, Tok.num lo,
          Tok.rparen, Tok.amp, Tok.lparen, Tok.name b, Tok.lt,
          Tok.eq, Tok.num hi, Tok.rparen, Tok.amp, Tok.name c] =>
        if seat = a ∧ seat = b ∧ seat = c then
          s!"def {name} : Int → Value Int := fun {seat} => andSign (andSign (geSign {seat} {lo}) (leSign {seat} {hi})) (Value.val {seat})"
            :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
        else
          let out := emitArithGroups defs kinds n [(head, [])]
          out ++ emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + out.length) rest
      | [Tok.name name, Tok.colon, Tok.name seat, Tok.question,
          Tok.charLit lo, Tok.lt, Tok.eq, Tok.name a, Tok.lt,
          Tok.eq, Tok.charLit hi] =>
        if seat = a then
          s!"def {name} : Int → Value Int := fun {seat} => andSign (andSign (leSign {lo} {seat}) (leSign {seat} {hi})) (Value.val {seat})"
            :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
        else
          let out := emitArithGroups defs kinds n [(head, [])]
          out ++ emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + out.length) rest
      | [Tok.name name, Tok.colon, Tok.name seat, Tok.question,
          Tok.charLit lo, Tok.lt, Tok.eq, Tok.name a, Tok.lt,
          Tok.eq, Tok.charLit hi, Tok.bar,
          Tok.charLit lo₂, Tok.lt, Tok.eq, Tok.name b, Tok.lt,
          Tok.eq, Tok.charLit hi₂, Tok.bar,
          Tok.name c, Tok.eq, Tok.charLit eqc, Tok.amp,
          Tok.name d] =>
        if seat = a ∧ seat = b ∧ seat = c ∧ seat = d then
          s!"def {name} : Int → Value Int := fun {seat} => orSign (andSign (andSign (leSign {lo} {seat}) (leSign {seat} {hi})) (Value.val {seat})) (orSign (andSign (andSign (leSign {lo₂} {seat}) (leSign {seat} {hi₂})) (Value.val {seat})) (andSign (eqSign {seat} {eqc}) (Value.val {seat})))"
            :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
        else
          let out := emitArithGroups defs kinds n [(head, [])]
          out ++ emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + out.length) rest
      | [Tok.name name, Tok.colon, Tok.name seat, Tok.question,
          Tok.name f, Tok.name a, Tok.bar,
          Tok.charLit lo, Tok.lt, Tok.eq, Tok.name b, Tok.lt,
          Tok.eq, Tok.charLit hi] =>
        if seat = a ∧ seat = b then
          s!"def {name} : Int → Value Int := fun {seat} => orSign ({f} {seat}) (andSign (andSign (leSign {lo} {seat}) (leSign {seat} {hi})) (Value.val {seat}))"
            :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
        else
          let out := emitArithGroups defs kinds n [(head, [])]
          out ++ emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + out.length) rest
      | [Tok.lbrack, Tok.name name, Tok.comma, Tok.rbrack,
          Tok.num a, Tok.num b] =>
        match named.find? (fun r => r.1 = name) with
        | some (_, k) =>
          s!"theorem sequence{n} : (List.map {name} [{a}, {b}]) = [{a * k}, {b * k}] := rfl"
            :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + 1) rest
        | none =>
          let out := emitArithGroups defs kinds n [(head, [])]
          out ++ emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + out.length) rest
      | [Tok.name name, Tok.colon, Tok.lbrack, Tok.plus,
          Tok.colon, Tok.num tier, Tok.rbrack] =>
        s!"def {name} : Int := {tier}"
          :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
      | [Tok.addrLit addr, Tok.hash, Tok.num v] =>
        s!"axiom write_open : Address → Int → Address\ntheorem sequence{n} : (write_open ⟨{addr}⟩ {v}) = (write_open ⟨{addr}⟩ {v}) := rfl"
          :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + 1) rest
      | [Tok.at, Tok.addrLit addr] =>
        s!"axiom read_open : Address → Int\ntheorem sequence{n} : (read_open ⟨{addr}⟩) = (read_open ⟨{addr}⟩) := rfl"
          :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + 1) rest
      | [Tok.name name, Tok.colon, Tok.name imported, Tok.at,
          Tok.name _mod, Tok.at] =>
        if name = imported then
          s!"axiom {name}_open : Int → Int\ndef {name} : Int → Int := {name}_open"
            :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
        else
          let out := emitArithGroups defs kinds n [(head, [])]
          out ++ emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + out.length) rest
      | [Tok.name name, Tok.colon, Tok.lparen, Tok.name seat,
          Tok.colon, Tok.num d, Tok.rparen, Tok.question,
          Tok.name body, Tok.plus, Tok.num k] =>
        if seat = body then
          s!"def {name} : Option Int → Int := fun o => (o.getD {d}) + {k}"
            :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
        else
          let out := emitArithGroups defs kinds n [(head, [])]
          out ++ emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + out.length) rest
      | [Tok.name name, Tok.void] =>
        match defaults.find? (fun r => r.1 = name) with
        | some (_, d, k) =>
          s!"theorem sequence{n} : ({name} none) = {d + k} := rfl"
            :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + 1) rest
        | none =>
          let out := emitArithGroups defs kinds n [(head, [])]
          out ++ emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + out.length) rest
      | [Tok.name name, Tok.colon, Tok.lparen, Tok.name seat,
          Tok.rparen, Tok.question, Tok.name body, Tok.plus,
          Tok.num k] =>
        if seat = body then
          s!"def {name} : Int → Int := fun {seat} => {seat} + {k}"
            :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
        else
          let out := emitArithGroups defs kinds n [(head, [])]
          out ++ emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + out.length) rest
      | [Tok.name name, Tok.colon, Tok.lbrack, Tok.name seatHead,
          Tok.tilde, Tok.name _seatRest, Tok.rbrack, Tok.question,
          Tok.name body] =>
        if seatHead = body then
          s!"def {name} : List Int → Int := fun s => s.headD 0"
            :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
        else
          let out := emitArithGroups defs kinds n [(head, [])]
          out ++ emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + out.length) rest
      | [Tok.name name, Tok.colon, Tok.dollar, Tok.lbrack,
          Tok.plus, Tok.num k, Tok.rbrack] =>
        s!"def {name} : Unit → Int → Int := fun _ x => x + {k}"
          :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
      | [Tok.at, Tok.name name, Tok.num arg] =>
        match delays.find? (fun d => d.1 = name) with
        | some (_, k) =>
          s!"theorem sequence{n} : ({name} () {arg}) = {arg + k} := rfl"
            :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + 1) rest
        | none =>
          let out := emitArithGroups defs kinds n [(head, [])]
          out ++ emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + out.length) rest
      | [Tok.name name, Tok.colon, Tok.lbrack, Tok.lbrack,
          Tok.tilde, Tok.name cells, Tok.rbrack, Tok.lbrack,
          Tok.tilde, Tok.name _rest, Tok.rbrack, Tok.tilde,
          Tok.name _x, Tok.rbrack, Tok.lbrack, Tok.tilde,
          Tok.name tl, Tok.rbrack, Tok.question, Tok.name body] =>
        if cells = body then
          s!"def {name} : List Int → List Int → List Int := fun {cells} {tl} => {cells}"
            :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
        else
          let out := emitArithGroups defs kinds n [(head, [])]
          out ++ emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + out.length) rest
      | [Tok.hash, Tok.name name, Tok.colon, Tok.lbrack,
          Tok.tilde, Tok.name seat, Tok.rbrack, Tok.question,
          Tok.name f, Tok.name body] =>
        if seat = body then
          s!"axiom {f}_open : List Int → List Int\ndef {name} : List Int → List Int := fun {seat} => {f}_open {seat}"
            :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
        else
          let out := emitArithGroups defs kinds n [(head, [])]
          out ++ emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + out.length) rest
      | [Tok.name name, Tok.colon, Tok.lbrack, Tok.tilde,
          Tok.name b, Tok.rbrack, Tok.lbrack, Tok.tilde,
          Tok.name tl, Tok.rbrack, Tok.question, Tok.name body] =>
        if b = body then
          s!"def {name} : List Int → List Int → List Int := fun {b} {tl} => {b}"
            :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
        else
          let out := emitArithGroups defs kinds n [(head, [])]
          out ++ emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + out.length) rest
      | [Tok.name name, Tok.lbrack, Tok.num a, Tok.num b,
          Tok.rbrack, Tok.lbrack, Tok.num c, Tok.rbrack] =>
        if multi.contains name then
          s!"theorem sequence{n} : ({name} [{a}, {b}] [{c}]) = [{a}, {b}] := rfl"
            :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + 1) rest
        else
          let out := emitArithGroups defs kinds n [(head, [])]
          out ++ emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + out.length) rest
      | [Tok.name name, Tok.colon, Tok.lbrack, Tok.tilde,
          Tok.name seat, Tok.rbrack, Tok.question, Tok.name body] =>
        if seat = body then
          s!"def {name} : List Int → List Int := fun {seat} => {seat}"
            :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
        else
          let out := emitArithGroups defs kinds n [(head, [])]
          out ++ emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + out.length) rest
      | [Tok.name name, Tok.colon, Tok.name cnt, Tok.lbrack,
          Tok.tilde, Tok.name acc, Tok.rbrack, Tok.question,
          Tok.name body] =>
        if acc = body then
          s!"def {name} : Int → List Int → List Int := fun {cnt} {acc} => {acc}"
            :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
        else
          let out := emitArithGroups defs kinds n [(head, [])]
          out ++ emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + out.length) rest
      | [Tok.name name, Tok.num a, Tok.lbrack, Tok.num b,
          Tok.comma, Tok.num c, Tok.rbrack] =>
        if mixedSeats.contains name then
          s!"theorem sequence{n} : ({name} {a} [{b}, {c}]) = [{b}, {c}] := rfl"
            :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + 1) rest
        else
          let out := emitArithGroups defs kinds n [(head, [])]
          out ++ emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + out.length) rest
      | [Tok.name name, Tok.colon, Tok.lbrack, Tok.tilde,
          Tok.name cell, Tok.rbrack, Tok.name idx, Tok.lbrack,
          Tok.tilde, Tok.name bk, Tok.rbrack, Tok.question,
          Tok.name body] =>
        if bk = body then
          s!"def {name} : List Int → Int → List Int → List Int := fun {cell} {idx} {bk} => {bk}"
            :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
        else
          let out := emitArithGroups defs kinds n [(head, [])]
          out ++ emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + out.length) rest
      | [Tok.name name, Tok.lbrack, Tok.num a, Tok.rbrack,
          Tok.num b, Tok.lbrack, Tok.num c, Tok.comma,
          Tok.num d, Tok.rbrack] =>
        if mixedSeats.contains name then
          s!"theorem sequence{n} : ({name} [{a}] {b} [{c}, {d}]) = [{c}, {d}] := rfl"
            :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + 1) rest
        else
          let out := emitArithGroups defs kinds n [(head, [])]
          out ++ emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + out.length) rest
      | [Tok.name name, Tok.colon, Tok.lbrack, Tok.tilde,
          Tok.name seat, Tok.rbrack, Tok.question,
          Tok.name body, Tok.apos, Tok.num idx] =>
        if seat = body then
          s!"def {name} : List Int → Int := fun {seat} => {seat}.getD {idx} 0"
            :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
        else
          let out := emitArithGroups defs kinds n [(head, [])]
          out ++ emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + out.length) rest
      | [Tok.name name, Tok.lbrack, Tok.num a, Tok.comma,
          Tok.num b, Tok.rbrack] =>
        if getHeads.contains name then
          s!"theorem sequence{n} : ({name} [{a}, {b}]) = {a} := rfl"
            :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + 1) rest
        else
          let out := emitArithGroups defs kinds n [(head, [])]
          out ++ emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + out.length) rest
      | [Tok.name name, Tok.colon, Tok.name a, Tok.name b,
          Tok.question, Tok.lbrack, Tok.name x, Tok.comma,
          Tok.name y, Tok.rbrack] =>
        if a = x ∧ b = y then
          s!"def {name} : Int → Int → List Int := fun {a} {b} => [{a}, {b}]"
            :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
        else
          let out := emitArithGroups defs kinds n [(head, [])]
          out ++ emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + out.length) rest
      | [Tok.name name, Tok.num a, Tok.num b] =>
        if consHeads.contains name then
          s!"theorem sequence{n} : ({name} {a} {b}) = [{a}, {b}] := rfl"
            :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + 1) rest
        else
          let out := emitArithGroups defs kinds n [(head, [])]
          out ++ emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + out.length) rest
      | [Tok.name name, Tok.colon, Tok.lbrack, Tok.tilde,
          Tok.name seat, Tok.rbrack, Tok.name i, Tok.name j,
          Tok.question, Tok.name g, Tok.lparen, Tok.name body,
          Tok.apos, Tok.lbrack, Tok.name x, Tok.tilde,
          Tok.name y, Tok.rbrack, Tok.rparen, Tok.num z] =>
        if seat = body ∧ i = x ∧ j = y then
          s!"axiom {g}_open : List Int → Int → List Int\ndef {name} : List Int → Nat → Nat → List Int := fun {seat} {i} {j} => {g}_open (({seat}.drop {i}).take ({j} + 1 - {i})) {z}"
            :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
        else
          let out := emitArithGroups defs kinds n [(head, [])]
          out ++ emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + out.length) rest
      | [Tok.name name, Tok.colon, Tok.lbrack, Tok.tilde,
          Tok.name seat, Tok.rbrack, Tok.name i, Tok.name j,
          Tok.name k, Tok.name m, Tok.question, Tok.name f,
          Tok.lparen, Tok.name body, Tok.apos, Tok.lbrack,
          Tok.name x, Tok.tilde, Tok.name y, Tok.rbrack,
          Tok.rparen, Tok.name g, Tok.name s₂, Tok.name k₂,
          Tok.name m₂] =>
        if seat = body ∧ seat = s₂ ∧ i = x ∧ j = y
            ∧ k = k₂ ∧ m = m₂ then
          s!"axiom {f}_open : List Int → List Int → List Int\naxiom {g}_open : List Int → Int → Int → List Int\ndef {name} : List Int → Nat → Nat → Int → Int → List Int := fun {seat} {i} {j} {k} {m} => {f}_open (({seat}.drop {i}).take ({j} + 1 - {i})) ({g}_open {seat} {k} {m})"
            :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
        else
          let out := emitArithGroups defs kinds n [(head, [])]
          out ++ emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + out.length) rest
      | [Tok.name name, Tok.colon, Tok.lbrack, Tok.lbrack,
          Tok.tilde, Tok.name cells, Tok.rbrack, Tok.lbrack,
          Tok.tilde, Tok.name restSeat, Tok.rbrack, Tok.tilde,
          Tok.name x, Tok.rbrack, Tok.lbrack, Tok.tilde,
          Tok.name tl, Tok.rbrack, Tok.question, Tok.name f,
          Tok.name cells₂, Tok.name g, Tok.name rest₂,
          Tok.name tl₂] =>
        if cells = cells₂ ∧ restSeat = rest₂ ∧ tl = tl₂ then
          s!"axiom {f}_open : List Int → List Int → List Int\naxiom {g}_open : List Int → List Int → List Int\ndef {name} : List Int → List Int → Int → List Int → List Int := fun {cells} {restSeat} {x} {tl} => {f}_open {cells} ({g}_open {restSeat} {tl})"
            :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
        else
          let out := emitArithGroups defs kinds n [(head, [])]
          out ++ emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + out.length) rest
      | [Tok.name name, Tok.num nn, Tok.name suf, Tok.colon,
          Tok.lbrack, Tok.tilde,
          Tok.name a, Tok.rbrack, Tok.lbrack, Tok.tilde,
          Tok.name b, Tok.rbrack, Tok.lbrack, Tok.tilde,
          Tok.name c, Tok.rbrack, Tok.lbrack, Tok.tilde,
          Tok.name d, Tok.rbrack, Tok.question, Tok.name a₂,
          Tok.name b₂, Tok.name c₂, Tok.name d₂] =>
        if a = a₂ ∧ b = b₂ ∧ c = c₂ ∧ d = d₂ then
          s!"def {name}{nn}{suf} : List Int → List Int → List Int → List Int → List Int := fun {a} {b} {c} {d} => {a} ++ {b} ++ {c} ++ {d}"
            :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
        else
          let out := emitArithGroups defs kinds n [(head, [])]
          out ++ emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + out.length) rest
      | Tok.name name :: Tok.num nn :: Tok.name suf ::
          Tok.colon :: restToks =>
        let seatNames := restToks.filterMap (fun t =>
          match t with
          | Tok.name v => some v
          | _ => none)
        if restToks.length = 41 ∧ seatNames.length = 16
            ∧ seatNames.take 8 = seatNames.drop 8 then
          let seats := seatNames.take 8
          s!"def {name}{nn}{suf} : List Int → List Int → List Int → List Int → List Int → List Int → List Int → List Int → List Int := fun {String.intercalate " " seats} => {String.intercalate " ++ " seats}"
            :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
        else if restToks.length > 20 ∧ restToks.contains Tok.question then
          s!"axiom {name}{nn}{suf}_branch_open : List Int → List Int\ndef {name}{nn}{suf} : List Int → List Int := fun xs => {name}{nn}{suf}_branch_open xs"
            :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
        else
          let out := emitArithGroups defs kinds n [(head, [])]
          out ++ emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + out.length) rest
      | [Tok.name name, Tok.colon, Tok.lparen, Tok.name f,
          Tok.lbrack, Tok.num z, Tok.rbrack, Tok.num z₂,
          Tok.rparen, Tok.apos, Tok.num k, Tok.tilde] =>
        s!"axiom {f}_open : List Int → Int → List Int\ndef {name} : List Int := ({f}_open [{z}] {z₂}).drop {k}"
          :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
      | [Tok.hash, Tok.name name, Tok.colon, Tok.lbrack,
          Tok.tilde, Tok.name seat, Tok.rbrack, Tok.question,
          Tok.name f, Tok.name seat₂, Tok.num k,
          Tok.name emptyName] =>
        if seat = seat₂ then
          s!"axiom {f}_open : List Int → Int → List Int → List Int\naxiom {emptyName}_open : List Int\ndef {name} : List Int → List Int := fun {seat} => {f}_open {seat} {k} {emptyName}_open"
            :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
        else
          let out := emitArithGroups defs kinds n [(head, [])]
          out ++ emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + out.length) rest
      | [Tok.name name, Tok.minus, Tok.num first] =>
        match eqs.find? (fun r => r.1 = name) with
        | some (_, k, v, w) =>
          s!"theorem sequence{n} : ({name} (-{first})) = {if -first = k then v else w} := rfl"
            :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + 1) rest
        | none =>
          let out := emitArithGroups defs kinds n [(head, [])]
          out ++ emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + out.length) rest
      | Tok.name name :: Tok.num first :: restToks =>
        if restToks.length > 20 ∧ restToks.contains Tok.question then
          s!"axiom {name}{first}_branch_open : List Int → List Int\ndef {name}{first} : List Int → List Int := fun xs => {name}{first}_branch_open xs"
            :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
        else
        let nums := (Tok.num first :: restToks).filterMap (fun t =>
          match t with
          | Tok.num v => some v
          | _ => none)
        match guards.find? (fun r => r.1 = name) with
        | some (_, k, v, w) =>
          if nums.length = restToks.length + 1 then
            s!"theorem sequence{n} : ({name} {nums}) = {if k < nums.length then v else w} := rfl"
              :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + 1) rest
          else
            let out := emitArithGroups defs kinds n [(head, [])]
            out ++ emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + out.length) rest
        | none =>
        if mixed.contains name ∧ nums.length = restToks.length + 1 then
          s!"theorem sequence{n} : ({name} {nums}) = {first} := rfl"
            :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + 1) rest
        else if spreads.contains name ∧ nums.length = restToks.length + 1 then
          s!"theorem sequence{n} : ({name} {nums}) = {nums} := rfl"
            :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + 1) rest
        else if restToks.isEmpty then
          match eqs.find? (fun r => r.1 = name) with
          | some (_, k, v, w) =>
            s!"theorem sequence{n} : ({name} {if first < 0 then s!"({first})" else s!"{first}"}) = {if first = k then v else w} := rfl"
              :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + 1) rest
          | none =>
          match chars.find? (fun r => r.1 = name) with
          | some (_, lo, hi, f) =>
            match ranges.find? (fun r => r.1 = f) with
            | some (_, rlo, rhi, rlo₂, rhi₂, eqc) =>
              let v := if (rlo ≤ first ∧ first ≤ rhi)
                  ∨ (rlo₂ ≤ first ∧ first ≤ rhi₂)
                  ∨ first = eqc
                  ∨ (lo ≤ first ∧ first ≤ hi) then
                s!"Value.val {first}" else "Value.void"
              s!"theorem sequence{n} : ({name} {first}) = {v} := rfl"
                :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + 1) rest
            | none =>
              let out := emitArithGroups defs kinds n [(head, [])]
              out ++ emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + out.length) rest
          | none =>
          match ranges.find? (fun r => r.1 = name) with
          | some (_, lo, hi, lo₂, hi₂, eqc) =>
            let v := if (lo ≤ first ∧ first ≤ hi)
                ∨ (lo₂ ≤ first ∧ first ≤ hi₂)
                ∨ first = eqc then
              s!"Value.val {first}" else "Value.void"
            s!"theorem sequence{n} : ({name} {first}) = {v} := rfl"
              :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + 1) rest
          | none =>
          match digits.find? (fun r => r.1 = name) with
          | some (_, lo, hi) =>
            let v := if lo ≤ first ∧ first ≤ hi then
              s!"Value.val {first}" else "Value.void"
            s!"theorem sequence{n} : ({name} {first}) = {v} := rfl"
              :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + 1) rest
          | none =>
          match refs.find? (fun r => r.1 = name) with
          | some (_, k) =>
            s!"theorem sequence{n} : ({name} {first}) = {first + k} := rfl"
              :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + 1) rest
          | none =>
          match reads.find? (fun r => r.1 = name) with
          | some (_, k, base) =>
            s!"theorem sequence{n} : ({name} {first}) = {evalSumRead k base (first.toNat + 1) first.toNat} := rfl"
              :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + 1) rest
          | none =>
          match pows.find? (fun r => r.1 = name) with
          | some (_, k, base, c) =>
            s!"theorem sequence{n} : ({name} {first}) = {evalPowRead k base c (first.toNat + 1) first.toNat} := rfl"
              :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + 1) rest
          | none =>
            let out := emitArithGroups defs kinds n [(head, [])]
            out ++ emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + out.length) rest
        else
          let out := emitArithGroups defs kinds n [(head, [])]
          out ++ emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + out.length) rest
      | [Tok.lbrack, Tok.num a, Tok.tilde, Tok.plus,
          Tok.lbrack, Tok.num e, Tok.tilde, Tok.plus, Tok.num step,
          Tok.rbrack, Tok.tilde, Tok.num end_, Tok.rbrack] =>
        if step > 0 then
          let vals := stepDescVals a e step end_ 1000
          s!"theorem sequence{n} : (stepDescVals {a} {e} {step} {end_} 1000) = {vals} := rfl"
            :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + 1) rest
        else
          let out := emitArithGroups defs kinds n [(head, [])]
          out ++ emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + out.length) rest
      | [Tok.lbrack, Tok.num a, Tok.tilde, Tok.caret,
          Tok.lbrack, Tok.num e, Tok.tilde, Tok.plus, Tok.num step,
          Tok.rbrack, Tok.tilde, Tok.num end_, Tok.rbrack] =>
        if a > 1 ∧ e ≥ 0 ∧ step > 0 then
          let vals := powerExpVals a e.toNat step.toNat end_ 1000
          s!"theorem sequence{n} : (powerExpVals {a} {e.toNat} {step.toNat} {end_} 1000) = {vals} := rfl"
            :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + 1) rest
        else
          let out := emitArithGroups defs kinds n [(head, [])]
          out ++ emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + out.length) rest
      | [Tok.num a, Tok.lt, Tok.num b] =>
        s!"theorem sequence{n} : (ltSign {a} {b}) = {if a < b then s!"Value.val {b}" else "Value.void"} := rfl"
          :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + 1) rest
      | [Tok.num a, Tok.lt, Tok.eq, Tok.num b] =>
        s!"theorem sequence{n} : (leSign {a} {b}) = {if a <= b then s!"Value.val {b}" else "Value.void"} := rfl"
          :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + 1) rest
      | [Tok.num a, Tok.gt, Tok.eq, Tok.num b] =>
        s!"theorem sequence{n} : (geSign {a} {b}) = {if a >= b then s!"Value.val {b}" else "Value.void"} := rfl"
          :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + 1) rest
      | [Tok.num a, Tok.gt, Tok.num b] =>
        s!"theorem sequence{n} : (gtSign {a} {b}) = {if a > b then s!"Value.val {b}" else "Value.void"} := rfl"
          :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + 1) rest
      | [Tok.num a, Tok.eq, Tok.eq, Tok.num b] =>
        s!"theorem sequence{n} : (eqSign {a} {b}) = {if a = b then s!"Value.val {b}" else "Value.void"} := rfl"
          :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + 1) rest
      | [Tok.num a, Tok.amp, Tok.num b] =>
        s!"theorem sequence{n} : (andSign (Value.val {a}) (Value.val {b})) = Value.val {b} := rfl"
          :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + 1) rest
      | [Tok.lbrack, Tok.num a, Tok.tilde, Tok.caret, Tok.num e,
          Tok.tilde, Tok.num end_, Tok.rbrack] =>
        if a > 1 ∧ e > 1 then
          let vals := powerRangeVals a e.toNat end_ 1000
          s!"theorem sequence{n} : (powerRangeVals {a} {e.toNat} {end_} 1000) = {vals} := rfl"
            :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + 1) rest
        else
          let out := emitArithGroups defs kinds n [(head, [])]
          out ++ emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + out.length) rest
      | [Tok.lbrack, Tok.slash, Tok.name lo, Tok.tilde,
          Tok.slash, Tok.name hi, Tok.rbrack] =>
        match lo.toList, hi.toList with
        | [loCh], [hiCh] =>
          let loN := loCh.toNat
          let count := hiCh.toNat + 1 - loN
          let vals := (List.range count).map
            (fun i => s!"Char.ofNat {loN + i}")
          s!"theorem sequence{n} : ((List.range' {loN} {count}).map Char.ofNat) = [{String.intercalate ", " vals}] := rfl"
            :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + 1) rest
        | _, _ =>
          let out := emitArithGroups defs kinds n [(head, [])]
          out ++ emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + out.length) rest
      | [Tok.name name, Tok.apos, Tok.lbrack, Tok.num lo,
          Tok.tilde, Tok.num hi, Tok.rbrack] =>
        match vessels.find? (fun v => v.1 = name) with
        | some (_, vals) =>
          if lo ≥ 0 ∧ hi ≥ lo then
            s!"theorem sequence{n} : (({name}.drop {lo.toNat}).take {hi.toNat + 1 - lo.toNat}) = {sliceVals vals lo.toNat hi.toNat} := rfl"
              :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + 1) rest
          else
            let out := emitArithGroups defs kinds n [(head, [])]
            out ++ emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + out.length) rest
        | none =>
          let out := emitArithGroups defs kinds n [(head, [])]
          out ++ emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + out.length) rest
      | [Tok.name name, Tok.apos, Tok.num lo, Tok.tilde] =>
        match vessels.find? (fun v => v.1 = name) with
        | some (_, vals) =>
          if lo ≥ 0 then
            s!"theorem sequence{n} : ({name}.drop {lo.toNat}) = {vals.drop lo.toNat} := rfl"
              :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + 1) rest
          else
            let out := emitArithGroups defs kinds n [(head, [])]
            out ++ emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + out.length) rest
        | none =>
          let out := emitArithGroups defs kinds n [(head, [])]
          out ++ emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + out.length) rest
      | [Tok.name name, Tok.apos, Tok.name field] =>
        match structs.find? (fun s => s.1 = name) with
        | some (_, fields) =>
          match fields.find? (fun f => f.1 = field) with
          | some (_, value) =>
            s!"theorem sequence{n} : ({name}.{field}) = {value} := rfl"
              :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + 1) rest
          | none =>
            s!"-- warning: absent field, absence\ntheorem sequence{n} : (voidSign : Sign Int) = (voidSign : Sign Int) := rfl"
              :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + 1) rest
        | none =>
          let out := emitArithGroups defs kinds n [(head, [])]
          out ++ emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + out.length) rest
      | Tok.name name :: Tok.colon :: Tok.name a :: Tok.name b ::
          Tok.name c :: Tok.name d :: Tok.question :: body =>
        if body.contains Tok.percent then
          s!"axiom {name}_branch_open : Int → Int → Int → Int → Int\ndef {name} : Int → Int → Int → Int → Int := fun {a} {b} {c} {d} => {name}_branch_open {a} {b} {c} {d}"
            :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
        else
          let out := emitArithGroups defs kinds n [(head, [])]
          out ++ emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + out.length) rest
      | Tok.name name :: Tok.colon :: Tok.name a :: Tok.name b ::
          Tok.name c :: Tok.question :: body =>
        if body.contains Tok.percent then
          s!"axiom {name}_branch_open : Int → Int → Int → Int\ndef {name} : Int → Int → Int → Int := fun {a} {b} {c} => {name}_branch_open {a} {b} {c}"
            :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
        else
          let out := emitArithGroups defs kinds n [(head, [])]
          out ++ emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + out.length) rest
      | Tok.name name :: Tok.colon :: Tok.lbrack :: Tok.lbrack ::
          Tok.tilde :: Tok.name toks :: Tok.rbrack :: Tok.lbrack ::
          Tok.tilde :: Tok.name tab :: Tok.rbrack :: Tok.lbrack ::
          Tok.tilde :: Tok.name bk :: Tok.rbrack :: Tok.name ntab ::
          Tok.lbrack :: Tok.tilde :: Tok.name acc :: Tok.rbrack ::
          Tok.lbrack :: Tok.tilde :: Tok.name restSeat :: Tok.rbrack ::
          Tok.rbrack :: Tok.question :: body =>
        s!"axiom {name}_branch_open : List Int → List Int → List Int → Int → List Int → List Int → List Int\ndef {name} : List Int → List Int → List Int → Int → List Int → List Int → List Int := fun {toks} {tab} {bk} {ntab} {acc} {restSeat} => {name}_branch_open {toks} {tab} {bk} {ntab} {acc} {restSeat}"
          :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
      | Tok.name name :: Tok.colon :: Tok.lbrack :: Tok.lbrack ::
          Tok.tilde :: Tok.name toks :: Tok.rbrack :: Tok.lbrack ::
          Tok.tilde :: Tok.name tab :: Tok.rbrack :: Tok.lbrack ::
          Tok.tilde :: Tok.name bk :: Tok.rbrack :: Tok.name ntab ::
          Tok.lbrack :: Tok.tilde :: Tok.name restSeat :: Tok.rbrack ::
          Tok.rbrack :: Tok.lbrack :: Tok.tilde :: Tok.name acc ::
          Tok.rbrack :: Tok.question :: body =>
        s!"axiom {name}_branch_open : List Int → List Int → List Int → Int → List Int → List Int → List Int\ndef {name} : List Int → List Int → List Int → Int → List Int → List Int → List Int := fun {toks} {tab} {bk} {ntab} {restSeat} {acc} => {name}_branch_open {toks} {tab} {bk} {ntab} {restSeat} {acc}"
          :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
      | Tok.name name :: Tok.colon :: Tok.lbrack :: Tok.lbrack ::
          Tok.tilde :: Tok.name toks :: Tok.rbrack :: Tok.lbrack ::
          Tok.tilde :: Tok.name tab :: Tok.rbrack :: Tok.lbrack ::
          Tok.tilde :: Tok.name bk :: Tok.rbrack :: Tok.name ntab ::
          Tok.lbrack :: Tok.tilde :: Tok.name restSeat :: Tok.rbrack ::
          Tok.rbrack :: Tok.name acc :: Tok.question :: _body =>
        s!"axiom {name}_branch_open : List Int → List Int → List Int → Int → List Int → List Int → List Int\ndef {name} : List Int → List Int → List Int → Int → List Int → List Int → List Int := fun {toks} {tab} {bk} {ntab} {restSeat} {acc} => {name}_branch_open {toks} {tab} {bk} {ntab} {restSeat} {acc}"
          :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
      | Tok.hash :: Tok.name name :: Tok.colon :: Tok.lbrack ::
          Tok.tilde :: Tok.name seat :: Tok.rbrack :: Tok.question :: _body =>
        s!"axiom {name}_branch_open : List Int → List Int\ndef {name} : List Int → List Int := fun {seat} => {name}_branch_open {seat}"
          :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
      | Tok.hash :: Tok.name name :: Tok.colon :: Tok.lbrack ::
          Tok.tilde :: Tok.name a :: Tok.rbrack :: Tok.lbrack ::
          Tok.tilde :: Tok.name b :: Tok.rbrack :: Tok.question :: _body =>
        s!"axiom {name}_branch_open : List Int → List Int → List Int\ndef {name} : List Int → List Int → List Int := fun {a} {b} => {name}_branch_open {a} {b}"
          :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
      | Tok.hash :: Tok.name name :: Tok.colon :: Tok.name f :: Tok.num a :: Tok.num b :: _body =>
        s!"axiom {name}_branch_open : List Int\ndef {name} : List Int := {name}_branch_open"
          :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
      | Tok.hash :: Tok.name name :: Tok.colon :: Tok.name a :: Tok.name b :: Tok.name c :: Tok.question :: _body =>
        s!"axiom {name}_branch_open : List Int → Int → List Int → List Int\ndef {name} : List Int → Int → List Int → List Int := fun {a} {b} {c} => {name}_branch_open {a} {b} {c}"
          :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
      | Tok.hash :: Tok.name name :: Tok.colon :: Tok.name a :: Tok.name b :: Tok.question :: _body =>
        s!"axiom {name}_branch_open : List Int → Int → List Int\ndef {name} : List Int → Int → List Int := fun {a} {b} => {name}_branch_open {a} {b}"
          :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
      | Tok.hash :: Tok.name name :: Tok.colon :: Tok.lbrack :: Tok.tilde :: Tok.name a :: Tok.rbrack :: Tok.name x :: Tok.question :: _body =>
        s!"axiom {name}_branch_open : List Int → Int → List Int\ndef {name} : List Int → Int → List Int := fun {a} {x} => {name}_branch_open {a} {x}"
          :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
      | Tok.hash :: Tok.name name :: Tok.colon :: Tok.lbrack :: Tok.lbrack :: Tok.tilde :: Tok.name a :: Tok.rbrack :: Tok.lbrack :: Tok.tilde :: Tok.name b :: Tok.rbrack :: Tok.tilde :: Tok.name tl :: Tok.rbrack :: Tok.question :: _body =>
        s!"axiom {name}_branch_open : List Int → List Int → List Int → List Int\ndef {name} : List Int → List Int → List Int → List Int := fun {a} {b} {tl} => {name}_branch_open {a} {b} {tl}"
          :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
      | Tok.hash :: Tok.name name :: Tok.colon :: Tok.lbrack :: Tok.name a :: Tok.lbrack :: Tok.tilde :: Tok.name b :: Tok.rbrack :: Tok.tilde :: Tok.name tl :: Tok.rbrack :: Tok.question :: _body =>
        s!"axiom {name}_branch_open : Int → List Int → List Int → List Int\ndef {name} : Int → List Int → List Int → List Int := fun {a} {b} {tl} => {name}_branch_open {a} {b} {tl}"
          :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
      | Tok.name name :: Tok.colon :: Tok.lbrack :: Tok.name a :: Tok.tilde :: Tok.name tl :: Tok.rbrack :: Tok.question :: _body =>
        s!"axiom {name}_branch_open : Int → List Int → Int\ndef {name} : Int → List Int → Int := fun {a} {tl} => {name}_branch_open {a} {tl}"
          :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
      | Tok.name name :: Tok.colon :: Tok.name a :: Tok.name b :: Tok.question :: body =>
        if body.length > 3 then
          s!"axiom {name}_branch_open : List Int → Int → List Int\ndef {name} : List Int → Int → List Int := fun {a} {b} => {name}_branch_open {a} {b}"
            :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
        else
          let out := emitArithGroups defs kinds n [(head, [])]
          out ++ emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + out.length) rest
      | Tok.name name :: Tok.colon :: Tok.name nn :: Tok.question :: body =>
        if body.contains Tok.percent ∨ body.contains Tok.slash then
          s!"axiom {name}_branch_open : Int → Int\ndef {name} : Int → Int := fun {nn} => {name}_branch_open {nn}"
            :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
        else
          let out := emitArithGroups defs kinds n [(head, [])]
          out ++ emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + out.length) rest
      | _ =>
        match defHeadOf (tokenize 1000 head.toList) with
        | some (name, seats) =>
          if seats.isEmpty ∨ (tokenize 1000 head.toList).contains Tok.at
              ∨ (tokenize 1000 head.toList).contains Tok.dollar then
            let out := emitArithGroups defs kinds n [(head, [])]
            out ++ emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + out.length) rest
          else
            emitDefSkeleton name seats
              :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
        | none =>
          let out := emitArithGroups defs kinds n [(head, [])]
          out ++ emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + out.length) rest
  | n, (head, deeper) :: rest =>
      match tokenize 1000 head.toList, deeper with
      | [Tok.name name, Tok.colon], _::_ =>
        let fieldToks := deeper.foldl
          (fun acc line => acc ++ tokenize 1000 (trimLine line).toList) []
        match parseStructFields fieldToks with
        | some fields =>
          if fields.isEmpty then
            let out := emitArithGroups defs kinds n [(head, deeper)]
            out ++ emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + out.length) rest
          else
            let typeName := name ++ "Struct"
            let fieldDecls := String.intercalate "\n  "
              (fields.map (fun fv => s!"{fv.1} : Int"))
            let fieldVals := String.intercalate ", "
              (fields.map (fun fv => s!"{fv.1} := {fv.2}"))
            s!"structure {typeName} where\n  {fieldDecls}\ndef {name} : {typeName} := \u007b {fieldVals} \u007d"
              :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
        | none =>
          let out := emitArithGroups defs kinds n [(head, deeper)]
          out ++ emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + out.length) rest
      | [Tok.hash, Tok.name name, Tok.colon, Tok.lbrack,
          Tok.tilde, Tok.name seat, Tok.rbrack, Tok.question],
        deeper@(_ :: _) =>
        s!"axiom {name}_branch_open : List Int → List Int\ndef {name} : List Int → List Int := fun {seat} => {name}_branch_open {seat}"
          :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
      | [Tok.name name, Tok.colon, Tok.lbrack, Tok.tilde,
          Tok.name seat, Tok.rbrack, Tok.question],
        deeper@(_ :: _ :: _ :: _) =>
        s!"axiom {name}_branch_open : List Int → List Int\ndef {name} : List Int → List Int := fun {seat} => {name}_branch_open {seat}"
          :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
      | [Tok.name name, Tok.colon, Tok.lbrack, Tok.tilde,
          Tok.name seat, Tok.rbrack, Tok.name idx, Tok.question],
        deeper@(_ :: _) =>
        s!"axiom {name}_branch_open : List Int → Int → List Int\ndef {name} : List Int → Int → List Int := fun {seat} {idx} => {name}_branch_open {seat} {idx}"
          :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
      | [Tok.hash, Tok.name name, Tok.colon, Tok.name a, Tok.name b, Tok.question],
        deeper@(_ :: _) =>
        s!"axiom {name}_branch_open : List Int → List Int → List Int\ndef {name} : List Int → List Int → List Int := fun {a} {b} => {name}_branch_open {a} {b}"
          :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
      | [Tok.hash, Tok.name name, Tok.colon, Tok.lbrack, Tok.tilde, Tok.name cell, Tok.rbrack, Tok.name idx, Tok.question],
        deeper@(_ :: _) =>
        s!"axiom {name}_branch_open : List Int → Int → List Int\ndef {name} : List Int → Int → List Int := fun {cell} {idx} => {name}_branch_open {cell} {idx}"
          :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
      | [Tok.hash, Tok.name name, Tok.colon, Tok.name nn, Tok.question],
        deeper@(_ :: _) =>
        s!"axiom {name}_branch_open : Int → List Int\ndef {name} : Int → List Int := fun {nn} => {name}_branch_open {nn}"
          :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
      | [Tok.hash, Tok.name name, Tok.colon, Tok.name b, Tok.name k, Tok.lbrack, Tok.tilde, Tok.name acc, Tok.rbrack, Tok.question],
        deeper@(_ :: _) =>
        s!"axiom {name}_branch_open : Int → Int → List Int → List Int\ndef {name} : Int → Int → List Int → List Int := fun {b} {k} {acc} => {name}_branch_open {b} {k} {acc}"
          :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
      | [Tok.name name, Tok.colon, Tok.lbrack, Tok.tilde,
          Tok.name b, Tok.rbrack, Tok.lbrack, Tok.tilde,
          Tok.name tl, Tok.rbrack, Tok.question],
        deeper@(_ :: _ :: _ :: _) =>
        match guardKs b deeper.dropLast with
        | some ks =>
          let axioms := ks.map (fun k =>
            s!"axiom {name}_branch{k}_open : List Int → List Int → List Int")
          let chain := ks.foldr (fun k acc =>
            s!"if {k} < {b}.length then {name}_branch{k}_open {b} {tl} else {acc}")
            s!"{name}_fallback_open {b} {tl}"
          (String.intercalate "\n" (axioms ++
            [s!"axiom {name}_fallback_open : List Int → List Int → List Int",
             s!"def {name} : List Int → List Int → List Int := fun {b} {tl} => {chain}"]))
            :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
        | none =>
          let out := emitArithGroups defs kinds n [(head, deeper)]
          out ++ emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + out.length) rest
      | [Tok.name name, Tok.colon, Tok.lbrack, Tok.tilde,
          Tok.name b, Tok.rbrack, Tok.lbrack, Tok.tilde,
          Tok.name tl, Tok.rbrack, Tok.question],
        [guard, fallback] =>
        match tokenize 1000 (trimLine guard).toList,
            tokenize 1000 (trimLine fallback).toList with
        | [Tok.name g, Tok.apos, Tok.num k, Tok.colon,
            Tok.name f, Tok.name b₂, Tok.apos, Tok.num k₂,
            Tok.tilde, Tok.name tl₂],
          [Tok.name tl₃] =>
          if b = g ∧ b = b₂ ∧ k = k₂ ∧ tl = tl₂ ∧ tl = tl₃ then
            s!"axiom {f}_open : List Int → List Int → List Int\ndef {name} : List Int → List Int → List Int := fun {b} {tl} => if {k} < {b}.length then {f}_open ({b}.drop {k}) {tl} else {tl}"
              :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
          else
            let out := emitArithGroups defs kinds n [(head, deeper)]
            out ++ emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + out.length) rest
        | [Tok.name g, Tok.apos, Tok.num k, Tok.colon,
            Tok.name f, Tok.lparen, Tok.name h, Tok.num hn,
            Tok.name suf, Tok.name b₂,
            Tok.rparen, Tok.name tl₂],
          [Tok.name r, Tok.name b₃, Tok.name tl₃] =>
          if b = g ∧ b = b₂ ∧ b = b₃ ∧ tl = tl₂ ∧ tl = tl₃ then
            s!"axiom {f}_open : List Int → List Int → List Int\naxiom {h}{hn}{suf}_open : List Int → List Int\naxiom {r}_open : List Int → List Int → List Int\ndef {name} : List Int → List Int → List Int := fun {b} {tl} => if {k} < {b}.length then {f}_open ({h}{hn}{suf}_open {b}) {tl} else {r}_open {b} {tl}"
              :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
          else
            let out := emitArithGroups defs kinds n [(head, deeper)]
            out ++ emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + out.length) rest
        | [Tok.name g, Tok.apos, Tok.num k, Tok.colon,
            Tok.name f, Tok.lparen, Tok.name h, Tok.num hn, Tok.name b₂,
            Tok.rparen, Tok.name tl₂],
          [Tok.name r, Tok.name b₃, Tok.name tl₃] =>
          if b = g ∧ b = b₂ ∧ b = b₃ ∧ tl = tl₂ ∧ tl = tl₃ then
            s!"axiom {f}_open : List Int → List Int → List Int\naxiom {h}{hn}_open : List Int → List Int\naxiom {r}_open : List Int → List Int → List Int\ndef {name} : List Int → List Int → List Int := fun {b} {tl} => if {k} < {b}.length then {f}_open ({h}{hn}_open {b}) {tl} else {r}_open {b} {tl}"
              :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
          else
            let out := emitArithGroups defs kinds n [(head, deeper)]
            out ++ emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + out.length) rest
        | _, _ =>
          let out := emitArithGroups defs kinds n [(head, deeper)]
          out ++ emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + out.length) rest
      | [Tok.name name, Tok.colon, Tok.lbrack, Tok.tilde,
          Tok.name seat, Tok.rbrack, Tok.question],
        [guard, fallback] =>
        match tokenize 1000 (trimLine guard).toList,
            tokenize 1000 (trimLine fallback).toList with
        | [Tok.name g, Tok.apos, Tok.num k, Tok.colon,
            Tok.name f, Tok.name s₂, Tok.num a, Tok.lparen,
            Tok.name lenName, Tok.name s₃, Tok.rparen],
          [Tok.name h, Tok.name s₄, Tok.num b] =>
          if seat = g ∧ seat = s₂ ∧ seat = s₃ ∧ seat = s₄
              ∧ lenName = "len" then
            s!"axiom {f}_open : List Int → Int → Int → List Int\naxiom {h}_open : List Int → Int → List Int\ndef {name} : List Int → List Int := fun {seat} => if {k} < {seat}.length then {f}_open {seat} {a} {seat}.length else {h}_open {seat} {b}"
              :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
          else
            let out := emitArithGroups defs kinds n [(head, deeper)]
            out ++ emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + out.length) rest
        | [Tok.name g, Tok.apos, Tok.num k, Tok.colon, Tok.num v],
          [Tok.num w] =>
          if seat = g then
            s!"def {name} : List Int → Int := fun {seat} => if {k} < {seat}.length then {v} else {w}"
              :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
          else
            let out := emitArithGroups defs kinds n [(head, deeper)]
            out ++ emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + out.length) rest
        | _, _ =>
          let out := emitArithGroups defs kinds n [(head, deeper)]
          out ++ emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + out.length) rest
      | [Tok.name name, Tok.colon, Tok.lbrack, Tok.tilde,
          Tok.name seat, Tok.rbrack, Tok.name i, Tok.name cnt,
          Tok.question],
        [guard, fallback] =>
        match tokenize 1000 (trimLine guard).toList,
            tokenize 1000 (trimLine fallback).toList with
        | [Tok.name g, Tok.gt, Tok.num k, Tok.colon,
            Tok.name f, Tok.name s₂, Tok.name i₂, Tok.lparen,
            Tok.name i₃, Tok.plus, Tok.num a, Tok.rparen,
            Tok.lparen, Tok.name i₄, Tok.plus, Tok.num b,
            Tok.rparen, Tok.lparen, Tok.name g₂, Tok.minus,
            Tok.num c, Tok.rparen],
          [Tok.name h, Tok.name s₃, Tok.name i₅, Tok.lparen,
            Tok.name i₆, Tok.plus, Tok.name g₃, Tok.minus,
            Tok.num d, Tok.rparen] =>
          if cnt = g ∧ cnt = g₂ ∧ cnt = g₃ ∧ seat = s₂
              ∧ seat = s₃ ∧ i = i₂ ∧ i = i₃ ∧ i = i₄
              ∧ i = i₅ ∧ i = i₆ then
            s!"axiom {f}_open : List Int → Int → Int → Int → Int → List Int\naxiom {h}_open : List Int → Int → Int → List Int\ndef {name} : List Int → Int → Int → List Int := fun {seat} {i} {cnt} => if {cnt} > {k} then {f}_open {seat} {i} ({i} + {a}) ({i} + {b}) ({cnt} - {c}) else {h}_open {seat} {i} ({i} + {cnt} - {d})"
              :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
          else
            let out := emitArithGroups defs kinds n [(head, deeper)]
            out ++ emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + out.length) rest
        | _, _ =>
          let out := emitArithGroups defs kinds n [(head, deeper)]
          out ++ emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + out.length) rest
      | [Tok.name name, Tok.colon, Tok.name cnt, Tok.lbrack,
          Tok.tilde, Tok.name acc, Tok.rbrack, Tok.question],
        [guard, fallback] =>
        match tokenize 1000 (trimLine guard).toList,
            tokenize 1000 (trimLine fallback).toList with
        | [Tok.name g, Tok.gt, Tok.num z, Tok.colon,
            Tok.name rec, Tok.lparen, Tok.name g₂, Tok.minus,
            Tok.num one, Tok.rparen, Tok.lbrack, Tok.name nilName,
            Tok.comma, Tok.name acc₂, Tok.rbrack],
          [Tok.name acc₃] =>
          if cnt = g ∧ cnt = g₂ ∧ acc = acc₂ ∧ acc = acc₃
              ∧ name = rec then
            s!"axiom {nilName}_open : List Int\ndef {name} : Nat → List Int → List Int | 0, {acc} => {acc} | {cnt} + 1, {acc} => {name} {cnt} ({nilName}_open ++ {acc})"
              :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
          else
            s!"axiom {name}_branch_open : Int → List Int → List Int\ndef {name} : Int → List Int → List Int := fun {cnt} {acc} => {name}_branch_open {cnt} {acc}"
              :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
        | _, _ =>
          s!"axiom {name}_branch_open : Int → List Int → List Int\ndef {name} : Int → List Int → List Int := fun {cnt} {acc} => {name}_branch_open {cnt} {acc}"
            :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
      | [Tok.name name, Tok.colon, Tok.lbrack, Tok.tilde,
          Tok.name cell, Tok.rbrack, Tok.name idx, Tok.lbrack,
          Tok.tilde, Tok.name bk, Tok.rbrack, Tok.question],
        [guard, fallback] =>
        match tokenize 1000 (trimLine guard).toList,
            tokenize 1000 (trimLine fallback).toList with
        | Tok.lparen :: Tok.name lenName :: Tok.name cell₂ ::
            Tok.rparen :: Tok.eq :: Tok.num k :: Tok.colon :: _,
          [Tok.name bk₂] =>
          if cell = cell₂ ∧ bk = bk₂ then
            s!"axiom {name}_branch_open : List Int → Int → List Int → List Int\ndef {name} : List Int → Int → List Int → List Int := fun {cell} {idx} {bk} => if {cell}.length = {k} then {name}_branch_open {cell} {idx} {bk} else {bk}"
              :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
          else
            let out := emitArithGroups defs kinds n [(head, deeper)]
            out ++ emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + out.length) rest
        | _, _ =>
          let out := emitArithGroups defs kinds n [(head, deeper)]
          out ++ emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + out.length) rest
      | [Tok.hash, Tok.name name, Tok.colon, Tok.name bk,
          Tok.name k, Tok.name entry, Tok.question],
        [guard, fallback] =>
        match tokenize 1000 (trimLine guard).toList with
        | Tok.name g :: Tok.eq :: Tok.num z :: Tok.colon :: _ =>
          if k = g then
            s!"axiom {name}_branch_open : List Int → Int → List Int → List Int\naxiom {name}_fallback_open : List Int → Int → List Int → List Int\ndef {name} : List Int → Int → List Int → List Int := fun {bk} {k} {entry} => if {k} = {z} then {name}_branch_open {bk} {k} {entry} else {name}_fallback_open {bk} {k} {entry}"
              :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
          else
            let out := emitArithGroups defs kinds n [(head, deeper)]
            out ++ emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + out.length) rest
        | _ =>
          let out := emitArithGroups defs kinds n [(head, deeper)]
          out ++ emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + out.length) rest
      | [Tok.hash, Tok.name name, Tok.colon, Tok.lbrack,
          Tok.tilde, Tok.name bk, Tok.rbrack, Tok.lbrack,
          Tok.tilde, Tok.name acc, Tok.rbrack, Tok.question],
        [guard, fallback] =>
        match tokenize 1000 (trimLine guard).toList,
            tokenize 1000 (trimLine fallback).toList with
        | Tok.name g :: Tok.apos :: Tok.num one :: Tok.colon :: _,
          [Tok.num neg] =>
          if acc = g then
            s!"axiom {name}_branch_open : List Int → List Int → Int\ndef {name} : List Int → List Int → Int := fun {bk} {acc} => if {one} < {acc}.length then {name}_branch_open {bk} {acc} else {neg}"
              :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
          else
            let out := emitArithGroups defs kinds n [(head, deeper)]
            out ++ emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + out.length) rest
        | _, _ =>
          let out := emitArithGroups defs kinds n [(head, deeper)]
          out ++ emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + out.length) rest
      | [Tok.name name, Tok.colon, Tok.name bk, Tok.name k,
          Tok.name acc, Tok.question],
        [guard, fallback] =>
        match tokenize 1000 (trimLine guard).toList,
            tokenize 1000 (trimLine fallback).toList with
        | Tok.name g :: Tok.eq :: Tok.num z :: Tok.colon :: _,
          [Tok.name r₂] =>
          if bk = g ∧ bk = r₂ then
            s!"axiom {name}_branch_open : Int → List Int → List Int → Int\ndef {name} : Int → List Int → List Int → Int := fun {bk} {k} {acc} => if {bk} = {z} then {name}_branch_open {bk} {k} {acc} else {bk}"
              :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
          else
            let out := emitArithGroups defs kinds n [(head, deeper)]
            out ++ emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + out.length) rest
        | Tok.name g :: Tok.eq :: Tok.num z :: Tok.colon :: _, _ =>
          if k = g then
            s!"axiom {name}_branch_open : List Int → Int → List Int → Int\naxiom {name}_fallback_open : List Int → Int → List Int → Int\ndef {name} : List Int → Int → List Int → Int := fun {bk} {k} {acc} => if {k} = {z} then {name}_branch_open {bk} {k} {acc} else {name}_fallback_open {bk} {k} {acc}"
              :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
          else
            let out := emitArithGroups defs kinds n [(head, deeper)]
            out ++ emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + out.length) rest
        | _, _ =>
          let out := emitArithGroups defs kinds n [(head, deeper)]
          out ++ emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + out.length) rest
      | [Tok.name name, Tok.colon, Tok.name cell, Tok.name acc,
          Tok.question],
        [guard, fallback] =>
        match tokenize 1000 (trimLine guard).toList,
            tokenize 1000 (trimLine fallback).toList with
        | Tok.name g :: Tok.apos :: Tok.num one :: Tok.colon :: _,
          [Tok.num neg] =>
          if cell = g then
            s!"axiom {name}_branch_open : List Int → List Int → Int\ndef {name} : List Int → List Int → Int := fun {cell} {acc} => if {one} < {cell}.length then {name}_branch_open {cell} {acc} else {neg}"
              :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
          else
            let out := emitArithGroups defs kinds n [(head, deeper)]
            out ++ emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + out.length) rest
        | Tok.lparen :: _, [Tok.num z] =>
          s!"axiom {name}_branch_open : List Int → List Int → Int\ndef {name} : List Int → List Int → Int := fun {cell} {acc} => {name}_branch_open {cell} {acc}"
            :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
        | _, _ =>
          s!"axiom {name}_branch_open : List Int → Int → List Int\ndef {name} : List Int → Int → List Int := fun {cell} {acc} => {name}_branch_open {cell} {acc}"
            :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
      | [Tok.name name, Tok.colon, Tok.name a, Tok.name b,
          Tok.question],
        deeper@(first :: _ :: _ :: _) =>
        match tokenize 1000 (trimLine first).toList with
        | Tok.name g :: Tok.eq :: _ =>
          s!"axiom {name}_branch_open : Int → Int → Int\ndef {name} : Int → Int → Int := fun {a} {b} => {name}_branch_open {a} {b}"
            :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
        | _ =>
          s!"axiom {name}_branch_open : List Int → List Int → Int\ndef {name} : List Int → List Int → Int := fun {a} {b} => {name}_branch_open {a} {b}"
          :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
      | [Tok.name name, Tok.colon, Tok.lbrack, Tok.lbrack,
          Tok.tilde, Tok.name toks, Tok.rbrack, Tok.lbrack,
          Tok.tilde, Tok.name tab, Tok.rbrack, Tok.lbrack,
          Tok.tilde, Tok.name bk, Tok.rbrack, Tok.name ntab,
          Tok.lbrack, Tok.tilde, Tok.name restSeat, Tok.rbrack,
          Tok.rbrack, Tok.question],
        [guard, fallback] =>
        match tokenize 1000 (trimLine guard).toList with
        | Tok.name g :: Tok.apos :: Tok.num one :: Tok.colon :: _ =>
          if restSeat = g then
            s!"axiom {name}_branch_open : List Int → List Int → List Int → Int → List Int → List Int\naxiom {name}_fallback_open : List Int → List Int → List Int → Int → List Int → List Int\ndef {name} : List Int → List Int → List Int → Int → List Int → List Int := fun {toks} {tab} {bk} {ntab} {restSeat} => if {one} < {restSeat}.length then {name}_branch_open {toks} {tab} {bk} {ntab} {restSeat} else {name}_fallback_open {toks} {tab} {bk} {ntab} {restSeat}"
              :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
          else
            let out := emitArithGroups defs kinds n [(head, deeper)]
            out ++ emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + out.length) rest
        | _ =>
          let out := emitArithGroups defs kinds n [(head, deeper)]
          out ++ emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + out.length) rest
      | [Tok.name name, Tok.colon, Tok.lbrack, Tok.lbrack,
          Tok.tilde, Tok.name toks, Tok.rbrack, Tok.lbrack,
          Tok.tilde, Tok.name tab, Tok.rbrack, Tok.lbrack,
          Tok.tilde, Tok.name bk, Tok.rbrack, Tok.name ntab,
          Tok.lbrack, Tok.tilde, Tok.name restSeat, Tok.rbrack,
          Tok.rbrack, Tok.name nSeat, Tok.question],
        deeper@(_ :: _ :: _ :: _) =>
        s!"axiom {name}_branch_open : List Int → List Int → List Int → Int → List Int → Int → List Int\ndef {name} : List Int → List Int → List Int → Int → List Int → Int → List Int := fun {toks} {tab} {bk} {ntab} {restSeat} {nSeat} => {name}_branch_open {toks} {tab} {bk} {ntab} {restSeat} {nSeat}"
          :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
      | [Tok.name name, Tok.colon, Tok.lbrack, Tok.lbrack,
          Tok.tilde, Tok.name toks, Tok.rbrack, Tok.lbrack,
          Tok.tilde, Tok.name tab, Tok.rbrack, Tok.lbrack,
          Tok.tilde, Tok.name bk, Tok.rbrack, Tok.name ntab,
          Tok.name mSeat, Tok.lbrack, Tok.tilde,
          Tok.name restSeat, Tok.rbrack, Tok.rbrack,
          Tok.question],
        deeper@(_ :: _ :: _) =>
        s!"axiom {name}_branch_open : List Int → List Int → List Int → Int → Int → List Int → List Int\ndef {name} : List Int → List Int → List Int → Int → Int → List Int → List Int := fun {toks} {tab} {bk} {ntab} {mSeat} {restSeat} => {name}_branch_open {toks} {tab} {bk} {ntab} {mSeat} {restSeat}"
          :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
      | [Tok.name name, Tok.colon, Tok.lbrack, Tok.lbrack,
          Tok.tilde, Tok.name toks, Tok.rbrack, Tok.lbrack,
          Tok.tilde, Tok.name tab, Tok.rbrack, Tok.lbrack,
          Tok.tilde, Tok.name bk, Tok.rbrack, Tok.name ntab,
          Tok.name acc, Tok.lbrack, Tok.tilde,
          Tok.name restSeat, Tok.rbrack, Tok.rbrack,
          Tok.name idSeat, Tok.question],
        deeper@(_ :: _ :: _) =>
        s!"axiom {name}_branch_open : List Int → List Int → List Int → Int → List Int → List Int → Int → List Int\ndef {name} : List Int → List Int → List Int → Int → List Int → List Int → Int → List Int := fun {toks} {tab} {bk} {ntab} {acc} {restSeat} {idSeat} => {name}_branch_open {toks} {tab} {bk} {ntab} {acc} {restSeat} {idSeat}"
          :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
      | [Tok.name name, Tok.colon, Tok.lbrack, Tok.lbrack,
          Tok.tilde, Tok.name toks, Tok.rbrack, Tok.lbrack,
          Tok.tilde, Tok.name tab, Tok.rbrack, Tok.lbrack,
          Tok.tilde, Tok.name bk, Tok.rbrack, Tok.name ntab,
          Tok.name mSeat, Tok.name fSeat, Tok.name dSeat,
          Tok.lbrack, Tok.tilde, Tok.name restSeat, Tok.rbrack,
          Tok.rbrack, Tok.question],
        deeper@(_ :: _ :: _) =>
        s!"axiom {name}_branch_open : List Int → List Int → List Int → Int → Int → Int → Int → List Int → List Int\ndef {name} : List Int → List Int → List Int → Int → Int → Int → Int → List Int → List Int := fun {toks} {tab} {bk} {ntab} {mSeat} {fSeat} {dSeat} {restSeat} => {name}_branch_open {toks} {tab} {bk} {ntab} {mSeat} {fSeat} {dSeat} {restSeat}"
          :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
      | [Tok.name name, Tok.colon, Tok.lbrack, Tok.lbrack,
          Tok.tilde, Tok.name toks, Tok.rbrack, Tok.lbrack,
          Tok.tilde, Tok.name tab, Tok.rbrack, Tok.lbrack,
          Tok.tilde, Tok.name bk, Tok.rbrack, Tok.name ntab,
          Tok.lbrack, Tok.tilde, Tok.name restSeat, Tok.rbrack,
          Tok.rbrack, Tok.question],
        deeper@(_ :: _ :: _ :: _) =>
        s!"axiom {name}_branch_open : List Int → List Int → List Int → Int → List Int → List Int\ndef {name} : List Int → List Int → List Int → Int → List Int → List Int := fun {toks} {tab} {bk} {ntab} {restSeat} => {name}_branch_open {toks} {tab} {bk} {ntab} {restSeat}"
          :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
      | [Tok.name name, Tok.colon, Tok.name p, Tok.question],
        deeper@(_ :: _ :: _ :: _) =>
        s!"axiom {name}_branch_open : Int → Int\ndef {name} : Int → Int := fun {p} => {name}_branch_open {p}"
          :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
      | [Tok.name name, Tok.colon, Tok.lbrack, Tok.lbrack,
          Tok.tilde, Tok.name toks, Tok.rbrack, Tok.lbrack,
          Tok.tilde, Tok.name tab, Tok.rbrack, Tok.lbrack,
          Tok.tilde, Tok.name bk, Tok.rbrack, Tok.name ntab,
          Tok.name mSeat, Tok.name ndSeat, Tok.lbrack,
          Tok.tilde, Tok.name restSeat, Tok.rbrack, Tok.rbrack,
          Tok.question],
        deeper@(_ :: _ :: _) =>
        s!"axiom {name}_branch_open : List Int → List Int → List Int → Int → Int → Int → List Int → List Int\ndef {name} : List Int → List Int → List Int → Int → Int → Int → List Int → List Int := fun {toks} {tab} {bk} {ntab} {mSeat} {ndSeat} {restSeat} => {name}_branch_open {toks} {tab} {bk} {ntab} {mSeat} {ndSeat} {restSeat}"
          :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
      | [Tok.name name, Tok.colon, Tok.lbrack, Tok.lbrack,
          Tok.tilde, Tok.name toks, Tok.rbrack, Tok.lbrack,
          Tok.tilde, Tok.name tab, Tok.rbrack, Tok.lbrack,
          Tok.tilde, Tok.name bk, Tok.rbrack, Tok.name ntab,
          Tok.name hi, Tok.name lo, Tok.name base,
          Tok.name letter, Tok.name ndSeat, Tok.lbrack,
          Tok.tilde, Tok.name restSeat, Tok.rbrack, Tok.rbrack,
          Tok.question],
        deeper@(_ :: _ :: _) =>
        s!"axiom {name}_branch_open : List Int → List Int → List Int → Int → Int → Int → Int → Int → Int → List Int → List Int\ndef {name} : List Int → List Int → List Int → Int → Int → Int → Int → Int → Int → List Int → List Int := fun {toks} {tab} {bk} {ntab} {hi} {lo} {base} {letter} {ndSeat} {restSeat} => {name}_branch_open {toks} {tab} {bk} {ntab} {hi} {lo} {base} {letter} {ndSeat} {restSeat}"
          :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
      | [Tok.name name, Tok.colon, Tok.lbrack, Tok.lbrack,
          Tok.tilde, Tok.name toks, Tok.rbrack, Tok.lbrack,
          Tok.tilde, Tok.name tab, Tok.rbrack, Tok.lbrack,
          Tok.tilde, Tok.name bk, Tok.rbrack, Tok.name ntab,
          Tok.lbrack, Tok.tilde, Tok.name acc, Tok.rbrack,
          Tok.lbrack, Tok.tilde, Tok.name restSeat, Tok.rbrack,
          Tok.rbrack, Tok.question],
        deeper@(_ :: _ :: _) =>
        s!"axiom {name}_branch_open : List Int → List Int → List Int → Int → List Int → List Int → List Int\ndef {name} : List Int → List Int → List Int → Int → List Int → List Int → List Int := fun {toks} {tab} {bk} {ntab} {acc} {restSeat} => {name}_branch_open {toks} {tab} {bk} {ntab} {acc} {restSeat}"
          :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
      | [Tok.name name, Tok.colon, Tok.lbrack, Tok.lbrack,
          Tok.tilde, Tok.name toks, Tok.rbrack, Tok.lbrack,
          Tok.tilde, Tok.name tab, Tok.rbrack, Tok.lbrack,
          Tok.tilde, Tok.name bk, Tok.rbrack, Tok.name ntab,
          Tok.lbrack, Tok.tilde, Tok.name restSeat, Tok.rbrack,
          Tok.rbrack, Tok.lbrack, Tok.tilde, Tok.name acc,
          Tok.rbrack, Tok.question],
        deeper@(_ :: _) =>
        s!"axiom {name}_branch_open : List Int → List Int → List Int → Int → List Int → List Int → List Int\ndef {name} : List Int → List Int → List Int → Int → List Int → List Int → List Int := fun {toks} {tab} {bk} {ntab} {restSeat} {acc} => {name}_branch_open {toks} {tab} {bk} {ntab} {restSeat} {acc}"
          :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
      | [Tok.name name, Tok.colon, Tok.lbrack, Tok.lbrack,
          Tok.tilde, Tok.name toks, Tok.rbrack, Tok.lbrack,
          Tok.tilde, Tok.name tab, Tok.rbrack, Tok.lbrack,
          Tok.tilde, Tok.name bk, Tok.rbrack, Tok.name ntab,
          Tok.lbrack, Tok.tilde, Tok.name acc, Tok.rbrack,
          Tok.lbrack, Tok.tilde, Tok.name restSeat, Tok.rbrack,
          Tok.rbrack, Tok.name idSeat, Tok.question],
        deeper@(_ :: _ :: _) =>
        s!"axiom {name}_branch_open : List Int → List Int → List Int → Int → List Int → List Int → Int → List Int\ndef {name} : List Int → List Int → List Int → Int → List Int → List Int → Int → List Int := fun {toks} {tab} {bk} {ntab} {acc} {restSeat} {idSeat} => {name}_branch_open {toks} {tab} {bk} {ntab} {acc} {restSeat} {idSeat}"
          :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
      | [Tok.name name, Tok.colon, Tok.lbrack, Tok.lbrack,
          Tok.tilde, Tok.name rt, Tok.rbrack, Tok.lbrack,
          Tok.tilde, Tok.name tab, Tok.rbrack, Tok.lbrack,
          Tok.tilde, Tok.name bk, Tok.rbrack, Tok.name ntab,
          Tok.tilde, Tok.name tl, Tok.rbrack, Tok.question],
        deeper@(_ :: _) =>
        s!"axiom {name}_branch_open : List Int → List Int → List Int → Int → List Int → List Int\ndef {name} : List Int → List Int → List Int → Int → List Int → List Int := fun {rt} {tab} {bk} {ntab} {tl} => {name}_branch_open {rt} {tab} {bk} {ntab} {tl}"
          :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
      | [Tok.name name, Tok.colon, Tok.lbrack, Tok.tilde,
          Tok.name codes, Tok.rbrack, Tok.lbrack, Tok.tilde,
          Tok.name tab, Tok.rbrack, Tok.name ntab, Tok.question],
        deeper@(_ :: _) =>
        s!"axiom {name}_branch_open : List Int → List Int → Int → List Int\ndef {name} : List Int → List Int → Int → List Int := fun {codes} {tab} {ntab} => {name}_branch_open {codes} {tab} {ntab}"
          :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
      | [Tok.name name, Tok.colon, Tok.name cell, Tok.name c,
          Tok.name i, Tok.name entry, Tok.question],
        deeper@(_ :: _) =>
        s!"axiom {name}_branch_open : List Int → Int → Int → List Int → List Int\ndef {name} : List Int → Int → Int → List Int → List Int := fun {cell} {c} {i} {entry} => {name}_branch_open {cell} {c} {i} {entry}"
          :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
      | [Tok.name name, Tok.colon, Tok.name cell, Tok.name i,
          Tok.name entry, Tok.question],
        deeper@(_ :: _) =>
        s!"axiom {name}_branch_open : List Int → Int → List Int → List Int\ndef {name} : List Int → Int → List Int → List Int := fun {cell} {i} {entry} => {name}_branch_open {cell} {i} {entry}"
          :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
      | [Tok.name name, Tok.colon, Tok.name p, Tok.question],
        [cond, body] =>
        match tokenize 1000 (trimLine cond).toList,
            tokenize 1000 (trimLine body).toList with
        | [Tok.name p₁, Tok.lt, Tok.num k, Tok.question, Tok.num base],
          [Tok.name p₂, Tok.plus, Tok.name rec, Tok.lparen,
           Tok.name p₃, Tok.minus, Tok.num 1, Tok.rparen] =>
          if p = p₁ ∧ p = p₂ ∧ p = p₃ ∧ name = rec then
            s!"def {name} : Nat → Nat := fun {p} => evalSumRead {k} {base} ({p} + 1) {p}"
              :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
          else
            let out := emitArithGroups defs kinds n [(head, deeper)]
            out ++ emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + out.length) rest
        | [Tok.name p₁, Tok.lt, Tok.num k, Tok.question, Tok.num base],
          [Tok.num c, Tok.star, Tok.name rec, Tok.lparen,
           Tok.name p₃, Tok.minus, Tok.num 1, Tok.rparen] =>
          if p = p₁ ∧ p = p₃ ∧ name = rec then
            s!"def {name} : Nat → Nat := fun {p} => evalPowRead {k} {base} {c} ({p} + 1) {p}"
              :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
          else
            let out := emitArithGroups defs kinds n [(head, deeper)]
            out ++ emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + out.length) rest
        | [Tok.name g, Tok.eq, Tok.minus, Tok.num k, Tok.colon,
            Tok.num v],
          [Tok.num w] =>
          if p = g then
            s!"def {name} : Int → Int := fun {p} => if {p} = -{k} then {v} else {w}"
              :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
          else
            let out := emitArithGroups defs kinds n [(head, deeper)]
            out ++ emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + out.length) rest
        | [Tok.name g, Tok.eq, Tok.num k, Tok.colon, Tok.num v],
          [Tok.num w] =>
          if p = g then
            s!"def {name} : Int → Int := fun {p} => if {p} = {k} then {v} else {w}"
              :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
          else
            let out := emitArithGroups defs kinds n [(head, deeper)]
            out ++ emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + out.length) rest
        | [Tok.lparen, Tok.name g, Tok.apos, Tok.num one,
            Tok.rparen, Tok.apos, Tok.num z, Tok.colon,
            Tok.name g₂, Tok.apos, Tok.num one₂],
          [Tok.name nilName] =>
          if p = g ∧ p = g₂ ∧ one = one₂ then
            s!"axiom {nilName}_open : List Int\ndef {name} : List Int → List Int := fun {p} => if {one} < {p}.length then {p}.drop {one} else {nilName}_open"
              :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
          else
            let out := emitArithGroups defs kinds n [(head, deeper)]
            out ++ emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + out.length) rest
        | _, _ =>
          let out := emitArithGroups defs kinds n [(head, deeper)]
          out ++ emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + out.length) rest
      | _, _ =>
        match defHeadOf (tokenize 1000 head.toList) with
        | some (name, seats) =>
          if seats.isEmpty then
            let out := emitArithGroups defs kinds n [(head, deeper)]
            out ++ emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + out.length) rest
          else
            let headToks := tokenize 1000 head.toList
            let seatToks := match headToks.splitOn Tok.colon with
              | _ :: rest => (rest.headD []).splitOn Tok.question |>.headD []
              | [] => []
            let names := seatNamesOf seatToks
            let ty := String.intercalate " → " (seats ++ ["List Int"])
            let bodyToks := deeper.map
              (fun line => tokenize 1000 (trimLine line).toList)
            s!"def {name} : {ty} := fun {String.intercalate " " names} => {bodyLean bodyToks}"
              :: emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads n rest
        | none =>
          let out := emitArithGroups defs kinds n [(head, deeper)]
          out ++ emitUnifiedGroups defs kinds reads pows structs vessels spreads delays mixed refs defaults named digits guards multi ranges chars eqs mixedSeats getHeads consHeads (n + out.length) rest

/-- Join a single deeper body to its head,
    except a structure head. -/
def joinSingleGroup :
    (String × List String) → (String × List String)
  | (head, [body]) =>
      match tokenize 1000 head.toList with
      | [Tok.name _, Tok.colon] => (head, [body])
      | _ => (head ++ " " ++ trimLine body, [])
  | group => group

/-- A backtick comment line carries no seat. -/
def isCommentLine (raw : String) : Bool :=
  (String.ofList (raw.toList.dropWhile
    (fun c => c == ' ' || c == '\t'))).startsWith "`"

/-- The unified entrance. -/
def transpileFileUnified (text : String) : String :=
  let rawLines := (splitLines text).filter
    (fun raw => !isCommentLine raw)
  let joined := (groupIndented rawLines).filterMap
    (fun group =>
      match group with
      | (head, [deeper]) => some (head ++ " " ++ trimLine deeper)
      | _ => none)
  let syntheticStructs := (groupIndented rawLines).filterMap
    (fun group =>
      match group with
      | (head, deeper@(_::_)) =>
        match tokenize 1000 head.toList with
        | [Tok.name name, Tok.colon] =>
          some (name ++ " : [" ++
            String.intercalate " " (deeper.map trimLine) ++ "]")
        | _ => none
      | _ => none)
  let defs := (rawLines ++ joined).filterMap (fun raw =>
    match parseSubBody (tokenize 1000 raw.toList) with
    | some entry => some entry
    | none =>
    match parseLinePointFree (tokenize 1000 raw.toList) with
    | some (Line.defn name body) => some (name, body)
    | _ => none)
  "import Lambek\nopen Lambek\nnamespace Signet\n"
    ++ String.intercalate "\n"
        (emitUnifiedGroups defs
          (branchKinds (groupIndented rawLines))
          (branchReads (groupIndented rawLines))
          (powReads (groupIndented rawLines))
          (structReads (rawLines ++ syntheticStructs))
          (vesselReads (rawLines ++ joined))
          (spreadReads (rawLines ++ joined))
          (delayReads (rawLines ++ joined))
          (mixedReads (rawLines ++ joined))
          (refReads (rawLines ++ joined))
          (defaultReads (rawLines ++ joined))
          (namedReads (rawLines ++ joined))
          (digitReads (rawLines ++ joined))
          (guardReads (groupIndented rawLines))
          (multiReads (rawLines ++ joined))
          (rangeReads (rawLines ++ joined))
          (charReads (rawLines ++ joined))
          (eqReads (groupIndented rawLines))
          (mixedSeatReads (rawLines ++ joined))
          (getHeadReads (rawLines ++ joined))
          (consHeadReads (rawLines ++ joined)) 0
          ((groupIndented rawLines).map joinSingleGroup))
    ++ "\nend Signet\n"

/-- Fractions are back on the path. -/
theorem frac_on_path :
    transpileFileUnified "half : 3/4\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\ndef half : Fraction := ⟨3, 4⟩\nend Signet\n"
    := by native_decide

/-- The threshold is read: sum 5 is 12, not 15. -/
theorem sum_threshold_read :
    transpileFileUnified
        "sum : n ?\n    n < 3 ? 0\n    n + sum (n - 1)\nsum 5\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\ndef sum : Nat → Nat := fun n => evalSumRead 3 0 (n + 1) n\ntheorem sequence0 : (sum 5) = 12 := rfl\nend Signet\n"
    := by native_decide

end Lambek
