import Lambek.Lean2Sign.SecondSlice

-- Lean2Sign, third slice (2026-12-21)
-- Void: `!_` comes back. Measured emit shapes:
--   * `!_` alone emits `theorem sequence0 :
--     voidSign = voidSign := rfl` -- the sequent
--     value is the expression itself, unevaluated.
--   * `7 + !_` emits `(7 + voidSign) =
--     (7 + voidSign)`: the survival value 7 is
--     not computed on this path. The reader must
--     not invent it either; it restores `7 + !_`
--     and lets re-emission say the same.
--   * A body can carry void: `f : x ? x + !_`
--     emits `(fun x => (x + voidSign))`. But
--     applying it, `f 7`, collapses the whole
--     sequent to `(voidSign : Sign Int)` -- the
--     call is lost on the emit side. That is a
--     finding for the emit path, recorded here;
--     this reader reads the typed void back as
--     `!_` and does not pretend the call was
--     there.
--   * A bare name emits applied to voidSign:
--     `half` and `half !_` both emit
--     `(half voidSign)`, and an unknown `foo`
--     emits the same shape. The canonical way
--     back keeps the seat explicit: `half !_`.
--     Many-to-one again, resolved toward the
--     writing that shows the seat.
--   * `[+ 2,] !_ 7` emits `List.map (fun x =>
--     x + 2) [7] = [9]`: the void seat dropped
--     before emit and the value computed. Reading
--     `List.map` back is a later slice.
--
-- Sequent values, generally: the right side is
-- either a numeral (evaluated) or the left side
-- itself (unevaluated). Anything else is refused
-- by name, because dropping a different right
-- side would be a silent wrong answer.
namespace Lambek
namespace Lean2Sign

/-- Collapse the typed void `(voidSign : Sign Int)`
    to the plain atom before parsing. -/
def collapseTypedVoid : List String → List String
  | "(" :: "voidSign" :: ":" :: "Sign" :: "Int" :: ")" :: rest =>
      "voidSign" :: collapseTypedVoid rest
  | t :: rest => t :: collapseTypedVoid rest
  | [] => []

/-- Print with void: `voidSign` is `!_`. -/
def printExprV : LExpr → String
  | .num n => s!"{n}"
  | .var "voidSign" => "!_"
  | .var x => x
  | .bin op a b => s!"{printOperandV a} {op} {printOperandV b}"
  | .app f a => s!"{printHeadV f} {printOperandV a}"
where
  printOperandV : LExpr → String
    | .num n => s!"{n}"
    | .var "voidSign" => "!_"
    | .var x => x
    | e => s!"({printExprV e})"
  printHeadV : LExpr → String
    | .app f a => s!"{printHeadV f} {printOperandV a}"
    | e => printOperandV e

/-- Read one line, with void. Fraction definitions
    delegate to the second slice, headers and the
    rest to the first. -/
def readLineVoid (line : String) :
    Except String (Option String) :=
  let toks := collapseTypedVoid (tokenize 10000 line.toList)
  match toks with
  | "def" :: name :: ":" :: rest =>
      if rest.head? == some "Fraction" then readLineFrac line
      else
        let typeToks := rest.takeWhile (· != ":=")
        let bodyToks := (rest.dropWhile (· != ":=")).drop 1
        match arrowCount typeToks, parseBody 1000 bodyToks with
        | some arrows, some (seats, body, []) =>
            if seats.isEmpty then
              .error s!"lean2sign: value definition not yet: {line}"
            else if seats.length != arrows then
              .error s!"lean2sign: seats do not match type: {line}"
            else
              .ok (some s!"{name} : {String.intercalate " " seats} ? {printExprV body}")
        | _, _ => .error s!"lean2sign: unreadable definition: {line}"
  | "theorem" :: _name :: ":" :: rest =>
      let lhsToks := rest.takeWhile (· != "=")
      let rhsToks := ((rest.dropWhile (· != "=")).drop 1)
      match rhsToks.reverse with
      | "rfl" :: ":=" :: rhsRev =>
          match parseExpr 1000 lhsToks,
              parseExpr 1000 rhsRev.reverse with
          | some (lhs, []), some (rhs, []) =>
              match rhs with
              | .num _ => .ok (some (printExprV lhs))
              | _ =>
                  if rhs == lhs then .ok (some (printExprV lhs))
                  else .error
                    s!"lean2sign: sequent value is neither numeral nor itself: {line}"
          | _, _ => .error s!"lean2sign: unreadable sequent: {line}"
      | _ => .error s!"lean2sign: unreadable sequent: {line}"
  | _ => readLineFrac line

/-- The reader with void. -/
def lean2signVoid (text : String) : Except String String :=
  (text.splitOn "\n").foldlM
    (fun acc line =>
      (readLineVoid line).map (fun
        | some s => acc ++ s ++ "\n"
        | none => acc))
    ""

/-- Void alone comes back. -/
theorem void_returns :
    lean2signVoid (transpileFileEntrance "!_\n")
      = .ok "!_\n"
    := by native_decide

/-- Survival is not invented: `7 + !_` restores
    as written, value uncomputed both ways. -/
theorem void_survival_not_invented :
    lean2signVoid (transpileFileEntrance "7 + !_\n")
      = .ok "7 + !_\n"
    := by native_decide

theorem roundtrip_void_arith :
    (lean2signVoid (transpileFileEntrance "7 + !_\n")).map
        transpileFileEntrance
      = .ok (transpileFileEntrance "7 + !_\n")
    := by native_decide

/-- A body carrying void reads back. -/
theorem void_in_body :
    lean2signVoid (transpileFileEntrance "f : x ? x + !_\n")
      = .ok "f : x ? x + !_\n"
    := by native_decide

/-- The bare-name seat stays explicit. -/
theorem void_seat_explicit :
    lean2signVoid
        (transpileFileEntrance "half : 3/4\nhalf\n")
      = .ok "half : 3/4\nhalf !_\n"
    := by native_decide

theorem roundtrip_void_seat :
    (lean2signVoid
        (transpileFileEntrance "half : 3/4\nhalf\n")).map
        transpileFileEntrance
      = .ok (transpileFileEntrance "half : 3/4\nhalf\n")
    := by native_decide

/-- The typed void reads back as `!_`. The call
    that collapsed into it on the emit side is
    not invented back. -/
theorem typed_void_reads :
    lean2signVoid
        "import Lambek\nopen Lambek\nnamespace Signet\ntheorem sequence0 : (voidSign : Sign Int) = (voidSign : Sign Int) := rfl\nend Signet\n"
      = .ok "!_\n"
    := by native_decide

/-- A numeral right side reads as the evaluated
    claim it is; re-emission recomputes it, so a
    wrong numeral fails the round trip, not this
    reader. -/
theorem sequent_numeral_value_reads :
    lean2signVoid
        "theorem sequence0 : (7 + voidSign) = 8 := rfl\n"
      = .ok "7 + !_\n"
    := by native_decide

theorem sequent_mismatch_refused :
    lean2signVoid
        "theorem sequence0 : (7 + voidSign) = (8 + voidSign) := rfl\n"
      = .error "lean2sign: sequent value is neither numeral nor itself: theorem sequence0 : (7 + voidSign) = (8 + voidSign) := rfl"
    := by native_decide

/-- Earlier slices still read through. -/
theorem void_entrance_keeps_earlier :
    lean2signVoid (transpileFileEntrance
        "dot : x y ? x * y\ndot 2 3\nhalf : 3/4\n")
      = .ok "dot : x y ? x * y\ndot 2 3\nhalf : 3/4\n"
    := by native_decide

end Lean2Sign
end Lambek
