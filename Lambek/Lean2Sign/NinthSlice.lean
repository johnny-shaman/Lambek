import Lambek.Lean2Sign.EighthSlice

-- Lean2Sign, ninth slice (2026-12-21)
-- Ranges: the tilde comes back. Measured:
--   * `[1 ~ 4]` emits `(List.range' 1 4) =
--     [1, 2, 3, 4]` and `[0 ~ 10]` emits
--     `(List.range' 0 11)`. The second argument
--     is a length, not the end: the end seat is
--     start + length - 1 on the way back.
--   * `[4 ~ 1]` and `[4 ~ 3]` both emit
--     `(List.range' 4 0) = []`. Every end below
--     the start collapses to length zero, so
--     the canonical writing back is `[4 ~ 3]`,
--     the nearest empty range. The original end
--     is not invented back.
--   * The family `[1 ~+ 2 ~ 7]` emits
--     `(rangeFamilyVals "~+" 1 2 7) = [1, 3, 5,
--     7]`: the operator travels as a string,
--     then start, step, end. `~-` and `~*` read
--     the same way.
--   * A range definition `xs : [1 ~ 4]` does
--     not read on the Sign side yet.
namespace Lambek
namespace Lean2Sign

/-- The right side of a range sequent: a list
    literal, or the left side itself. -/
def rangeRhsOk (lhs rhs : List String) : Bool :=
  match parseNumList rhs with
  | some (_, [":=", "rfl"]) => true
  | _ => rhs == lhs ++ [":=", "rfl"]

/-- Read a range theorem line back to the
    tilde. -/
def readRangeLine (pending : Option (String × List String))
    (line : String) (toks : List String) :
    Except String (Option String × Option (String × List String)) :=
  match pending, toks with
  | none, "theorem" :: _name :: ":" :: "(" :: "List" :: "." ::
      "range'" :: a :: len :: ")" :: "=" :: rhs =>
      if isNumTok a && isNumTok len &&
          rangeRhsOk
            ("(" :: "List" :: "." :: "range'" :: a :: len :: ")" :: [])
            rhs then
        .ok (some s!"[{a} ~ {a.toInt! + len.toInt! - 1}]", none)
      else
        .error s!"lean2sign: unreadable range: {line}"
  | none, "theorem" :: _name :: ":" :: "(" :: "rangeFamilyVals" ::
      "\"" :: "~" :: op :: "\"" :: a :: step :: end_ :: ")" ::
      "=" :: rhs =>
      if (op == "+" || op == "-" || op == "*" || op == "/") &&
          isNumTok a && isNumTok step && isNumTok end_ &&
          rangeRhsOk
            ("(" :: "rangeFamilyVals" :: "\"" :: "~" :: op ::
              "\"" :: a :: step :: end_ :: ")" :: [])
            rhs then
        .ok (some s!"[{a} ~{op} {step} ~ {end_}]", none)
      else
        .error s!"lean2sign: unreadable range family: {line}"
  | none, "theorem" :: _name :: ":" :: "(" :: "powerRangeVals" ::
      a :: step :: end_ :: _fuel :: ")" :: "=" :: rhs =>
      -- Power range (Lambek's hundred-and-
      -- thirty-eighth slice).
      if isNumTok a && isNumTok step && isNumTok end_ &&
          rhs.head? == some "[" then
        .ok (some s!"[{a} ~^ {step} ~ {end_}]", none)
      else
        .error s!"lean2sign: unreadable power range: {line}"
  | none, "theorem" :: _name :: ":" :: "(" :: "(" :: "List" :: "." ::
      "range'" :: a :: len :: ")" :: "." :: "map" :: "Char" :: "." ::
      "ofNat" :: ")" :: "=" :: rhs =>
      -- Character range, Char the whole way.
      if isNumTok a && isNumTok len && rhs.head? == some "[" then
        .ok (some s!"[/{Char.ofNat a.toNat!} ~ /{Char.ofNat (a.toNat! + len.toNat! - 1)}]",
          none)
      else
        .error s!"lean2sign: unreadable char range: {line}"
  | none, "theorem" :: _name :: ":" :: "(" :: "powerExpVals" ::
      a :: start :: step :: end_ :: _fuel :: ")" :: "=" :: rhs =>
      -- Exponent descriptor (Lambek's hundred-
      -- and-forty-first slice): the exponent
      -- seat is itself a range.
      if isNumTok a && isNumTok start && isNumTok step &&
          isNumTok end_ && rhs.head? == some "[" then
        .ok (some s!"[{a} ~^ [{start} ~+ {step}] ~ {end_}]", none)
      else
        .error s!"lean2sign: unreadable exponent descriptor: {line}"
  | none, "theorem" :: _name :: ":" :: "(" :: "stepDescVals" ::
      a :: start :: step :: end_ :: _fuel :: ")" :: "=" :: rhs =>
      -- Step descriptor (Lambek's hundred-and-
      -- forty-fourth slice): the step itself is
      -- a descriptor.
      if isNumTok a && isNumTok start && isNumTok step &&
          isNumTok end_ && rhs.head? == some "[" then
        .ok (some s!"[{a} ~+ [{start} ~+ {step}] ~ {end_}]", none)
      else
        .error s!"lean2sign: unreadable step descriptor: {line}"
  | _, _ => readStructLine pending line toks

/-- The reader with ranges. -/
def lean2signRange (text : String) : Except String String :=
  ((text.splitOn "\n").foldlM
    (fun (st : String × Option (String × List String)) line =>
      (readRangeLine st.2 line
        (collapseTypedVoid (tokenize 10000 line.toList))).map
        (fun (s, pending) =>
          (match s with
           | some s => st.1 ++ s ++ "\n"
           | none => st.1, pending)))
    ("", none)).bind
    (fun st => match st.2 with
      | none => .ok st.1
      | some (sname, _) =>
          .error s!"lean2sign: structure left open: {sname}")

/-- The tilde comes back; the length becomes
    the end seat again. -/
theorem range_returns :
    lean2signRange (transpileFileEntrance "[1 ~ 4]\n")
      = .ok "[1 ~ 4]\n"
    := by native_decide

theorem roundtrip_range :
    (lean2signRange (transpileFileEntrance "[1 ~ 4]\n")).map
        transpileFileEntrance
      = .ok (transpileFileEntrance "[1 ~ 4]\n")
    := by native_decide

/-- Starting at zero reads the same way. -/
theorem range_from_zero :
    lean2signRange (transpileFileEntrance "[0 ~ 10]\n")
      = .ok "[0 ~ 10]\n"
    := by native_decide

/-- An empty range comes back as the nearest
    empty writing; the lost end is not invented. -/
theorem range_empty_canonical :
    lean2signRange (transpileFileEntrance "[4 ~ 1]\n")
      = .ok "[4 ~ 3]\n"
    := by native_decide

/-- The family operator comes back from its
    string. -/
theorem range_family_returns :
    lean2signRange (transpileFileEntrance "[1 ~+ 2 ~ 7]\n")
      = .ok "[1 ~+ 2 ~ 7]\n"
    := by native_decide

theorem roundtrip_range_family :
    (lean2signRange
        (transpileFileEntrance "[1 ~+ 2 ~ 7]\n")).map
        transpileFileEntrance
      = .ok (transpileFileEntrance "[1 ~+ 2 ~ 7]\n")
    := by native_decide

theorem power_range_returns :
    lean2signRange (transpileFileEntrance "[2 ~^ 2 ~ 65536]\n")
      = .ok "[2 ~^ 2 ~ 65536]\n"
    := by native_decide

theorem char_range_returns :
    lean2signRange (transpileFileEntrance "[/a ~ /c]\n")
      = .ok "[/a ~ /c]\n"
    := by native_decide

theorem exponent_descriptor_returns :
    lean2signRange (transpileFileEntrance
        "[2 ~^ [0 ~+ 1] ~ 100000000]\n")
      = .ok "[2 ~^ [0 ~+ 1] ~ 100000000]\n"
    := by native_decide

theorem step_descriptor_returns :
    lean2signRange (transpileFileEntrance
        "[0 ~+ [0 ~+ 1] ~ 10]\n")
      = .ok "[0 ~+ [0 ~+ 1] ~ 10]\n"
    := by native_decide

/-- Earlier slices still read through. -/
theorem range_entrance_keeps_earlier :
    lean2signRange (transpileFileEntrance
        "point : [x: 3 y: 4]\n[+] 1 2 3\nhalf : 3/4\n")
      = .ok "point : [x: 3 y: 4]\n[+] 1 2 3\nhalf : 3/4\n"
    := by native_decide

end Lean2Sign
end Lambek
