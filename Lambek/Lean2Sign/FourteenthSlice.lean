import Lambek.Lean2Sign.ThirteenthSlice

-- Lean2Sign, fourteenth slice (2026-12-22)
-- Handwritten map and fold: F and G come back.
-- Measured:
--   * `F : f [x ~xs] ? @f x F f xs` emits a
--     two-arm pattern definition,
--     `def F : (Int → Int) → List Int → List Int`
--     with `| _, [] => []` and
--     `| f, x :: xs => f x :: F f xs`. The `@`
--     is gone on the Lean side; the canonical
--     writing restores it, as the seat form did.
--   * `G : f a [x ~xs] ? G f (@f a x) xs`
--     likewise, with the accumulator arm.
--   * Applying them, `F $[+ 1] 1 2 3 4 5` emits
--     `(F (fun x => x + 1) [1, 2, 3, 4, 5]) =
--     [2, 3, 4, 5, 6]`, and `G $[+] 0 1 2 3 4 5`
--     emits `(G (fun a x => a + x) 0 [1, 2, 3,
--     4, 5]) = 15`. The `$` that delays the
--     operator is restored in the canonical
--     writing; the operator mark itself is read
--     from the fun body, as with map and fold.
--   * The named marks `[double,] 1 2` and
--     `[add] 1 2 3` stay unread on the emit
--     side: the handwritten recursion is the
--     way a named function maps, for now.
namespace Lambek
namespace Lean2Sign

/-- Read the F/G definitions and applications. -/
def readFGLine (pending : Option (String × List String))
    (line : String) (toks : List String) :
    Except String (Option String × Option (String × List String)) :=
  match pending, toks with
  | none, "def" :: name :: ":" :: "(" :: "Int" :: "→" :: "Int" ::
      ")" :: "→" :: "List" :: "Int" :: "→" :: "List" :: "Int" :: [] =>
      .ok (none, some ("patternF:" ++ name, []))
  | none, "def" :: name :: ":" :: "(" :: "Int" :: "→" :: "Int" ::
      "→" :: "Int" :: ")" :: "→" :: "Int" :: "→" :: "List" ::
      "Int" :: "→" :: "Int" :: [] =>
      .ok (none, some ("patternG:" ++ name, []))
  | some (tag, arms), "|" :: _ =>
      let arms' := arms ++ [line]
      if arms'.length < 2 then
        .ok (none, some (tag, arms'))
      else
        match tag.splitOn ":" with
        | ["patternF", name] =>
            if arms' == ["  | _, [] => []",
                s!"  | f, x :: xs => f x :: {name} f xs"] then
              .ok (some s!"{name} : f [x ~xs] ? @f x {name} f xs", none)
            else
              .error s!"lean2sign: F arms outside the dialect: {line}"
        | ["patternG", name] =>
            if arms' == ["  | _, a, [] => a",
                s!"  | f, a, x :: xs => {name} f (f a x) xs"] then
              .ok (some s!"{name} : f a [x ~xs] ? {name} f (@f a x) xs",
                none)
            else
              .error s!"lean2sign: G arms outside the dialect: {line}"
        | _ => readGetLine pending line toks
  | none, "theorem" :: _name :: ":" :: "(" :: fname :: "(" :: "fun" ::
      "x" :: "=>" :: "x" :: op :: n :: ")" :: "[" :: rest =>
      match parseNumList ("[" :: rest) with
      | some (elems, ")" :: "=" :: rhs) =>
          let lhs := "(" :: fname :: "(" :: "fun" :: "x" :: "=>" ::
            "x" :: op :: n :: ")" :: "[" :: rest.take
              (rest.length - (")" :: "=" :: rhs).length - 1)
          let rhsOk := match parseNumList rhs with
            | some (_, [":=", "rfl"]) => true
            | _ => rhs == lhs ++ [":=", "rfl"]
          if isVarTok fname && isNumTok n && rhsOk &&
              (op == "+" || op == "-" || op == "*") then
            .ok (some (s!"{fname} $[{op} {n}] " ++
              String.intercalate " " elems), none)
          else
            .error s!"lean2sign: unreadable F application: {line}"
      | _ => readGetLine pending line toks
  | none, "theorem" :: _name :: ":" :: "(" :: gname :: "(" :: "fun" ::
      "a" :: "x" :: "=>" :: "a" :: op :: "x" :: ")" :: seed ::
      "[" :: rest =>
      match parseNumList ("[" :: rest) with
      | some (elems, ")" :: "=" :: rhs) =>
          let lhs := "(" :: gname :: "(" :: "fun" :: "a" :: "x" ::
            "=>" :: "a" :: op :: "x" :: ")" :: seed :: "[" ::
            rest.take (rest.length - (")" :: "=" :: rhs).length - 1)
          let rhsOk := match rhs with
            | [v, ":=", "rfl"] => isNumTok v
            | _ => rhs == lhs ++ [":=", "rfl"]
          if isVarTok gname && isNumTok seed && rhsOk &&
              (op == "+" || op == "*") then
            .ok (some (s!"{gname} $[{op}] {seed} " ++
              String.intercalate " " elems), none)
          else
            .error s!"lean2sign: unreadable G application: {line}"
      | _ => readGetLine pending line toks
  | _, _ => readGetLine pending line toks

/-- The reader with handwritten map and fold. -/
def lean2signFG (text : String) : Except String String :=
  ((text.splitOn "\n").foldlM
    (fun (st : String × Option (String × List String)) line =>
      (readFGLine st.2 line
        (collapseTypedVoid (tokenize 10000 line.toList))).map
        (fun (s, pending) =>
          (match s with
           | some s => st.1 ++ s ++ "\n"
           | none => st.1, pending)))
    ("", none)).bind
    (fun st => match st.2 with
      | none => .ok st.1
      | some (sname, _) =>
          .error s!"lean2sign: definition left open: {sname}")

/-- F comes back, and applies. -/
theorem handwritten_map_returns :
    lean2signFG (transpileFileEntrance
        "F : f [x ~xs] ? @f x F f xs\nF $[+ 1] 1 2 3 4 5\n")
      = .ok "F : f [x ~xs] ? @f x F f xs\nF $[+ 1] 1 2 3 4 5\n"
    := by native_decide

theorem roundtrip_handwritten_map :
    (lean2signFG (transpileFileEntrance
        "F : f [x ~xs] ? @f x F f xs\nF $[+ 1] 1 2 3 4 5\n")).map
        transpileFileEntrance
      = .ok (transpileFileEntrance
        "F : f [x ~xs] ? @f x F f xs\nF $[+ 1] 1 2 3 4 5\n")
    := by native_decide

/-- G comes back, and applies. -/
theorem handwritten_fold_returns :
    lean2signFG (transpileFileEntrance
        "G : f a [x ~xs] ? G f (@f a x) xs\nG $[+] 0 1 2 3 4 5\n")
      = .ok "G : f a [x ~xs] ? G f (@f a x) xs\nG $[+] 0 1 2 3 4 5\n"
    := by native_decide

theorem roundtrip_handwritten_fold :
    (lean2signFG (transpileFileEntrance
        "G : f a [x ~xs] ? G f (@f a x) xs\nG $[+] 0 1 2 3 4 5\n")).map
        transpileFileEntrance
      = .ok (transpileFileEntrance
        "G : f a [x ~xs] ? G f (@f a x) xs\nG $[+] 0 1 2 3 4 5\n")
    := by native_decide

/-- Earlier slices still read through. -/
theorem fg_entrance_keeps_earlier :
    lean2signFG (transpileFileEntrance
        "xs : [1 2 3]\nxs ' 0\nhalf : 3/4\n")
      = .ok "xs : [1 2 3]\nxs ' 0\nhalf : 3/4\n"
    := by native_decide

end Lean2Sign
end Lambek
