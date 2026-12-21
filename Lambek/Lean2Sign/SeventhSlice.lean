import Lambek.Lean2Sign.SixthSlice

-- Lean2Sign, seventh slice (2026-12-21)
-- Product definitions: the comma comes back.
-- Measured:
--   * `p : 3, 4` emits `def p : Int × Int :=
--     (3, 4)`, and a bare `3, 4` emits the
--     self-equality sequent `(3, 4) = (3, 4)`.
--   * `p : 1,2,3` emits `(1, (2, 3))` --
--     right-nested. The type first read
--     `Int × Int`, undercounting the nesting;
--     Lambek's hundred-and-thirty-second slice
--     made the emitted type count it
--     (`Int × (Int × Int)`), and the reader
--     follows, accepting the nested type.
--   * `p : !_ , 4` keeps the void factor:
--     `(voidSign, 4)`.
--   * The bundle form `p : 1 2 , 3 4`, where
--     each factor is itself a row, does not
--     read on the Sign side yet.
namespace Lambek
namespace Lean2Sign

/-- Parse a pair chain: `(3, 4)` or
    `(1, (2, 3))`, elements numerals or void. -/
def parsePair : Nat → List String →
    Option (List String × List String)
  | 0, _ => none
  | fuel + 1, "(" :: elem :: "," :: rest =>
      if isNumTok elem || elem == "voidSign" then
        let e := if elem == "voidSign" then "!_" else elem
        match rest with
        | last :: ")" :: rest' =>
            if isNumTok last || last == "voidSign" then
              some ([e, if last == "voidSign" then "!_" else last],
                rest')
            else none
        | _ =>
            match parsePair fuel rest with
            | some (elems, ")" :: rest') => some (e :: elems, rest')
            | _ => none
      else none
  | _ + 1, _ => none

/-- Read a product definition, or a bare pair
    sequent, back to the comma. -/
def readPairLine (line : String) (toks : List String) :
    Except String (Option String) :=
  match toks with
  | "def" :: name :: ":" :: rest =>
      -- The type counts the nesting:
      -- `Int × Int`, `Int × (Int × Int)`, ...
      let ty := rest.takeWhile (· != ":=")
      let body := rest.drop (ty.length + 1)
      if ty.contains "×" &&
          ty.all (fun t => t == "Int" || t == "×" ||
            t == "(" || t == ")") then
        match parsePair 10000 body with
        | some (elems, []) =>
            .ok (some s!"{name} : {String.intercalate ", " elems}")
        | _ => .error s!"lean2sign: unreadable product definition: {line}"
      else readListLine line toks
  | "theorem" :: _name :: ":" :: rest =>
      match parsePair 10000 rest with
      | some (elems, "=" :: rhs) =>
          if rhs == rest.take (rest.length - rhs.length - 1)
              ++ [":=", "rfl"] then
            .ok (some (String.intercalate ", " elems))
          else
            .error s!"lean2sign: sequent value is not itself: {line}"
      | _ => readListLine line toks
  | _ => readListLine line toks

/-- The reader with product definitions. -/
def lean2signPair (text : String) : Except String String :=
  (text.splitOn "\n").foldlM
    (fun acc line =>
      (readPairLine line
        (collapseTypedVoid (tokenize 10000 line.toList))).map
        (fun
          | some s => acc ++ s ++ "\n"
          | none => acc))
    ""

/-- The comma comes back. -/
theorem comma_returns :
    lean2signPair (transpileFileEntrance "p : 3, 4\n")
      = .ok "p : 3, 4\n"
    := by native_decide

theorem roundtrip_pair :
    (lean2signPair (transpileFileEntrance "p : 3, 4\n")).map
        transpileFileEntrance
      = .ok (transpileFileEntrance "p : 3, 4\n")
    := by native_decide

/-- Three factors nest to the right and come
    back flat, as written. -/
theorem comma_three_returns :
    lean2signPair (transpileFileEntrance "p : 1,2,3\n")
      = .ok "p : 1, 2, 3\n"
    := by native_decide

/-- A void factor is kept. -/
theorem pair_void_kept :
    lean2signPair (transpileFileEntrance "p : !_ , 4\n")
      = .ok "p : !_, 4\n"
    := by native_decide

/-- A bare pair sequent comes back. -/
theorem bare_pair_returns :
    lean2signPair (transpileFileEntrance "3, 4\n")
      = .ok "3, 4\n"
    := by native_decide

/-- Earlier slices still read through. -/
theorem pair_entrance_keeps_earlier :
    lean2signPair (transpileFileEntrance
        "g : [1 2 3]\n[+] 1 2 3\nhalf : 3/4\n")
      = .ok "g : [1 2 3]\n[+] 1 2 3\nhalf : 3/4\n"
    := by native_decide

end Lean2Sign
end Lambek
