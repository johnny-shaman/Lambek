import Lambek.Lean2Sign.ThirdSlice

-- Lean2Sign, fourth slice (2026-12-21)
-- List.map: the map mark comes back. Measured:
--   * `[+ 2,] 1 2 3` emits `(List.map (fun x =>
--     x + 2) [1, 2, 3]) = [3, 4, 5]`. The fun
--     body is unparenthesised here, unlike
--     definition bodies, and the list literal
--     carries commas the Sign side does not write.
--   * `[+ 2,] !_ 7` emits the same shape over
--     `[7]`: the void seat dropped before emit,
--     so the way back is `[+ 2,] 7`. The dropped
--     seat is not invented back.
--   * A named map, `[double,] 1 2`, does not
--     read on the Sign side yet (unread axiom),
--     so there is no emitted shape for it.
--   * `[+] 1 2 3` emits `List.foldl (fun a x =>
--     a + x) 0 [1, 2, 3] = 6`. Fold is the next
--     slice; here it is refused by name.
--   * A list definition emits cons form,
--     `def g : List Int := (1 :: (2 :: (3 ::
--     [])))`, and a bare `[1 2 3]` does not read.
--     Lists as values are their own slice.
--
-- The canonical writing back is the map mark
-- itself, `[+ 2,] 1 2 3`: that is the Sign arrow
-- the emission came from. A body that is not
-- `x <op> <numeral>` is outside the measured
-- dialect and refused by name.
namespace Lambek
namespace Lean2Sign

/-- Parse a comma list of numerals in brackets,
    as emitted: `[1, 2, 3]` or `[]`. -/
def parseNumList : List String → Option (List String × List String)
  | "[" :: "]" :: rest => some ([], rest)
  | "[" :: toks => go toks
  | _ => none
where
  go : List String → Option (List String × List String)
    | n :: "," :: rest =>
        if isNumTok n then
          (go rest).map (fun (ns, rest') => (n :: ns, rest'))
        else none
    | n :: "]" :: rest =>
        if isNumTok n then some ([n], rest) else none
    | _ => none

/-- Read a `List.map` theorem line back to the
    map mark. -/
def readMapLine (line : String) (toks : List String) :
    Except String (Option String) :=
  match toks with
  | "theorem" :: _name :: ":" :: "(" :: "List" :: "." :: "map" ::
      "(" :: "fun" :: x :: "=>" :: a :: op :: b :: ")" :: rest =>
      if a == x && isNumTok b &&
          (op == "+" || op == "-" || op == "*") then
        match parseNumList rest with
        | some (elems, ")" :: "=" :: rhs) =>
            -- Right side: a list literal (evaluated,
            -- recomputed on re-emission) or the left
            -- side itself. Anything else is refused
            -- by name, as in the void slice.
            let rhsOk := match parseNumList rhs with
              | some (_, [":=", "rfl"]) => true
              | _ => rhs == "(" :: "List" :: "." :: "map" ::
                  "(" :: "fun" :: x :: "=>" :: a :: op :: b ::
                  ")" :: rest
            if rhsOk then
              .ok (some s!"[{op} {b},] {String.intercalate " " elems}")
            else
              .error s!"lean2sign: sequent value is neither list nor itself: {line}"
        | _ => .error s!"lean2sign: unreadable map: {line}"
      else
        .error s!"lean2sign: map body outside the dialect: {line}"
  | "theorem" :: _name :: ":" :: "(" :: "List" :: "." :: "foldl" :: _ =>
      .error s!"lean2sign: foldl not yet: {line}"
  | _ => readLineVoid line

/-- The reader with List.map. -/
def lean2signMap (text : String) : Except String String :=
  (text.splitOn "\n").foldlM
    (fun acc line =>
      (readMapLine line
        (collapseTypedVoid (tokenize 10000 line.toList))).map
        (fun
          | some s => acc ++ s ++ "\n"
          | none => acc))
    ""

/-- The map mark comes back. -/
theorem map_mark_returns :
    lean2signMap (transpileFileEntrance "[+ 2,] 1 2 3\n")
      = .ok "[+ 2,] 1 2 3\n"
    := by native_decide

theorem roundtrip_map :
    (lean2signMap (transpileFileEntrance "[+ 2,] 1 2 3\n")).map
        transpileFileEntrance
      = .ok (transpileFileEntrance "[+ 2,] 1 2 3\n")
    := by native_decide

/-- The dropped void seat is not invented back. -/
theorem map_void_seat_dropped :
    lean2signMap (transpileFileEntrance "[+ 2,] !_ 7\n")
      = .ok "[+ 2,] 7\n"
    := by native_decide

/-- Multiplication reads the same way. -/
theorem map_times_returns :
    lean2signMap (transpileFileEntrance "[* 3,] 1 2\n")
      = .ok "[* 3,] 1 2\n"
    := by native_decide

/-- Fold is refused by name, not dropped. -/
theorem foldl_refused_by_name :
    lean2signMap (transpileFileEntrance "[+] 1 2 3\n")
      = .error "lean2sign: foldl not yet: theorem sequence0 : (List.foldl (fun a x => a + x) 0 [1, 2, 3]) = 6 := rfl"
    := by native_decide

/-- Earlier slices still read through. -/
theorem map_entrance_keeps_earlier :
    lean2signMap (transpileFileEntrance
        "dot : x y ? x * y\ndot 2 3\nhalf : 3/4\n7 + !_\n")
      = .ok "dot : x y ? x * y\ndot 2 3\nhalf : 3/4\n7 + !_\n"
    := by native_decide

end Lean2Sign
end Lambek
