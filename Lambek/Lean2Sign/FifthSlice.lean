import Lambek.Lean2Sign.FourthSlice

-- Lean2Sign, fifth slice (2026-12-21)
-- List.foldl: the fold mark comes back.
-- Measured:
--   * `[+] 1 2 3` emits `(List.foldl (fun a x =>
--     a + x) 0 [1, 2, 3]) = 6`, and `[*] 2 3 4`
--     the same shape with seed 1. The seed is
--     the operation's identity, chosen on the
--     emit side; it is not written in Sign.
--   * `[-] 10 1 2` does not read on the Sign
--     side. Subtraction has no fold mark here,
--     which fits: no identity seat to fold from
--     in this dialect.
--   * `[+] !_ 7` folds over `[7]`: the void
--     seat drops before emit, as with map.
--
-- So the way back checks the seed against the
-- operation: a foldl whose seed is not the
-- identity has no measured Sign writing and is
-- refused by name rather than given an invented
-- spelling.
namespace Lambek
namespace Lean2Sign

/-- Read a `List.foldl` theorem line back to the
    fold mark. -/
def readFoldLine (line : String) (toks : List String) :
    Except String (Option String) :=
  match toks with
  | "theorem" :: _name :: ":" :: "(" :: "List" :: "." :: "foldl" ::
      "(" :: "fun" :: a :: x :: "=>" :: a' :: op :: x' :: ")" ::
      seed :: rest =>
      let seedOk := (op == "+" && seed == "0") ||
        (op == "*" && seed == "1")
      if a == a' && x == x' && seedOk then
        match parseNumList rest with
        | some (elems, ")" :: "=" :: rhs) =>
            let rhsOk := match rhs with
              | [n, ":=", "rfl"] => isNumTok n
              | _ => rhs == "(" :: "List" :: "." :: "foldl" ::
                  "(" :: "fun" :: a :: x :: "=>" :: a' :: op ::
                  x' :: ")" :: seed :: rest
            if rhsOk then
              .ok (some s!"[{op}] {String.intercalate " " elems}")
            else
              .error s!"lean2sign: sequent value is neither numeral nor itself: {line}"
        | _ => .error s!"lean2sign: unreadable foldl: {line}"
      else
        .error s!"lean2sign: foldl outside the dialect: {line}"
  | _ => readMapLine line toks

/-- The reader with List.foldl. -/
def lean2signFold (text : String) : Except String String :=
  (text.splitOn "\n").foldlM
    (fun acc line =>
      (readFoldLine line
        (collapseTypedVoid (tokenize 10000 line.toList))).map
        (fun
          | some s => acc ++ s ++ "\n"
          | none => acc))
    ""

/-- The fold mark comes back. -/
theorem fold_mark_returns :
    lean2signFold (transpileFileEntrance "[+] 1 2 3\n")
      = .ok "[+] 1 2 3\n"
    := by native_decide

theorem roundtrip_fold :
    (lean2signFold (transpileFileEntrance "[+] 1 2 3\n")).map
        transpileFileEntrance
      = .ok (transpileFileEntrance "[+] 1 2 3\n")
    := by native_decide

/-- Multiplication folds from 1. -/
theorem fold_times_returns :
    lean2signFold (transpileFileEntrance "[*] 2 3 4\n")
      = .ok "[*] 2 3 4\n"
    := by native_decide

/-- The dropped void seat is not invented back. -/
theorem fold_void_seat_dropped :
    lean2signFold (transpileFileEntrance "[+] !_ 7\n")
      = .ok "[+] 7\n"
    := by native_decide

/-- A seed that is not the identity has no
    measured Sign writing. -/
theorem fold_seed_refused :
    lean2signFold
        "theorem sequence0 : (List.foldl (fun a x => a + x) 5 [1, 2]) = 8 := rfl\n"
      = .error "lean2sign: foldl outside the dialect: theorem sequence0 : (List.foldl (fun a x => a + x) 5 [1, 2]) = 8 := rfl"
    := by native_decide

/-- Earlier slices still read through. -/
theorem fold_entrance_keeps_earlier :
    lean2signFold (transpileFileEntrance
        "dot : x y ? x * y\n[+ 2,] 1 2 3\nhalf : 3/4\n")
      = .ok "dot : x y ? x * y\n[+ 2,] 1 2 3\nhalf : 3/4\n"
    := by native_decide

end Lean2Sign
end Lambek
