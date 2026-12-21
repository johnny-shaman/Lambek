import Lambek.Lean2Sign.EleventhSlice

-- Lean2Sign, twelfth slice (2026-12-21)
-- Branches: the indented seats come back.
-- Measured, two emitted shapes:
--   * `sum : n ?` with indented `n < 1 ? 0` and
--     `n + sum (n - 1)` emits one line:
--     `def sum : Nat → Nat := fun n =>
--     evalSumRead 1 0 (n + 1) n`. The helper
--     carries threshold and base; the recursive
--     shape is what the helper means. The same
--     helper serves any name (`count` likewise).
--   * `fib : n ?` with `n < 2 ? n` and
--     `(fib (n - 1)) + (fib (n - 2))` emits a
--     pattern-matching definition over three
--     lines. The reader holds the arms across
--     lines, as with structures, and writes the
--     branch back only when the third arm
--     matches the measured shape.
--   * In both, the seat is `n` and the type is
--     `Nat → Nat`: the branch's guard became a
--     natural-number recursion on the Lean side.
namespace Lambek
namespace Lean2Sign

/-- Read a branch definition: the evalSumRead
    line, or the three pattern arms. -/
def readBranchLine (pending : Option (String × List String))
    (line : String) (toks : List String) :
    Except String (Option String × Option (String × List String)) :=
  match pending, toks with
  | none, "def" :: name :: ":" :: "Nat" :: "→" :: "Nat" :: ":=" ::
      "fun" :: "n" :: "=>" :: "evalSumRead" :: t :: b ::
      "(" :: "n" :: "+" :: "1" :: ")" :: "n" :: [] =>
      if isVarTok name && isNumTok t && isNumTok b then
        .ok (some s!"{name} : n ?\n    n < {t} ? {b}\n    n + {name} (n - 1)",
          none)
      else
        .error s!"lean2sign: unreadable branch: {line}"
  | none, "def" :: name :: ":" :: "Nat" :: "→" :: "Nat" :: ":=" ::
      "fun" :: "n" :: "=>" :: "evalPowRead" :: t :: b :: m ::
      "(" :: "n" :: "+" :: "1" :: ")" :: "n" :: [] =>
      if isVarTok name && isNumTok t && isNumTok b && isNumTok m then
        .ok (some s!"{name} : n ?\n    n < {t} ? {b}\n    {m} * {name} (n - 1)",
          none)
      else
        .error s!"lean2sign: unreadable branch: {line}"
  | none, "def" :: name :: ":" :: "Nat" :: "→" :: "Nat" :: [] =>
      if isVarTok name then
        .ok (none, some ("pattern:" ++ name, []))
      else
        .error s!"lean2sign: unreadable branch: {line}"
  | some (tag, arms), "|" :: _ =>
      match tag.splitOn "pattern:" with
      | ["", name] =>
          let arms' := arms ++ [line]
          if arms'.length < 3 then
            .ok (none, some (tag, arms'))
          else if arms' ==
              ["  | 0 => 0", "  | 1 => 1",
               s!"  | n + 2 => {name} (n + 1) + {name} n"] then
            .ok (some s!"{name} : n ?\n    n < 2 ? n\n    ({name} (n - 1)) + ({name} (n - 2))",
              none)
          else
            .error s!"lean2sign: pattern arms outside the dialect: {line}"
      | _ => readStringLine pending line toks
  | _, _ => readStringLine pending line toks

/-- The reader with branches. -/
def lean2signBranch (text : String) : Except String String :=
  ((text.splitOn "\n").foldlM
    (fun (st : String × Option (String × List String)) line =>
      (readBranchLine st.2 line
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

/-- The sum branch comes back. -/
theorem sum_branch_returns :
    lean2signBranch (transpileFileEntrance
        "sum : n ?\n    n < 1 ? 0\n    n + sum (n - 1)\nsum 5\n")
      = .ok "sum : n ?\n    n < 1 ? 0\n    n + sum (n - 1)\nsum 5\n"
    := by native_decide

theorem roundtrip_sum_branch :
    (lean2signBranch (transpileFileEntrance
        "sum : n ?\n    n < 1 ? 0\n    n + sum (n - 1)\nsum 5\n")).map
        transpileFileEntrance
      = .ok (transpileFileEntrance
        "sum : n ?\n    n < 1 ? 0\n    n + sum (n - 1)\nsum 5\n")
    := by native_decide

/-- The fib branch comes back from its arms. -/
theorem fib_branch_returns :
    lean2signBranch (transpileFileEntrance
        "fib : n ?\n    n < 2 ? n\n    (fib (n - 1)) + (fib (n - 2))\nfib 10\n")
      = .ok "fib : n ?\n    n < 2 ? n\n    (fib (n - 1)) + (fib (n - 2))\nfib 10\n"
    := by native_decide

theorem roundtrip_fib_branch :
    (lean2signBranch (transpileFileEntrance
        "fib : n ?\n    n < 2 ? n\n    (fib (n - 1)) + (fib (n - 2))\nfib 10\n")).map
        transpileFileEntrance
      = .ok (transpileFileEntrance
        "fib : n ?\n    n < 2 ? n\n    (fib (n - 1)) + (fib (n - 2))\nfib 10\n")
    := by native_decide

/-- The pow branch comes back (Lambek's
    hundred-and-thirty-third slice). -/
theorem pow_branch_returns :
    lean2signBranch (transpileFileEntrance
        "pow : n ?\n    n < 1 ? 1\n    2 * pow (n - 1)\npow 4\n")
      = .ok "pow : n ?\n    n < 1 ? 1\n    2 * pow (n - 1)\npow 4\n"
    := by native_decide

/-- Earlier slices still read through. -/
theorem branch_entrance_keeps_earlier :
    lean2signBranch (transpileFileEntrance
        "s : \"abc\"\n1 < 2 < 3\nhalf : 3/4\n")
      = .ok "s : \"abc\"\n1 < 2 < 3\nhalf : 3/4\n"
    := by native_decide

end Lean2Sign
end Lambek
