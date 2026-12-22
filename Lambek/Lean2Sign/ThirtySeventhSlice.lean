import Lambek.Lean2Sign.ThirtySixthSlice
import Lambek.HundredFortyNinthSlice

-- Lean2Sign, thirty-seventh slice (2026-12-22)
-- The reference seat returns. Lambek's
-- hundred-and-forty-ninth slice reads
-- `f : (x) ? x + 1` with `f 3 = 4`.
-- Measured emit:
--   `def f : Int → Int := fun x => x + 1`
-- The plain seat emits the parenthesised
-- `(fun x => (x + 1))`, so the reference
-- seat is distinguishable by the missing
-- parentheses. A default `(x : 3)` is still
-- unread.
namespace Lambek
namespace Lean2Sign

/-- Read a reference-seat definition. -/
def readReferenceLine (line : String) :
    Except String (Option String) :=
  let toks := collapseTypedVoid (tokenize 10000 line.toList)
  match toks with
  | "def" :: name :: ":" :: "Int" :: "→" :: "Int" :: ":=" ::
      "fun" :: x :: "=>" :: body =>
      if isVarTok name && isVarTok x then
        match body with
        | [a, op, b] =>
            if a == x && (op == "+" || op == "-" || op == "*") &&
                isNumTok b then
              .ok (some s!"{name} : ({x}) ? {x} {op} {b}")
            else .ok none
        | _ => .ok none
      else .ok none
  | _ => .ok none

/-- The reader with the reference seat. -/
def lean2signReferenceFull (text : String) :
    Except String String :=
  let lines := text.splitOn "\n"
  if lines.all (fun l =>
      (readReferenceLine l).toOption.join.isNone) then
    lean2signMixedFull text
  else
    lines.foldlM
      (fun acc line =>
        match readReferenceLine line with
        | .ok (some s) => .ok (acc ++ s ++ "\n")
        | .ok none =>
            if line == "import Lambek" || line == "open Lambek" ||
                line == "namespace Signet" || line == "end Signet" ||
                line == "" then
              .ok acc
            else
              (lean2signMixedFull
                ("import Lambek\nopen Lambek\nnamespace Signet\n" ++
                  line ++ "\nend Signet\n")).map (acc ++ ·)
        | .error e => .error e)
      ""

theorem reference_seat_returns :
    lean2signReferenceFull (transpileFileEntrance
        "f : (x) ? x + 1\nf 3\n")
      = .ok "f : (x) ? x + 1\nf 3\n"
    := by native_decide

theorem plain_seat_still_plain :
    lean2signReferenceFull (transpileFileEntrance
        "f : x ? x + 1\nf 3\n")
      = .ok "f : x ? x + 1\nf 3\n"
    := by native_decide

end Lean2Sign
end Lambek
