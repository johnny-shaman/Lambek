import Lambek.Lean2Sign.SixtiethSlice
import Lambek.HundredSeventyFourthSlice

-- Lean2Sign, sixty-first slice (2026-12-22)
-- Negative guard and mixed seat return.
-- Lambek's hundred-and-seventy-third and
-- -fourth slices read `n = -1 :` and
-- `n [~acc] ?`. On `lexer.sn` unread
-- stayed 76.
namespace Lambek
namespace Lean2Sign

/-- Read negative guard or mixed seat lines. -/
def readNegMixedLine (line : String) :
    Except String (Option String) :=
  let toks := collapseTypedVoid (tokenize 10000 line.toList)
  match toks with
  | "def" :: name :: ":" :: "Int" :: "→" :: "Int" :: ":=" ::
      "fun" :: n :: "=>" :: "if" :: n2 :: "=" :: "-" :: k ::
      "then" :: a :: "else" :: b :: [] =>
      if isVarTok name && isVarTok n && n2 == n &&
          isNumTok k && isNumTok a && isNumTok b then
        .ok (some s!"{name} : {n} ?\n\t{n} = -{k} : {a}\n\t{b}")
      else .ok none
  | "def" :: name :: ":" :: "Int" :: "→" :: "List" :: "Int" ::
      "→" :: "List" :: "Int" :: ":=" :: "fun" :: n :: acc ::
      "=>" :: body :: [] =>
      if isVarTok name && isVarTok n && isVarTok acc &&
          body == acc then
        .ok (some s!"{name} : {n} [~{acc}] ?\n\t{acc}")
      else .ok none
  | "theorem" :: _ :: ":" :: "(" :: name :: "(" :: "-" :: k :: ")" :: ")" ::
      "=" :: a :: ":=" :: "rfl" :: [] =>
      if isVarTok name && isNumTok k && isNumTok a then
        .ok (some s!"{name} -{k}")
      else .ok none
  | "theorem" :: _ :: ":" :: "(" :: name :: n :: "[" :: rest =>
      match parseNumList ("[" :: rest) with
      | some (xs, ")" :: "=" :: "[" :: rest2) =>
          match parseNumList ("[" :: rest2) with
          | some (_, ":=" :: "rfl" :: []) =>
              if isVarTok name && isNumTok n then
                .ok (some s!"{name} {n} [{" ".intercalate xs}]")
              else .ok none
          | _ => .ok none
      | _ => .ok none
  | _ => .ok none

/-- The reader with negative guards and mixed seats. -/
def lean2signNegMixedFull (text : String) :
    Except String String :=
  if text.contains "unread" && text.contains "_open" then
    .error "lean2sign: unread axiom present"
  else
    let lines := text.splitOn "\n"
    if lines.all (fun l =>
        (readNegMixedLine l).toOption.join.isNone) then
      lean2signEqGuardFull text
    else
      lines.foldlM
        (fun acc line =>
          match readNegMixedLine line with
          | .ok (some s) => .ok (acc ++ s ++ "\n")
          | .ok none =>
              if line == "import Lambek" || line == "open Lambek" ||
                  line == "namespace Signet" || line == "end Signet" ||
                  line == "" then
                .ok acc
              else
                (lean2signEqGuardFull
                  ("import Lambek\nopen Lambek\nnamespace Signet\n" ++
                    line ++ "\nend Signet\n")).map (acc ++ ·)
          | .error e => .error e)
        ""

theorem negative_guard_returns :
    lean2signNegMixedFull (transpileFileEntrance
        "pick : n ?\n\tn = -1 : 99\n\t0\npick -1\npick 3\n")
      = .ok "pick : n ?\n\tn = -1 : 99\n\t0\npick -1\npick 3\n"
    := by native_decide

theorem mixed_seat_plain_returns :
    lean2signNegMixedFull (transpileFileEntrance
        "keepAcc : n [~acc] ?\n\tacc\nkeepAcc 3 [1, 2]\n")
      = .ok "keepAcc : n [~acc] ?\n\tacc\nkeepAcc 3 [1 2]\n"
    := by native_decide

end Lean2Sign
end Lambek
