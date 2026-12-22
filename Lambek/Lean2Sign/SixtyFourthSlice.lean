import Lambek.Lean2Sign.SixtyThirdSlice
import Lambek.HundredSeventySeventhSlice

-- Lean2Sign, sixty-fourth slice (2026-12-22)
-- The cons-container body returns.
-- Lambek's hundred-and-seventy-seventh
-- slice reads `pairOf : a b ?` with body
-- `[a, b]`. On `lexer.sn` unread stayed 76.
namespace Lambek
namespace Lean2Sign

/-- Read cons-container body lines. -/
def readConsBodyLine (line : String) :
    Except String (Option String) :=
  let toks := collapseTypedVoid (tokenize 10000 line.toList)
  match toks with
  | "def" :: name :: ":" :: "Int" :: "→" :: "Int" :: "→" ::
      "List" :: "Int" :: ":=" :: "fun" :: a :: b :: "=>" ::
      "[" :: a2 :: "," :: b2 :: "]" :: [] =>
      if isVarTok name && isVarTok a && isVarTok b &&
          a2 == a && b2 == b then
        .ok (some s!"{name} : {a} {b} ?\n\t[{a}, {b}]")
      else .ok none
  | "theorem" :: _ :: ":" :: "(" :: name :: x :: y :: ")" ::
      "=" :: "[" :: rest =>
      match parseNumList ("[" :: rest) with
      | some (_, ":=" :: "rfl" :: []) =>
          if isVarTok name && isNumTok x && isNumTok y then
            .ok (some s!"{name} {x} {y}")
          else .ok none
      | _ => .ok none
  | _ => .ok none

/-- The reader with cons-container bodies. -/
def lean2signConsBodyFull (text : String) :
    Except String String :=
  if text.contains "unread" && text.contains "_open" then
    .error "lean2sign: unread axiom present"
  else
    let lines := text.splitOn "\n"
    if lines.all (fun l =>
        (readConsBodyLine l).toOption.join.isNone) then
      lean2signGetBodyFull text
    else
      lines.foldlM
        (fun acc line =>
          match readConsBodyLine line with
          | .ok (some s) => .ok (acc ++ s ++ "\n")
          | .ok none =>
              if line == "import Lambek" || line == "open Lambek" ||
                  line == "namespace Signet" || line == "end Signet" ||
                  line == "" then
                .ok acc
              else
                (lean2signGetBodyFull
                  ("import Lambek\nopen Lambek\nnamespace Signet\n" ++
                    line ++ "\nend Signet\n")).map (acc ++ ·)
          | .error e => .error e)
        ""

theorem cons_container_returns :
    lean2signConsBodyFull (transpileFileEntrance
        "pairOf : a b ?\n\t[a, b]\npairOf 1 2\n")
      = .ok "pairOf : a b ?\n\t[a, b]\npairOf 1 2\n"
    := by native_decide

end Lean2Sign
end Lambek
