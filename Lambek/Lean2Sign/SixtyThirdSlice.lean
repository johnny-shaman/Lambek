import Lambek.Lean2Sign.SixtySecondSlice
import Lambek.HundredSeventySixthSlice

-- Lean2Sign, sixty-third slice (2026-12-22)
-- The get body returns. Lambek's
-- hundred-and-seventy-sixth slice reads
-- `headOf : [~s] ?` with body `s ' 0`;
-- emit `s.getD 0 0`. On `lexer.sn`
-- unread stayed 76.
namespace Lambek
namespace Lean2Sign

/-- Read get-body lines. -/
def readGetBodyLine (line : String) :
    Except String (Option String) :=
  let toks := collapseTypedVoid (tokenize 10000 line.toList)
  match toks with
  | "def" :: name :: ":" :: "List" :: "Int" :: "→" :: "Int" ::
      ":=" :: "fun" :: s :: "=>" :: s2 :: "." :: "getD" :: idx ::
      "0" :: [] =>
      if isVarTok name && isVarTok s && s2 == s &&
          isNumTok idx then
        .ok (some s!"{name} : [~{s}] ?\n\t{s} ' {idx}")
      else .ok none
  | "theorem" :: _ :: ":" :: "(" :: name :: "[" :: rest =>
      match parseNumList ("[" :: rest) with
      | some (xs, ")" :: "=" :: a :: ":=" :: "rfl" :: []) =>
          if isVarTok name && isNumTok a then
            .ok (some s!"{name} [{" ".intercalate xs}]")
          else .ok none
      | _ => .ok none
  | _ => .ok none

/-- The reader with get bodies. -/
def lean2signGetBodyFull (text : String) :
    Except String String :=
  if text.contains "unread" && text.contains "_open" then
    .error "lean2sign: unread axiom present"
  else
    let lines := text.splitOn "\n"
    if lines.all (fun l =>
        (readGetBodyLine l).toOption.join.isNone) then
      lean2signThreeSeatFull text
    else
      lines.foldlM
        (fun acc line =>
          match readGetBodyLine line with
          | .ok (some s) => .ok (acc ++ s ++ "\n")
          | .ok none =>
              if line == "import Lambek" || line == "open Lambek" ||
                  line == "namespace Signet" || line == "end Signet" ||
                  line == "" then
                .ok acc
              else
                (lean2signThreeSeatFull
                  ("import Lambek\nopen Lambek\nnamespace Signet\n" ++
                    line ++ "\nend Signet\n")).map (acc ++ ·)
          | .error e => .error e)
        ""

theorem get_body_returns :
    lean2signGetBodyFull (transpileFileEntrance
        "headOf : [~s] ?\n\ts ' 0\nheadOf [7, 8]\n")
      = .ok "headOf : [~s] ?\n\ts ' 0\nheadOf [7 8]\n"
    := by native_decide

end Lean2Sign
end Lambek
