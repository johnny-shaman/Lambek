import Lambek.Lean2Sign.FiftyNinthSlice
import Lambek.HundredSeventySecondSlice

-- Lean2Sign, sixtieth slice (2026-12-22)
-- The equality-guard branch returns.
-- Lambek's hundred-and-seventy-second
-- slice reads `n = 0 : 99` with fallback.
-- On `lexer.sn` unread stayed 76.
namespace Lambek
namespace Lean2Sign

/-- Read an equality-guard definition. -/
def readEqGuardLine (line : String) :
    Except String (Option String) :=
  let toks := collapseTypedVoid (tokenize 10000 line.toList)
  match toks with
  | "def" :: name :: ":" :: "Int" :: "→" :: "Int" :: ":=" ::
      "fun" :: n :: "=>" :: "if" :: n2 :: "=" :: k :: "then" ::
      a :: "else" :: b :: [] =>
      if isVarTok name && isVarTok n && n2 == n &&
          isNumTok k && isNumTok a && isNumTok b then
        .ok (some s!"{name} : {n} ?\n\t{n} = {k} : {a}\n\t{b}")
      else .ok none
  | _ => .ok none

/-- The reader with equality guards. -/
def lean2signEqGuardFull (text : String) :
    Except String String :=
  if text.contains "unread" && text.contains "_open" then
    .error "lean2sign: unread axiom present"
  else
    let lines := text.splitOn "\n"
    if lines.all (fun l =>
        (readEqGuardLine l).toOption.join.isNone) then
      lean2signCallOrFull text
    else
      lines.foldlM
        (fun acc line =>
          match readEqGuardLine line with
          | .ok (some s) => .ok (acc ++ s ++ "\n")
          | .ok none =>
              if line == "import Lambek" || line == "open Lambek" ||
                  line == "namespace Signet" || line == "end Signet" ||
                  line == "" then
                .ok acc
              else
                (lean2signCallOrFull
                  ("import Lambek\nopen Lambek\nnamespace Signet\n" ++
                    line ++ "\nend Signet\n")).map (acc ++ ·)
          | .error e => .error e)
        ""

theorem eq_guard_returns :
    lean2signEqGuardFull (transpileFileEntrance
        "pick : n ?\n\tn = 0 : 99\n\t0\npick 0\npick 3\n")
      = .ok "pick : n ?\n\tn = 0 : 99\n\t0\npick 0\npick 3\n"
    := by native_decide

end Lean2Sign
end Lambek
