import Lambek.Lean2Sign.FortiethSlice
import Lambek.HundredFiftyThirdSlice

-- Lean2Sign, forty-first slice (2026-12-22)
-- The operator table returns. Lambek's
-- hundred-and-fifty-third slice reads
-- `operators : [+ : 14]`:
--   `def operators : Int := 14`
-- Only the precedence is in the emit; which
-- operator it belongs to is lost, so the
-- canonical writing is `[+ : 14]`. The
-- overload itself is still unread.
namespace Lambek
namespace Lean2Sign

/-- Read an operator-table line. -/
def readOperatorsLine (line : String) :
    Except String (Option String) :=
  let toks := collapseTypedVoid (tokenize 10000 line.toList)
  match toks with
  | "def" :: "operators" :: ":" :: "Int" :: ":=" :: n :: [] =>
      if isNumTok n then
        .ok (some s!"operators : [+ : {n}]")
      else .ok none
  | _ => .ok none

/-- The reader with the operator table. -/
def lean2signOperatorsFull (text : String) :
    Except String String :=
  let lines := text.splitOn "\n"
  if lines.all (fun l =>
      (readOperatorsLine l).toOption.join.isNone) then
    lean2signIOFull text
  else
    lines.foldlM
      (fun acc line =>
        match readOperatorsLine line with
        | .ok (some s) => .ok (acc ++ s ++ "\n")
        | .ok none =>
            if line == "import Lambek" || line == "open Lambek" ||
                line == "namespace Signet" || line == "end Signet" ||
                line == "" then
              .ok acc
            else
              (lean2signIOFull
                ("import Lambek\nopen Lambek\nnamespace Signet\n" ++
                  line ++ "\nend Signet\n")).map (acc ++ ·)
        | .error e => .error e)
      ""

theorem operators_table_returns :
    lean2signOperatorsFull (transpileFileEntrance
        "operators : [+ : 14]\n")
      = .ok "operators : [+ : 14]\n"
    := by native_decide

theorem operators_full_keeps_earlier :
    lean2signOperatorsFull (transpileFileEntrance "half : 3/4\n")
      = .ok "half : 3/4\n"
    := by native_decide

end Lean2Sign
end Lambek
