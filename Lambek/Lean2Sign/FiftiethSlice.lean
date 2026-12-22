import Lambek.Lean2Sign.FortyNinthSlice
import Lambek.HundredSixtySecondSlice

-- Lean2Sign, fiftieth slice (2026-12-22)
-- The guarded branch returns. Lambek's
-- hundred-and-sixty-second slice reads
-- `pick : [~s] ?` with a guard line
-- `s ' 2 : 99` and fallback `0`:
--   `def pick : List Int → Int :=
--      fun s => if 2 < s.length then 99 else 0`
-- On `lexer.sn` unread stayed 78; this shape
-- is not in that file yet. The reader writes
-- the branch back in tab form.
namespace Lambek
namespace Lean2Sign

/-- Read a guarded-branch definition. -/
def readPickLine (line : String) :
    Except String (Option String) :=
  let toks := collapseTypedVoid (tokenize 10000 line.toList)
  match toks with
  | "def" :: name :: ":" :: "List" :: "Int" :: "→" :: "Int" ::
      ":=" :: "fun" :: s :: "=>" :: "if" :: idx :: "<" :: s2 ::
      "." :: "length" :: "then" :: a :: "else" :: b :: [] =>
      if isVarTok name && isVarTok s && s2 == s &&
          isNumTok idx && isNumTok a && isNumTok b then
        .ok (some s!"{name} : [~{s}] ?\n\t{s} ' {idx} : {a}\n\t{b}")
      else .ok none
  | _ => .ok none

/-- The reader with the guarded branch. -/
def lean2signPickFull (text : String) :
    Except String String :=
  let lines := text.splitOn "\n"
  if lines.all (fun l =>
      (readPickLine l).toOption.join.isNone) then
    lean2signModuleFull text
  else
    lines.foldlM
      (fun acc line =>
        match readPickLine line with
        | .ok (some s) => .ok (acc ++ s ++ "\n")
        | .ok none =>
            if line == "import Lambek" || line == "open Lambek" ||
                line == "namespace Signet" || line == "end Signet" ||
                line == "" then
              .ok acc
            else
              (lean2signModuleFull
                ("import Lambek\nopen Lambek\nnamespace Signet\n" ++
                  line ++ "\nend Signet\n")).map (acc ++ ·)
        | .error e => .error e)
      ""

theorem pick_branch_returns :
    lean2signPickFull (transpileFileEntrance
        "pick : [~s] ?\n\ts ' 2 : 99\n\t0\npick 1 2 3\npick 1\n")
      = .ok "pick : [~s] ?\n\ts ' 2 : 99\n\t0\npick 1 2 3\npick 1\n"
    := by native_decide

end Lean2Sign
end Lambek
