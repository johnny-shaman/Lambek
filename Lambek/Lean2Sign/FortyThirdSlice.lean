import Lambek.Lean2Sign.FortySecondSlice
import Lambek.HundredFiftyFifthSlice

-- Lean2Sign, forty-third slice (2026-12-22)
-- A self-host fragment returns. Lambek's
-- hundred-and-fifty-fifth slice reads
-- `isDigit : n ? (n >= 48) & (n <= 57) & n`:
--   `def isDigit : Int → Value Int := fun n =>
--      andSign (andSign (geSign n 48) (leSign n 57)) (Value.val n)`
-- The call `isDigit 53` still collapses to
-- typed void with an undefined-name warning;
-- the definition itself round-trips.
namespace Lambek
namespace Lean2Sign

/-- Read a guarded-seat definition. -/
def readGuardLine (line : String) :
    Except String (Option String) :=
  let toks := collapseTypedVoid (tokenize 10000 line.toList)
  match toks with
  | "def" :: name :: ":" :: "Int" :: "→" :: "Value" :: "Int" ::
      ":=" :: "fun" :: n :: "=>" :: "andSign" :: "(" :: "andSign" ::
      "(" :: "geSign" :: n2 :: lo :: ")" :: "(" :: "leSign" ::
      n3 :: hi :: ")" :: ")" :: "(" :: "Value" :: "." :: "val" ::
      n4 :: ")" :: [] =>
      if isVarTok name && isVarTok n && n2 == n && n3 == n &&
          n4 == n && isNumTok lo && isNumTok hi then
        .ok (some s!"{name} : {n} ? ({n} >= {lo}) & ({n} <= {hi}) & {n}")
      else .ok none
  | _ => .ok none

/-- The reader with the guarded seat. -/
def lean2signGuardFull (text : String) :
    Except String String :=
  let lines := text.splitOn "\n"
  if lines.all (fun l =>
      (readGuardLine l).toOption.join.isNone) then
    lean2signNamedMapFull text
  else
    lines.foldlM
      (fun acc line =>
        match readGuardLine line with
        | .ok (some s) => .ok (acc ++ s ++ "\n")
        | .ok none =>
            if line == "import Lambek" || line == "open Lambek" ||
                line == "namespace Signet" || line == "end Signet" ||
                line == "" then
              .ok acc
            else
              (lean2signNamedMapFull
                ("import Lambek\nopen Lambek\nnamespace Signet\n" ++
                  line ++ "\nend Signet\n")).map (acc ++ ·)
        | .error e => .error e)
      ""

theorem guard_seat_returns :
    lean2signGuardFull (transpileFileEntrance
        "isDigit : n ? (n >= 48) & (n <= 57) & n\n")
      = .ok "isDigit : n ? (n >= 48) & (n <= 57) & n\n"
    := by native_decide

theorem guard_full_keeps_earlier :
    lean2signGuardFull (transpileFileEntrance "half : 3/4\n")
      = .ok "half : 3/4\n"
    := by native_decide

end Lean2Sign
end Lambek
