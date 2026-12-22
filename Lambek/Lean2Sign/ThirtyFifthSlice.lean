import Lambek.Lean2Sign.ThirtyFourthSlice
import Lambek.HundredFortySeventhSlice

-- Lean2Sign, thirty-fifth slice (2026-12-22)
-- Standalone delay and force return.
-- Lambek's hundred-and-forty-seventh slice
-- reads `d : $[+ 1]` with `@d 3 = 4`.
-- Measured emit:
--   `def d : Unit → Int → Int := fun _ x => x + 1`
--   `theorem sequence0 : (d () 3) = 4 := rfl`
-- The Unit seat is the delay: `$` raises,
-- `()` is forcing it open, so the call
-- writes back `@d 3`.
namespace Lambek
namespace Lean2Sign

/-- Read a delayed definition or forced call. -/
def readDelayLine (line : String) :
    Except String (Option String) :=
  let toks := collapseTypedVoid (tokenize 10000 line.toList)
  match toks with
  | "def" :: name :: ":" :: "Unit" :: "→" :: "Int" :: "→" ::
      "Int" :: ":=" :: "fun" :: "_" :: x :: "=>" :: body =>
      if isVarTok name && isVarTok x then
        match body with
        | [a, op, b] =>
            if a == x && (op == "+" || op == "-" || op == "*") &&
                isNumTok b then
              .ok (some s!"{name} : $[{op} {b}]")
            else .ok none
        | _ => .ok none
      else .ok none
  | "theorem" :: _name :: ":" :: "(" :: name :: "(" :: ")" ::
      arg :: ")" :: "=" :: rhs =>
      if isVarTok name && isNumTok arg && rhs.head?.isSome then
        .ok (some s!"@{name} {arg}")
      else .ok none
  | _ => .ok none

/-- The reader with standalone delay/force. -/
def lean2signDelayFull (text : String) :
    Except String String :=
  let lines := text.splitOn "\n"
  if lines.all (fun l =>
      (readDelayLine l).toOption.join.isNone) then
    lean2signSpreadFull text
  else
    lines.foldlM
      (fun acc line =>
        match readDelayLine line with
        | .ok (some s) => .ok (acc ++ s ++ "\n")
        | .ok none =>
            if line == "import Lambek" || line == "open Lambek" ||
                line == "namespace Signet" || line == "end Signet" ||
                line == "" then
              .ok acc
            else
              (lean2signSpreadFull
                ("import Lambek\nopen Lambek\nnamespace Signet\n" ++
                  line ++ "\nend Signet\n")).map (acc ++ ·)
        | .error e => .error e)
      ""

theorem delay_force_returns :
    lean2signDelayFull (transpileFileEntrance
        "d : $[+ 1]\n@d 3\n")
      = .ok "d : $[+ 1]\n@d 3\n"
    := by native_decide

theorem delay_entrance_keeps_earlier :
    lean2signDelayFull (transpileFileEntrance
        "f : [~s] ? s\nf 1 2 3\n")
      = .ok "f : [~s] ? s\nf 1 2 3\n"
    := by native_decide

end Lean2Sign
end Lambek
