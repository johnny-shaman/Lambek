import Lambek.Lean2Sign.FortyFourthSlice
import Lambek.HundredFiftySeventhSlice

-- Lean2Sign, forty-fifth slice (2026-12-22)
-- The survival value returns. Lambek's
-- hundred-and-fifty-seventh slice puts the
-- value on the sequent:
--   `(addValue (Value.val 7) Value.void) = Value.val 7`
--   `(addValue Value.void (Value.val 7)) = Value.val 7`
-- `7 + !_` and `!_ + 7` both write back.
namespace Lambek
namespace Lean2Sign

/-- Read a survival-law line. -/
def readSurvivalLine (line : String) :
    Except String (Option String) :=
  let toks := collapseTypedVoid (tokenize 10000 line.toList)
  match toks with
  | "theorem" :: _name :: ":" :: "(" :: "addValue" :: "(" ::
      "Value" :: "." :: "val" :: a :: ")" :: "Value" :: "." ::
      "void" :: ")" :: "=" :: "Value" :: "." :: "val" :: b ::
      ":=" :: "rfl" :: [] =>
      if isNumTok a && a == b then
        .ok (some s!"{a} + !_")
      else .ok none
  | "theorem" :: _name :: ":" :: "(" :: "addValue" :: "Value" ::
      "." :: "void" :: "(" :: "Value" :: "." :: "val" :: a ::
      ")" :: ")" :: "=" :: "Value" :: "." :: "val" :: b ::
      ":=" :: "rfl" :: [] =>
      if isNumTok a && a == b then
        .ok (some s!"!_ + {a}")
      else .ok none
  | _ => .ok none

/-- The reader with the survival law. -/
def lean2signSurvivalFull (text : String) :
    Except String String :=
  let lines := text.splitOn "\n"
  if lines.all (fun l =>
      (readSurvivalLine l).toOption.join.isNone) then
    lean2signValueCallFull text
  else
    lines.foldlM
      (fun acc line =>
        match readSurvivalLine line with
        | .ok (some s) => .ok (acc ++ s ++ "\n")
        | .ok none =>
            if line == "import Lambek" || line == "open Lambek" ||
                line == "namespace Signet" || line == "end Signet" ||
                line == "" then
              .ok acc
            else
              (lean2signValueCallFull
                ("import Lambek\nopen Lambek\nnamespace Signet\n" ++
                  line ++ "\nend Signet\n")).map (acc ++ ·)
        | .error e => .error e)
      ""

theorem survival_returns :
    lean2signSurvivalFull (transpileFileEntrance "7 + !_\n!_ + 7\n")
      = .ok "7 + !_\n!_ + 7\n"
    := by native_decide

theorem survival_full_keeps_earlier :
    lean2signSurvivalFull (transpileFileEntrance "half : 3/4\n")
      = .ok "half : 3/4\n"
    := by native_decide

end Lean2Sign
end Lambek
