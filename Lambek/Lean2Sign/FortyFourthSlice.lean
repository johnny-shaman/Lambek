import Lambek.Lean2Sign.FortyThirdSlice
import Lambek.HundredFiftySixthSlice

-- Lean2Sign, forty-fourth slice (2026-12-22)
-- The guarded call returns. Lambek's
-- hundred-and-fifty-sixth slice fixes the
-- call: `isDigit 53 = Value.val 53` and
-- `isDigit 65 = Value.void`. The value and
-- the void both stay in the emit, so the
-- call writes back as written.
namespace Lambek
namespace Lean2Sign

/-- Read a Value-valued call line. -/
def readValueCallLine (line : String) :
    Except String (Option String) :=
  let toks := collapseTypedVoid (tokenize 10000 line.toList)
  match toks with
  | "theorem" :: _name :: ":" :: "(" :: f :: a :: ")" :: "=" ::
      "Value" :: "." :: "val" :: b :: ":=" :: "rfl" :: [] =>
      if isVarTok f && isNumTok a && a == b then
        .ok (some s!"{f} {a}")
      else .ok none
  | "theorem" :: _name :: ":" :: "(" :: f :: a :: ")" :: "=" ::
      "Value" :: "." :: "void" :: ":=" :: "rfl" :: [] =>
      if isVarTok f && isNumTok a then
        .ok (some s!"{f} {a}")
      else .ok none
  | _ => .ok none

/-- The reader with the Value-valued call. -/
def lean2signValueCallFull (text : String) :
    Except String String :=
  let lines := text.splitOn "\n"
  if lines.all (fun l =>
      (readValueCallLine l).toOption.join.isNone) then
    lean2signGuardFull text
  else
    lines.foldlM
      (fun acc line =>
        match readValueCallLine line with
        | .ok (some s) => .ok (acc ++ s ++ "\n")
        | .ok none =>
            if line == "import Lambek" || line == "open Lambek" ||
                line == "namespace Signet" || line == "end Signet" ||
                line == "" then
              .ok acc
            else
              (lean2signGuardFull
                ("import Lambek\nopen Lambek\nnamespace Signet\n" ++
                  line ++ "\nend Signet\n")).map (acc ++ ·)
        | .error e => .error e)
      ""

theorem guard_call_returns :
    lean2signValueCallFull (transpileFileEntrance
        "isDigit : n ? (n >= 48) & (n <= 57) & n\nisDigit 53\nisDigit 65\n")
      = .ok "isDigit : n ? (n >= 48) & (n <= 57) & n\nisDigit 53\nisDigit 65\n"
    := by native_decide

theorem value_call_full_keeps_earlier :
    lean2signValueCallFull (transpileFileEntrance "half : 3/4\n")
      = .ok "half : 3/4\n"
    := by native_decide

end Lean2Sign
end Lambek
