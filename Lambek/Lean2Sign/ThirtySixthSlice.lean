import Lambek.Lean2Sign.ThirtyFifthSlice
import Lambek.HundredFortyEighthSlice

-- Lean2Sign, thirty-sixth slice (2026-12-22)
-- The mixed seat returns. Lambek's hundred-
-- and-forty-eighth slice reads
-- `f : [x ~xs] ? x` with `f 1 2 3 = 1`.
-- Measured emit:
--   `def f : List Int → Int := fun s => s.headD 0`
--   `theorem sequence0 : (f [1, 2, 3]) = 1 := rfl`
-- The head seat is the mixed seat's first
-- name; the canonical writing is `[x ~xs] ? x`.
namespace Lambek
namespace Lean2Sign

/-- Read a mixed-seat definition or call. -/
def readMixedLine (line : String) :
    Except String (Option String) :=
  let toks := collapseTypedVoid (tokenize 10000 line.toList)
  match toks with
  | "def" :: name :: ":" :: "List" :: "Int" :: "→" :: "Int" ::
      ":=" :: "fun" :: s :: "=>" :: s2 :: "." :: "headD" ::
      "0" :: [] =>
      if isVarTok name && isVarTok s && s2 == s then
        .ok (some s!"{name} : [x ~xs] ? x")
      else .ok none
  | "theorem" :: _name :: ":" :: "(" :: name :: "[" :: rest =>
      match parseNumList ("[" :: rest) with
      | some (nums, ")" :: "=" :: rhs) =>
          if isVarTok name && rhs.head? != some "[" then
            .ok (some (name ++
              (nums.foldl (fun acc n => acc ++ " " ++ toString n) "")))
          else .ok none
      | _ => .ok none
  | _ => .ok none

/-- The reader with the mixed seat. -/
def lean2signMixedFull (text : String) :
    Except String String :=
  let lines := text.splitOn "\n"
  if lines.all (fun l =>
      (readMixedLine l).toOption.join.isNone) then
    lean2signDelayFull text
  else
    lines.foldlM
      (fun acc line =>
        match readMixedLine line with
        | .ok (some s) => .ok (acc ++ s ++ "\n")
        | .ok none =>
            if line == "import Lambek" || line == "open Lambek" ||
                line == "namespace Signet" || line == "end Signet" ||
                line == "" then
              .ok acc
            else
              (lean2signDelayFull
                ("import Lambek\nopen Lambek\nnamespace Signet\n" ++
                  line ++ "\nend Signet\n")).map (acc ++ ·)
        | .error e => .error e)
      ""

theorem mixed_seat_returns :
    lean2signMixedFull (transpileFileEntrance
        "f : [x ~xs] ? x\nf 1 2 3\n")
      = .ok "f : [x ~xs] ? x\nf 1 2 3\n"
    := by native_decide

theorem mixed_entrance_keeps_earlier :
    lean2signMixedFull (transpileFileEntrance
        "d : $[+ 1]\n@d 3\n")
      = .ok "d : $[+ 1]\n@d 3\n"
    := by native_decide

end Lean2Sign
end Lambek
