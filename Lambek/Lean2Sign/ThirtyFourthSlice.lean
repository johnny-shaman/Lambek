import Lambek.Lean2Sign.ThirtyThirdSlice
import Lambek.HundredFortySixthSlice

-- Lean2Sign, thirty-fourth slice (2026-12-22)
-- The spread seat returns. Lambek's hundred-
-- and-forty-sixth slice reads
-- `f : [~s] ? s` with `f 1 2 3 = [1, 2, 3]`.
-- Measured emit:
--   `def f : List Int → List Int := fun s => s`
--   `theorem sequence0 : (f [1, 2, 3]) = [1, 2, 3] := rfl`
-- The seat gathers the row, so the call
-- spreads back: `f 1 2 3`. The mixed seat
-- `[x ~xs]` is still unread outside F/G.
namespace Lambek
namespace Lean2Sign

/-- Read a spread-seat definition or call. -/
def readSpreadLine (line : String) :
    Except String (Option String) :=
  let toks := collapseTypedVoid (tokenize 10000 line.toList)
  match toks with
  | "def" :: name :: ":" :: "List" :: "Int" :: "→" ::
      "List" :: "Int" :: ":=" :: "fun" :: s :: "=>" :: body :: [] =>
      if isVarTok name && isVarTok s && body == s then
        .ok (some s!"{name} : [~{s}] ? {s}")
      else .ok none
  | "theorem" :: _name :: ":" :: "(" :: name :: "[" :: rest =>
      match parseNumList ("[" :: rest) with
      | some (nums, ")" :: "=" :: rhs) =>
          if isVarTok name && rhs.head? == some "[" then
            .ok (some (name ++
              (nums.foldl (fun acc n => acc ++ " " ++ toString n) "")))
          else .ok none
      | _ => .ok none
  | _ => .ok none

/-- The reader with the spread seat. -/
def lean2signSpreadFull (text : String) :
    Except String String :=
  let lines := text.splitOn "\n"
  if lines.all (fun l =>
      (readSpreadLine l).toOption.join.isNone) then
    lean2signBirthFull text
  else
    lines.foldlM
      (fun acc line =>
        match readSpreadLine line with
        | .ok (some s) => .ok (acc ++ s ++ "\n")
        | .ok none =>
            if line == "import Lambek" || line == "open Lambek" ||
                line == "namespace Signet" || line == "end Signet" ||
                line == "" then
              .ok acc
            else
              (lean2signBirthFull
                ("import Lambek\nopen Lambek\nnamespace Signet\n" ++
                  line ++ "\nend Signet\n")).map (acc ++ ·)
        | .error e => .error e)
      ""

theorem spread_seat_returns :
    lean2signSpreadFull (transpileFileEntrance
        "f : [~s] ? s\nf 1 2 3\n")
      = .ok "f : [~s] ? s\nf 1 2 3\n"
    := by native_decide

theorem spread_entrance_keeps_earlier :
    lean2signSpreadFull (transpileFileEntrance "half : 3/4\n")
      = .ok "half : 3/4\n"
    := by native_decide

end Lean2Sign
end Lambek
