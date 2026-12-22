import Lambek.Lean2Sign.SixtyFirstSlice
import Lambek.HundredSeventyFifthSlice

-- Lean2Sign, sixty-second slice (2026-12-22)
-- Spread-plain-spread seats return.
-- Lambek's hundred-and-seventy-fifth slice
-- reads `[~cell] i [~bk] ?`. On
-- `lexer.sn` unread stayed 76.
namespace Lambek
namespace Lean2Sign

/-- Read spread-plain-spread seat lines. -/
def readThreeSeatLine (line : String) :
    Except String (Option String) :=
  let toks := collapseTypedVoid (tokenize 10000 line.toList)
  match toks with
  | "def" :: name :: ":" :: "List" :: "Int" :: "→" :: "Int" ::
      "→" :: "List" :: "Int" :: "→" :: "List" :: "Int" :: ":=" ::
      "fun" :: a :: i :: b :: "=>" :: body :: [] =>
      if isVarTok name && isVarTok a && isVarTok i &&
          isVarTok b && body == b then
        .ok (some s!"{name} : [~{a}] {i} [~{b}] ?\n\t{b}")
      else .ok none
  | "theorem" :: _ :: ":" :: "(" :: name :: "[" :: rest =>
      match parseNumList ("[" :: rest) with
      | some (xs, n :: "[" :: rest2) =>
          match parseNumList ("[" :: rest2) with
          | some (ys, ")" :: "=" :: "[" :: rest3) =>
              match parseNumList ("[" :: rest3) with
              | some (_, ":=" :: "rfl" :: []) =>
                  if isVarTok name && isNumTok n then
                    .ok (some s!"{name} [{" ".intercalate xs}] {n} [{" ".intercalate ys}]")
                  else .ok none
              | _ => .ok none
          | _ => .ok none
      | _ => .ok none
  | _ => .ok none

/-- The reader with three-seat mixed shapes. -/
def lean2signThreeSeatFull (text : String) :
    Except String String :=
  if text.contains "unread" && text.contains "_open" then
    .error "lean2sign: unread axiom present"
  else
    let lines := text.splitOn "\n"
    if lines.all (fun l =>
        (readThreeSeatLine l).toOption.join.isNone) then
      lean2signNegMixedFull text
    else
      lines.foldlM
        (fun acc line =>
          match readThreeSeatLine line with
          | .ok (some s) => .ok (acc ++ s ++ "\n")
          | .ok none =>
              if line == "import Lambek" || line == "open Lambek" ||
                  line == "namespace Signet" || line == "end Signet" ||
                  line == "" then
                .ok acc
              else
                (lean2signNegMixedFull
                  ("import Lambek\nopen Lambek\nnamespace Signet\n" ++
                    line ++ "\nend Signet\n")).map (acc ++ ·)
          | .error e => .error e)
        ""

theorem three_seat_mixed_returns :
    lean2signThreeSeatFull (transpileFileEntrance
        "keepBk : [~cell] i [~bk] ?\n\tbk\nkeepBk [1] 2 [3, 4]\n")
      = .ok "keepBk : [~cell] i [~bk] ?\n\tbk\nkeepBk [1] 2 [3 4]\n"
    := by native_decide

end Lean2Sign
end Lambek
