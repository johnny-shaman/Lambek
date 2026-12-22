import Lambek.Lean2Sign.SeventyFirstSlice
import Lambek.HundredEightyFifthSlice

-- Lean2Sign, seventy-second slice (2026-12-22)
-- Four-seat composition returns. Selfhost
-- unread 118 to 117.
namespace Lambek
namespace Lean2Sign

/-- Read four-seat composition lines. -/
def readCat4Line (line : String) :
    Except String (Option String) :=
  let toks := collapseTypedVoid (tokenize 10000 line.toList)
  match toks with
  | "def" :: name :: ":" :: "List" :: "Int" :: "→" :: "List" ::
      "Int" :: "→" :: "List" :: "Int" :: "→" :: "List" ::
      "Int" :: "→" :: "List" :: "Int" :: ":=" :: "fun" :: a ::
      b :: c :: d :: "=>" :: a2 :: "+" :: "+" :: b2 :: "+" :: "+" :: c2 ::
      "+" :: "+" :: d2 :: [] =>
      if isVarTok name && a == a2 && b == b2 && c == c2 &&
          d == d2 then
        .ok (some s!"{name} : [~{a}] [~{b}] [~{c}] [~{d}] ?\n\t{a} {b} {c} {d}")
      else .ok none
  | _ => .ok none

/-- The reader with four-seat composition. -/
def lean2signCat4Full (text : String) :
    Except String String :=
  if text.contains "unread" && text.contains "_open" then
    .error "lean2sign: unread axiom present"
  else
    let lines := text.splitOn "\n"
    if lines.all (fun l =>
        (readCat4Line l).toOption.join.isNone) then
      lean2signGuardChainFull text
    else
      lines.foldlM
        (fun acc line =>
          match readCat4Line line with
          | .ok (some s) => .ok (acc ++ s ++ "\n")
          | .ok none =>
              if line == "import Lambek" || line == "open Lambek" ||
                  line == "namespace Signet" || line == "end Signet" ||
                  line == "" then
                .ok acc
              else
                (lean2signGuardChainFull
                  ("import Lambek\nopen Lambek\nnamespace Signet\n" ++
                    line ++ "\nend Signet\n")).map (acc ++ ·)
          | .error e => .error e)
        ""

theorem cat4_returns :
    lean2signCat4Full (transpileFileEntrance
        "cat4F : [~a] [~b] [~c] [~d] ?\n\ta b c d\n")
      = .ok "cat4F : [~a] [~b] [~c] [~d] ?\n\ta b c d\n"
    := by native_decide

end Lean2Sign
end Lambek
