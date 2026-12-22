import Lambek.Lean2Sign.SeventySecondSlice
import Lambek.HundredEightySixthSlice

-- Lean2Sign, seventy-third slice (2026-12-22)
-- Eight-seat composition returns.
-- Selfhost unread 117 to 116.
namespace Lambek
namespace Lean2Sign

/-- Read eight-seat composition lines. -/
def readCat8Line (line : String) :
    Except String (Option String) :=
  let toks := collapseTypedVoid (tokenize 10000 line.toList)
  match toks with
  | "def" :: name :: ":" :: rest =>
      if rest.length == 26 + 2 + 8 + 1 + 8 + 14 then
        match rest.drop 26 with
        | ":=" :: "fun" :: a :: b :: c :: d :: e :: f :: g :: h ::
            "=>" :: a2 :: "+" :: "+" :: b2 :: "+" :: "+" :: c2 ::
            "+" :: "+" :: d2 :: "+" :: "+" :: e2 :: "+" :: "+" ::
            f2 :: "+" :: "+" :: g2 :: "+" :: "+" :: h2 :: [] =>
            if isVarTok name && [a, b, c, d, e, f, g, h] ==
                [a2, b2, c2, d2, e2, f2, g2, h2] then
              .ok (some s!"{name} : [~{a}] [~{b}] [~{c}] [~{d}] [~{e}] [~{f}] [~{g}] [~{h}] ?\n\t{a} {b} {c} {d} {e} {f} {g} {h}")
            else .ok none
        | _ => .ok none
      else .ok none
  | _ => .ok none

/-- The reader with eight-seat composition. -/
def lean2signCat8Full (text : String) :
    Except String String :=
  if text.contains "unread" && text.contains "_open" then
    .error "lean2sign: unread axiom present"
  else
    let lines := text.splitOn "\n"
    if lines.all (fun l =>
        (readCat8Line l).toOption.join.isNone) then
      lean2signCat4Full text
    else
      lines.foldlM
        (fun acc line =>
          match readCat8Line line with
          | .ok (some s) => .ok (acc ++ s ++ "\n")
          | .ok none =>
              if line == "import Lambek" || line == "open Lambek" ||
                  line == "namespace Signet" || line == "end Signet" ||
                  line == "" then
                .ok acc
              else
                (lean2signCat4Full
                  ("import Lambek\nopen Lambek\nnamespace Signet\n" ++
                    line ++ "\nend Signet\n")).map (acc ++ ·)
          | .error e => .error e)
        ""

theorem cat8_returns :
    lean2signCat8Full (transpileFileEntrance
        "cat8F : [~a] [~b] [~c] [~d] [~e] [~f] [~g] [~h] ?\n\ta b c d e f g h\n")
      = .ok "cat8F : [~a] [~b] [~c] [~d] [~e] [~f] [~g] [~h] ?\n\ta b c d e f g h\n"
    := by native_decide

end Lean2Sign
end Lambek
