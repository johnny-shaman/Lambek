import Lambek.Lean2Sign.FiftiethSlice
import Lambek.HundredSixtyThirdSlice

-- Lean2Sign, fifty-first slice (2026-12-22)
-- The character chain returns. Lambek's
-- hundred-and-sixty-third slice reads
-- `0u30 <= n <= 0u39` in a tab body; emit
-- carries `(leSign 48 n)`. `|` now tokenises,
-- so it is not silently dropped. On
-- `lexer.sn` unread stayed 78.
namespace Lambek
namespace Lean2Sign

/-- Read the character-chain guarded seat. -/
def readCharChainLine (line : String) :
    Except String (Option String) :=
  let toks := collapseTypedVoid (tokenize 10000 line.toList)
  match toks with
  | "def" :: name :: ":" :: "Int" :: "→" :: "Value" :: "Int" ::
      ":=" :: "fun" :: n :: "=>" :: "andSign" :: "(" :: "andSign" ::
      "(" :: "leSign" :: lo :: n2 :: ")" :: "(" :: "leSign" ::
      n3 :: hi :: ")" :: ")" :: "(" :: "Value" :: "." :: "val" ::
      n4 :: ")" :: [] =>
      if isVarTok name && isVarTok n && n2 == n && n3 == n &&
          n4 == n && isNumTok lo && isNumTok hi then
        .ok (some s!"{name} : {n} ?\n\t0u{toHex lo.toNat!} <= {n} <= 0u{toHex hi.toNat!}")
      else .ok none
  | _ => .ok none

/-- The reader with the character chain. -/
def lean2signCharChainFull (text : String) :
    Except String String :=
  let lines := text.splitOn "\n"
  if lines.all (fun l =>
      (readCharChainLine l).toOption.join.isNone) then
    lean2signPickFull text
  else
    lines.foldlM
      (fun acc line =>
        match readCharChainLine line with
        | .ok (some s) => .ok (acc ++ s ++ "\n")
        | .ok none =>
            if line == "import Lambek" || line == "open Lambek" ||
                line == "namespace Signet" || line == "end Signet" ||
                line == "" then
              .ok acc
            else
              (lean2signPickFull
                ("import Lambek\nopen Lambek\nnamespace Signet\n" ++
                  line ++ "\nend Signet\n")).map (acc ++ ·)
        | .error e => .error e)
      ""

theorem char_chain_returns :
    lean2signCharChainFull (transpileFileEntrance
        "isDigit : n ?\n\t0u30 <= n <= 0u39\nisDigit 53\nisDigit 65\n")
      = .ok "isDigit : n ?\n\t0u30 <= n <= 0u39\nisDigit 53\nisDigit 65\n"
    := by native_decide

end Lean2Sign
end Lambek
