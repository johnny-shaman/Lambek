import Lambek.Lean2Sign.FiftySixthSlice
import Lambek.HundredSixtyNinthSlice

-- Lean2Sign, fifty-seventh slice (2026-12-22)
-- The `|` chain returns. Lambek's
-- hundred-and-sixty-ninth slice reads
-- `isNameStart` as written: two character
-- chains and an equality joined by `|`,
-- emit `orSign`. On `lexer.sn` unread
-- stayed 76: the real file writes the
-- guard with `& n` on each chain.
namespace Lambek
namespace Lean2Sign

/-- Read the name-start `|` chain definition. -/
def readOrChainLine (line : String) :
    Except String (Option String) :=
  let toks := collapseTypedVoid (tokenize 10000 line.toList)
  match toks with
  | "def" :: name :: ":" :: "Int" :: "→" :: "Value" :: "Int" ::
      ":=" :: "fun" :: n :: "=>" :: "orSign" :: "(" :: "andSign" ::
      "(" :: "andSign" :: "(" :: "leSign" :: lo1 :: n2 :: ")" ::
      "(" :: "leSign" :: n3 :: hi1 :: ")" :: ")" :: "(" ::
      "Value" :: "." :: "val" :: n4 :: ")" :: ")" :: "(" ::
      "orSign" :: "(" :: "andSign" :: "(" :: "andSign" :: "(" ::
      "leSign" :: lo2 :: n5 :: ")" :: "(" :: "leSign" :: n6 ::
      hi2 :: ")" :: ")" :: "(" :: "Value" :: "." :: "val" ::
      n7 :: ")" :: ")" :: "(" :: "andSign" :: "(" :: "eqSign" ::
      n8 :: eq :: ")" :: "(" :: "Value" :: "." :: "val" :: n9 ::
      ")" :: ")" :: ")" :: [] =>
      if isVarTok name && isVarTok n &&
          [n2, n3, n4, n5, n6, n7, n8, n9].all (· == n) &&
          [lo1, hi1, lo2, hi2, eq].all isNumTok then
        .ok (some s!"{name} : {n} ?\n\t0u{toHex lo1.toNat!} <= {n} <= 0u{toHex hi1.toNat!} | 0u{toHex lo2.toNat!} <= {n} <= 0u{toHex hi2.toNat!} | {n} = 0u{toHex eq.toNat!} & {n}")
      else .ok none
  | _ => .ok none

/-- The reader with `|` chains. -/
def lean2signOrChainFull (text : String) :
    Except String String :=
  let lines := text.splitOn "\n"
  if lines.all (fun l =>
      (readOrChainLine l).toOption.join.isNone) then
    lean2signSliceGuardFull text
  else
    lines.foldlM
      (fun acc line =>
        match readOrChainLine line with
        | .ok (some s) => .ok (acc ++ s ++ "\n")
        | .ok none =>
            if line == "import Lambek" || line == "open Lambek" ||
                line == "namespace Signet" || line == "end Signet" ||
                line == "" then
              .ok acc
            else
              (lean2signSliceGuardFull
                ("import Lambek\nopen Lambek\nnamespace Signet\n" ++
                  line ++ "\nend Signet\n")).map (acc ++ ·)
        | .error e => .error e)
      ""

theorem or_chain_returns :
    lean2signOrChainFull (transpileFileEntrance
        "isNameStart : n ?\n\t0u41 <= n <= 0u5A | 0u61 <= n <= 0u7A | n = 0u5F & n\nisNameStart 65\nisNameStart 95\nisNameStart 48\n")
      = .ok "isNameStart : n ?\n\t0u41 <= n <= 0u5A | 0u61 <= n <= 0u7A | n = 0u5F & n\nisNameStart 65\nisNameStart 95\nisNameStart 48\n"
    := by native_decide

end Lean2Sign
end Lambek
