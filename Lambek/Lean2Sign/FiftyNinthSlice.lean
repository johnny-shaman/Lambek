import Lambek.Lean2Sign.FiftyEighthSlice
import Lambek.HundredSeventyFirstSlice

-- Lean2Sign, fifty-ninth slice (2026-12-22)
-- The call-or-chain returns. Lambek's
-- hundred-and-seventy-first slice reads
-- `isNameChar`: a call joined by `|` to a
-- character chain. On `lexer.sn` unread
-- stayed 76.
namespace Lambek
namespace Lean2Sign

/-- Read a call-or-chain definition. -/
def readCallOrLine (line : String) :
    Except String (Option String) :=
  let toks := collapseTypedVoid (tokenize 10000 line.toList)
  match toks with
  | "def" :: name :: ":" :: "Int" :: "→" :: "Value" :: "Int" ::
      ":=" :: "fun" :: n :: "=>" :: "orSign" :: "(" :: callee ::
      n2 :: ")" :: "(" :: "andSign" :: "(" :: "andSign" :: "(" ::
      "leSign" :: lo :: n3 :: ")" :: "(" :: "leSign" :: n4 ::
      hi :: ")" :: ")" :: "(" :: "Value" :: "." :: "val" ::
      n5 :: ")" :: ")" :: [] =>
      if isVarTok name && isVarTok callee && isVarTok n &&
          [n2, n3, n4, n5].all (· == n) &&
          isNumTok lo && isNumTok hi then
        .ok (some s!"{name} : {n} ?\n\t{callee} {n} | 0u{toHex lo.toNat!} <= {n} <= 0u{toHex hi.toNat!}")
      else .ok none
  | _ => .ok none

/-- The reader with call-or-chains. -/
def lean2signCallOrFull (text : String) :
    Except String String :=
  if text.contains "unread" && text.contains "_open" then
    .error "lean2sign: unread axiom present"
  else
    let lines := text.splitOn "\n"
    if lines.all (fun l =>
        (readCallOrLine l).toOption.join.isNone) then
      lean2signOrChainFull text
    else
      lines.foldlM
        (fun acc line =>
          match readCallOrLine line with
          | .ok (some s) => .ok (acc ++ s ++ "\n")
          | .ok none =>
              if line == "import Lambek" || line == "open Lambek" ||
                  line == "namespace Signet" || line == "end Signet" ||
                  line == "" then
                .ok acc
              else
                (lean2signOrChainFull
                  ("import Lambek\nopen Lambek\nnamespace Signet\n" ++
                    line ++ "\nend Signet\n")).map (acc ++ ·)
          | .error e => .error e)
        ""

theorem call_or_chain_returns :
    lean2signCallOrFull (transpileFileEntrance
        "isNameStart : n ?\n\t0u41 <= n <= 0u5A | 0u61 <= n <= 0u7A | n = 0u5F & n\nisNameChar : n ?\n\tisNameStart n | 0u30 <= n <= 0u39\nisNameChar 53\nisNameChar 65\nisNameChar 33\n")
      = .ok "isNameStart : n ?\n\t0u41 <= n <= 0u5A | 0u61 <= n <= 0u7A | n = 0u5F & n\nisNameChar : n ?\n\tisNameStart n | 0u30 <= n <= 0u39\nisNameChar 53\nisNameChar 65\nisNameChar 33\n"
    := by native_decide

end Lean2Sign
end Lambek
