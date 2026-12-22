import Lambek.Lean2Sign.FiftyFirstSlice
import Lambek.HundredSixtyFourthSlice

-- Lean2Sign, fifty-second slice (2026-12-22)
-- Multi-seat definitions return. Lambek's
-- hundred-and-sixty-fourth slice reads
-- `convBlock : [~b] [~tl] ?` with tab body;
-- emit is two List seats. On `lexer.sn`
-- unread stayed 78: real bodies are calls
-- and guards, not a bare seat yet.
namespace Lambek
namespace Lean2Sign

/-- Read a two-spread-seat definition or call. -/
def readMultiSeatLine (line : String) :
    Except String (Option String) :=
  let toks := collapseTypedVoid (tokenize 10000 line.toList)
  match toks with
  | "def" :: name :: ":" :: "List" :: "Int" :: "→" :: "List" ::
      "Int" :: "→" :: "List" :: "Int" :: ":=" :: "fun" :: a :: b ::
      "=>" :: body :: [] =>
      if isVarTok name && isVarTok a && isVarTok b &&
          (body == a || body == b) then
        .ok (some s!"{name} : [~{a}] [~{b}] ?\n\t{body}")
      else .ok none
  | "theorem" :: _ :: ":" :: "(" :: name :: "[" :: rest =>
      match parseNumList ("[" :: rest) with
      | some (xs, "[" :: rest2) =>
          match parseNumList ("[" :: rest2) with
          | some (ys, ")" :: "=" :: "[" :: rest3) =>
              match parseNumList ("[" :: rest3) with
              | some (_, ":=" :: "rfl" :: []) =>
                  if isVarTok name then
                    .ok (some s!"{name} [{" ".intercalate xs}] [{" ".intercalate ys}]")
                  else .ok none
              | _ => .ok none
          | _ => .ok none
      | _ => .ok none
  | _ => .ok none

/-- The reader with multi-seat definitions. -/
def lean2signMultiSeatFull (text : String) :
    Except String String :=
  let lines := text.splitOn "\n"
  if lines.all (fun l =>
      (readMultiSeatLine l).toOption.join.isNone) then
    lean2signCharChainFull text
  else
    lines.foldlM
      (fun acc line =>
        match readMultiSeatLine line with
        | .ok (some s) => .ok (acc ++ s ++ "\n")
        | .ok none =>
            if line == "import Lambek" || line == "open Lambek" ||
                line == "namespace Signet" || line == "end Signet" ||
                line == "" then
              .ok acc
            else
              (lean2signCharChainFull
                ("import Lambek\nopen Lambek\nnamespace Signet\n" ++
                  line ++ "\nend Signet\n")).map (acc ++ ·)
        | .error e => .error e)
      ""

theorem multi_seat_returns :
    lean2signMultiSeatFull (transpileFileEntrance
        "convBlock : [~b] [~tl] ?\n\tb\nconvBlock [1 2] [3]\n")
      = .ok "convBlock : [~b] [~tl] ?\n\tb\nconvBlock [1 2] [3]\n"
    := by native_decide

end Lean2Sign
end Lambek
