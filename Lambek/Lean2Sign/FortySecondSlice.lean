import Lambek.Lean2Sign.FortyFirstSlice
import Lambek.HundredFiftyFourthSlice

-- Lean2Sign, forty-second slice (2026-12-22)
-- The named map mark returns. Lambek's
-- hundred-and-fifty-fourth slice reads
-- `[double,] 1 2 = [2, 4]`:
--   `theorem sequence0 : (List.map double [1, 2]) = [2, 4]`
-- The name stays in the emit, so the mark
-- writes back as written.
namespace Lambek
namespace Lean2Sign

/-- Read a named-map line. -/
def readNamedMapLine (line : String) :
    Except String (Option String) :=
  let toks := collapseTypedVoid (tokenize 10000 line.toList)
  match toks with
  | "theorem" :: _name :: ":" :: "(" :: "List" :: "." :: "map" ::
      f :: "[" :: rest =>
      if isVarTok f then
        match parseNumList ("[" :: rest) with
        | some (nums, ")" :: "=" :: _rhs) =>
            .ok (some s!"[{f},] {String.intercalate " " nums}")
        | _ => .ok none
      else .ok none
  | _ => .ok none

/-- The reader with the named map mark. -/
def lean2signNamedMapFull (text : String) :
    Except String String :=
  let lines := text.splitOn "\n"
  if lines.all (fun l =>
      (readNamedMapLine l).toOption.join.isNone) then
    lean2signOperatorsFull text
  else
    lines.foldlM
      (fun acc line =>
        match readNamedMapLine line with
        | .ok (some s) => .ok (acc ++ s ++ "\n")
        | .ok none =>
            if line == "import Lambek" || line == "open Lambek" ||
                line == "namespace Signet" || line == "end Signet" ||
                line == "" then
              .ok acc
            else
              (lean2signOperatorsFull
                ("import Lambek\nopen Lambek\nnamespace Signet\n" ++
                  line ++ "\nend Signet\n")).map (acc ++ ·)
        | .error e => .error e)
      ""

theorem named_map_returns :
    lean2signNamedMapFull (transpileFileEntrance
        "double : x ? x * 2\n[double,] 1 2\n")
      = .ok "double : x ? x * 2\n[double,] 1 2\n"
    := by native_decide

theorem named_map_full_keeps_earlier :
    lean2signNamedMapFull (transpileFileEntrance "half : 3/4\n")
      = .ok "half : 3/4\n"
    := by native_decide

end Lean2Sign
end Lambek
