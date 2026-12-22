import Lambek.Lean2Sign.FiftySecondSlice
import Lambek.HundredSixtyFifthSlice

-- Lean2Sign, fifty-third slice (2026-12-22)
-- The hash definition returns. Lambek's
-- hundred-and-sixty-fifth slice reads
-- `#convAll : [~s] ?` with body call
-- `convGo s`; the call opens by name as
-- `convGo_open`. The hash is dropped in
-- emission; the reader writes the canonical
-- hash form back. On `lexer.sn` unread
-- axioms fell to 76 and a second definition
-- appeared.
namespace Lambek
namespace Lean2Sign

/-- Read a hash definition from its two lines. -/
def readHashDef (ax defn : String) : Option String :=
  let atoks := tokenize 10000 ax.toList
  let dtoks := tokenize 10000 defn.toList
  match atoks, dtoks with
  | "axiom" :: openName :: ":" :: "List" :: "Int" :: "→" ::
      "List" :: "Int" :: [],
    "def" :: name :: ":" :: "List" :: "Int" :: "→" :: "List" ::
      "Int" :: ":=" :: "fun" :: s :: "=>" :: openName2 :: s2 :: [] =>
      if openName == openName2 && s == s2 && isVarTok name &&
          openName.endsWith "_open" then
        some s!"#{name} : [~{s}] ?\n\t{(openName.take (openName.length - 5)).toString} {s}"
      else none
  | _, _ => none

/-- The reader with hash definitions. -/
def lean2signHashFull (text : String) :
    Except String String :=
  let lines := text.splitOn "\n"
  match lines with
  | _ :: _ :: _ :: ax :: defn :: rest =>
      match readHashDef ax defn with
      | some s =>
          (lean2signMultiSeatFull
            ("import Lambek\nopen Lambek\nnamespace Signet\n" ++
              "\n".intercalate rest)).map (s ++ "\n" ++ ·)
      | none => lean2signMultiSeatFull text
  | _ => lean2signMultiSeatFull text

theorem hash_definition_returns :
    lean2signHashFull (transpileFileEntrance
        "#convAll : [~s] ?\n\tconvGo s\n")
      = .ok "#convAll : [~s] ?\n\tconvGo s\n"
    := by native_decide

end Lean2Sign
end Lambek
