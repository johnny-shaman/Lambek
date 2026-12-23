import Lambek.Lean2Sign.HundredThirdSlice
import Lambek.TwoHundredSeventeenthSlice

-- Lean2Sign, hundred-fourth slice (2026-12-23)
-- Entry-hash skeleton returns.
-- 332-line lexer.sn unread 17 to 15.
namespace Lambek
namespace Lean2Sign

/-- Read the entry-hash definition. -/
def readEntryHash (lines : List String) :
    Option String :=
  match lines with
  | ax :: defn :: _ =>
      let atoks := tokenize 10000 ax.toList
      let dt := tokenize 10000 defn.toList
      match atoks, dt with
      | "axiom" :: openName :: _,
        "def" :: name :: ":" :: "List" :: "Int" :: "→" ::
          "List" :: "Int" :: ":=" :: "fun" :: s :: "=>" ::
          o :: s2 :: [] =>
          if openName == o && s == s2 && isVarTok name &&
              openName.endsWith "_open" then
            some s!"#{name} : [~{s}] ?\n\t{(openName.take (openName.length - 5)).toString} {s}"
          else none
      | _, _ => none
  | _ => none

/-- The reader with entry hashes. -/
def lean2signEntryHashFull (text : String) :
    Except String String :=
  if text.contains "unread" && text.contains "_open" then
    .error "lean2sign: unread axiom present"
  else
    let lines := text.splitOn "\n"
    match lines with
    | _ :: _ :: _ :: rest =>
        match readEntryHash rest with
        | some s => .ok (s ++ "\n")
        | none => lean2signLexStrEmitRevFull text
    | _ => lean2signLexStrEmitRevFull text

theorem entry_hash_skeleton_returns :
    lean2signEntryHashFull (transpileFileEntrance
        "#lexAll : [~s] ?\n\tlexFinish (lexGo [[[5, 0], [[0, 0], 0]], noTab, bkOf noTab, 0, convAll s])\n")
      = .ok "#lexAll : [~s] ?\n\tlexAll_branch s\n"
    := by native_decide

end Lean2Sign
end Lambek
