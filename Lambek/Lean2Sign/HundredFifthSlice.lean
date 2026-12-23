import Lambek.Lean2Sign.HundredFourthSlice
import Lambek.TwoHundredEighteenthSlice

-- Lean2Sign, hundred-fifth slice (2026-12-23)
-- Lex-from-go skeleton returns.
-- 332-line lexer.sn unread 15 to 11.
namespace Lambek
namespace Lean2Sign

/-- Read the lex-from-go definition. -/
def readLexFromGo (lines : List String) :
    Option String :=
  match lines with
  | ax :: defn :: _ =>
      let atoks := tokenize 10000 ax.toList
      let dt := tokenize 10000 defn.toList
      match atoks, dt with
      | "axiom" :: openName :: _,
        "def" :: name :: ":" :: "List" :: "Int" :: "→" :: "List" ::
          "Int" :: "→" :: "Int" :: "→" :: "List" :: "Int" :: ":=" ::
          "fun" :: codes :: tab :: ntab :: "=>" :: o :: codes2 ::
          tab2 :: ntab2 :: [] =>
          if openName == o && codes == codes2 && tab == tab2 &&
              ntab == ntab2 && isVarTok name &&
              openName.endsWith "_open" then
            some s!"{name} : [~{codes}] [~{tab}] {ntab} ?\n\t{(openName.take (openName.length - 5)).toString} {codes} {tab} {ntab}"
          else none
      | _, _ => none
  | _ => none

/-- The reader with lex-from-go. -/
def lean2signLexFromGoFull (text : String) :
    Except String String :=
  if text.contains "unread" && text.contains "_open" then
    .error "lean2sign: unread axiom present"
  else
    let lines := text.splitOn "\n"
    match lines with
    | _ :: _ :: _ :: rest =>
        match readLexFromGo rest with
        | some s => .ok (s ++ "\n")
        | none => lean2signEntryHashFull text
    | _ => lean2signEntryHashFull text

theorem lex_from_go_skeleton_returns :
    lean2signLexFromGoFull (transpileFileEntrance
        "lexFromGo : [~codes] [~tab] ntab ?\n\tntab = 0 : lexFinish (lexGo [[[5, 0], [[0, 0], 0]], noTab, bkOf tab, 0, codes])\n\tlexFinish (lexGo [[[5, 0], [[0, 0], 0]], revCons tab, bkOf tab, ntab, codes])\n")
      = .ok "lexFromGo : [~codes] [~tab] ntab ?\n\tlexFromGo_branch codes tab ntab\n"
    := by native_decide

end Lean2Sign
end Lambek
