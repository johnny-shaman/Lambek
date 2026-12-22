import Lambek.Lean2Sign.NinetySeventhSlice
import Lambek.TwoHundredEleventhSlice

-- Lean2Sign, ninety-eighth slice (2026-12-23)
-- Lex-emit-rev skeleton returns.
-- 332-line lexer.sn unread 30 to 29.
namespace Lambek
namespace Lean2Sign

/-- Read the lex-emit-rev definition. -/
def readLexEmitRev (lines : List String) :
    Option String :=
  match lines with
  | ax :: defn :: _ =>
      let atoks := tokenize 10000 ax.toList
      let dt := tokenize 10000 defn.toList
      match atoks, dt with
      | "axiom" :: openName :: _,
        "def" :: name :: ":" :: "List" :: "Int" :: "→" :: "List" ::
          "Int" :: "→" :: "List" :: "Int" :: "→" :: "Int" :: "→" ::
          "List" :: "Int" :: "→" :: "List" :: "Int" :: "→" ::
          "List" :: "Int" :: ":=" :: "fun" :: toks :: tab :: bk ::
          ntab :: rest :: acc :: "=>" :: o :: toks2 :: tab2 ::
          bk2 :: ntab2 :: rest2 :: acc2 :: [] =>
          if openName == o && toks == toks2 && tab == tab2 &&
              bk == bk2 && ntab == ntab2 && rest == rest2 &&
              acc == acc2 && isVarTok name &&
              openName.endsWith "_open" then
            some s!"{name} : [[~{toks}] [~{tab}] [~{bk}] {ntab} [~{rest}]] [~{acc}] ?\n\t{(openName.take (openName.length - 5)).toString} {toks} {tab} {bk} {ntab} {rest} {acc}"
          else none
      | _, _ => none
  | _ => none

/-- The reader with lex-emit-rev. -/
def lean2signLexEmitRevFull (text : String) :
    Except String String :=
  if text.contains "unread" && text.contains "_open" then
    .error "lean2sign: unread axiom present"
  else
    let lines := text.splitOn "\n"
    match lines with
    | _ :: _ :: _ :: rest =>
        match readLexEmitRev rest with
        | some s => .ok (s ++ "\n")
        | none => lean2signNamePackFull text
    | _ => lean2signNamePackFull text

theorem lex_emit_rev_skeleton_returns :
    lean2signLexEmitRevFull (transpileFileEntrance
        "lexEmitRev : [[~toks] [~tab] [~bk] ntab [~rest]] [~acc] ?\n\tlexEmitGo [toks, tab, bk, ntab, acc, rest] findBk bk acc\n")
      = .ok "lexEmitRev : [[~toks] [~tab] [~bk] ntab [~rest]] [~acc] ?\n\tlexEmitRev_branch toks tab bk ntab rest acc\n"
    := by native_decide

end Lean2Sign
end Lambek
