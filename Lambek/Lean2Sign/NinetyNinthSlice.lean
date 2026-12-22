import Lambek.Lean2Sign.NinetyEighthSlice
import Lambek.TwoHundredTwelfthSlice

-- Lean2Sign, ninety-ninth slice (2026-12-23)
-- Lex-emit-go skeleton returns.
-- 332-line lexer.sn unread 29 to 25.
namespace Lambek
namespace Lean2Sign

/-- Read the lex-emit-go definition. -/
def readLexEmitGo (lines : List String) :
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
          "Int" :: "→" :: "List" :: "Int" :: ":=" :: "fun" ::
          toks :: tab :: bk :: ntab :: acc :: rest :: id ::
          "=>" :: o :: toks2 :: tab2 :: bk2 :: ntab2 :: acc2 ::
          rest2 :: id2 :: [] =>
          if openName == o && toks == toks2 && tab == tab2 &&
              bk == bk2 && ntab == ntab2 && acc == acc2 &&
              rest == rest2 && id == id2 && isVarTok name &&
              openName.endsWith "_open" then
            some s!"{name} : [[~{toks}] [~{tab}] [~{bk}] {ntab} [~{acc}] [~{rest}]] {id} ?\n\t{(openName.take (openName.length - 5)).toString} {toks} {tab} {bk} {ntab} {acc} {rest} {id}"
          else none
      | _, _ => none
  | _ => none

/-- The reader with lex-emit-go. -/
def lean2signLexEmitGoFull (text : String) :
    Except String String :=
  if text.contains "unread" && text.contains "_open" then
    .error "lean2sign: unread axiom present"
  else
    let lines := text.splitOn "\n"
    match lines with
    | _ :: _ :: _ :: rest =>
        match readLexEmitGo rest with
        | some s => .ok (s ++ "\n")
        | none => lean2signLexEmitRevFull text
    | _ => lean2signLexEmitRevFull text

theorem lex_emit_go_skeleton_returns :
    lean2signLexEmitGoFull (transpileFileEntrance
        "lexEmitGo : [[~toks] [~tab] [~bk] ntab [~acc] [~rest]] id ?\n\tid = -1 & ntab = 0 : lexGo [[[2, 1], toks], [acc, 0], bkPut bk ((headW acc) % 64) [1, acc], 1, rest]\n\tid = -1 : lexGo [[[2, ntab + 1], toks], [acc, tab], bkPut bk ((headW acc) % 64) [ntab + 1, acc], ntab + 1, rest]\n\tlexGo [[[2, id], toks], tab, bk, ntab, rest]\n")
      = .ok "lexEmitGo : [[~toks] [~tab] [~bk] ntab [~acc] [~rest]] id ?\n\tlexEmitGo_branch toks tab bk ntab acc rest id\n"
    := by native_decide

end Lean2Sign
end Lambek
