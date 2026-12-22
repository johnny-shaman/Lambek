import Lambek.Lean2Sign.EightyEighthSlice
import Lambek.TwoHundredSecondSlice

-- Lean2Sign, eighty-ninth slice (2026-12-23)
-- Pack-plus-id skeleton returns.
-- 326-line lexer.sn unread 66 to 62.
namespace Lambek
namespace Lean2Sign

/-- Read the pack-plus-id definition. -/
def readPackPlusId (lines : List String) : Option String :=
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
          toks :: tab :: bk :: ntab :: acc :: rest :: id :: "=>" ::
          o :: toks2 :: tab2 :: bk2 :: ntab2 :: acc2 :: rest2 ::
          id2 :: [] =>
          if openName == o && toks == toks2 && tab == tab2 &&
              bk == bk2 && ntab == ntab2 && acc == acc2 &&
              rest == rest2 && id == id2 && isVarTok name &&
              openName.endsWith "_open" then
            some s!"{name} : [[~{toks}] [~{tab}] [~{bk}] {ntab} {acc} [~{rest}]] {id} ?\n\t{(openName.take (openName.length - 5)).toString} {toks} {tab} {bk} {ntab} {acc} {rest} {id}"
          else none
      | _, _ => none
  | _ => none

/-- The reader with pack-plus-id chains. -/
def lean2signPackPlusIdFull (text : String) :
    Except String String :=
  if text.contains "unread" && text.contains "_open" then
    .error "lean2sign: unread axiom present"
  else
    let lines := text.splitOn "\n"
    match lines with
    | _ :: _ :: _ :: rest =>
        match readPackPlusId rest with
        | some s => .ok (s ++ "\n")
        | none => lean2signPackCounterFull text
    | _ => lean2signPackCounterFull text

theorem pack_plus_id_skeleton_returns :
    lean2signPackPlusIdFull (transpileFileEntrance
        "lexStrEmit : [[~toks] [~tab] [~bk] ntab acc [~rest]] id ?\n\tid = -1 : lexGo [[[6, ntab + 1], toks], [acc, tab], bk, ntab + 1, rest]\n\tlexGo [[[6, id], toks], tab, bk, ntab, rest]\n")
      = .ok "lexStrEmit : [[~toks] [~tab] [~bk] ntab acc [~rest]] id ?\n\tlexStrEmit_branch toks tab bk ntab acc rest id\n"
    := by native_decide

end Lean2Sign
end Lambek
