import Lambek.Lean2Sign.EightySeventhSlice
import Lambek.TwoHundredFirstSlice

-- Lean2Sign, eighty-eighth slice (2026-12-23)
-- Pack-counter skeleton returns.
-- 326-line lexer.sn unread 82 to 66.
namespace Lambek
namespace Lean2Sign

/-- Read the pack-counter definition. -/
def readPackCounter (lines : List String) : Option String :=
  match lines with
  | ax :: defn :: _ =>
      let atoks := tokenize 10000 ax.toList
      let dt := tokenize 10000 defn.toList
      match atoks, dt with
      | "axiom" :: openName :: _,
        "def" :: name :: ":" :: "List" :: "Int" :: "→" :: "List" ::
          "Int" :: "→" :: "List" :: "Int" :: "→" :: "Int" :: "→" ::
          "Int" :: "→" :: "List" :: "Int" :: "→" :: "List" ::
          "Int" :: ":=" :: "fun" :: toks :: tab :: bk :: ntab ::
          m :: rest :: "=>" :: o :: toks2 :: tab2 :: bk2 ::
          ntab2 :: m2 :: rest2 :: [] =>
          if openName == o && toks == toks2 && tab == tab2 &&
              bk == bk2 && ntab == ntab2 && m == m2 &&
              rest == rest2 && isVarTok name &&
              openName.endsWith "_open" then
            some s!"{name} : [[~{toks}] [~{tab}] [~{bk}] {ntab} {m} [~{rest}]] ?\n\t{(openName.take (openName.length - 5)).toString} {toks} {tab} {bk} {ntab} {m} {rest}"
          else none
      | _, _ => none
  | _ => none

/-- The reader with pack-counter chains. -/
def lean2signPackCounterFull (text : String) :
    Except String String :=
  if text.contains "unread" && text.contains "_open" then
    .error "lean2sign: unread axiom present"
  else
    let lines := text.splitOn "\n"
    match lines with
    | _ :: _ :: _ :: rest =>
        match readPackCounter rest with
        | some s => .ok (s ++ "\n")
        | none => lean2signLexDispFull text
    | _ => lean2signLexDispFull text

theorem pack_counter_skeleton_returns :
    lean2signPackCounterFull (transpileFileEntrance
        "lexNl : [[~toks] [~tab] [~bk] ntab m [~rest]] ?\n\trest ' 0 = 0u09 : lexNl [toks, tab, bk, ntab, m + 1, tailC rest]\n\tlexGo [[[5, m], [[4, 0], toks]], tab, bk, ntab, rest]\n")
      = .ok "lexNl : [[~toks] [~tab] [~bk] ntab m [~rest]] ?\n\tlexNl_branch toks tab bk ntab m rest\n"
    := by native_decide

end Lean2Sign
end Lambek
