import Lambek.Lean2Sign.HundredthSlice
import Lambek.TwoHundredFourteenthSlice

-- Lean2Sign, hundred-first slice (2026-12-23)
-- Lex-finish skeleton returns.
-- 332-line lexer.sn unread 24 to 21.
namespace Lambek
namespace Lean2Sign

/-- Read the lex-finish definition. -/
def readLexFinish (lines : List String) :
    Option String :=
  match lines with
  | ax :: defn :: _ =>
      let atoks := tokenize 10000 ax.toList
      let dt := tokenize 10000 defn.toList
      match atoks, dt with
      | "axiom" :: openName :: _,
        "def" :: name :: ":" :: "List" :: "Int" :: "→" :: "List" ::
          "Int" :: "→" :: "List" :: "Int" :: "→" :: "Int" :: "→" ::
          "List" :: "Int" :: "→" :: "List" :: "Int" :: ":=" ::
          "fun" :: rt :: tab :: bk :: ntab :: tl :: "=>" :: o ::
          rt2 :: tab2 :: bk2 :: ntab2 :: tl2 :: [] =>
          if openName == o && rt == rt2 && tab == tab2 &&
              bk == bk2 && ntab == ntab2 && tl == tl2 &&
              isVarTok name && openName.endsWith "_open" then
            some s!"{name} : [[~{rt}] [~{tab}] [~{bk}] {ntab} ~{tl}] ?\n\t{(openName.take (openName.length - 5)).toString} {rt} {tab} {bk} {ntab} {tl}"
          else none
      | _, _ => none
  | _ => none

/-- The reader with lex-finish. -/
def lean2signLexFinishFull (text : String) :
    Except String String :=
  if text.contains "unread" && text.contains "_open" then
    .error "lean2sign: unread axiom present"
  else
    let lines := text.splitOn "\n"
    match lines with
    | _ :: _ :: _ :: rest =>
        match readLexFinish rest with
        | some s => .ok (s ++ "\n")
        | none => lean2signWideSeatFull text
    | _ => lean2signWideSeatFull text

theorem lex_finish_skeleton_returns :
    lean2signLexFinishFull (transpileFileEntrance
        "lexFinish : [[~rt] [~tab] [~bk] ntab ~tl] ?\n\tntab = 0 : [revCons rt, noTab, 0]\n\t[revCons rt, revCons tab, 0]\n")
      = .ok "lexFinish : [[~rt] [~tab] [~bk] ntab ~tl] ?\n\tlexFinish_branch rt tab bk ntab tl\n"
    := by native_decide

end Lean2Sign
end Lambek
