import Lambek.Lean2Sign.EightyFifthSlice
import Lambek.HundredNinetyNinthSlice

-- Lean2Sign, eighty-sixth slice (2026-12-23)
-- Lex-go skeleton returns. 326-line
-- lexer.sn unread 98 to 95.
namespace Lambek
namespace Lean2Sign

/-- Read the lex-go definition. -/
def readLexGo (lines : List String) : Option String :=
  match lines with
  | ax1 :: ax2 :: defn :: _ =>
      let a1 := tokenize 10000 ax1.toList
      let a2 := tokenize 10000 ax2.toList
      let dt := tokenize 10000 defn.toList
      match a1, a2, dt with
      | "axiom" :: open1 :: _,
        "axiom" :: open2 :: _,
        "def" :: name :: ":" :: "List" :: "Int" :: "→" :: "List" ::
          "Int" :: "→" :: "List" :: "Int" :: "→" :: "Int" :: "→" ::
          "List" :: "Int" :: "→" :: "List" :: "Int" :: ":=" ::
          "fun" :: toks :: tab :: bk :: ntab :: rest :: "=>" ::
          "if" :: idx :: "<" :: rest2 :: "." :: "length" ::
          "then" :: o1 :: toks2 :: tab2 :: bk2 :: ntab2 ::
          rest3 :: "else" :: o2 :: toks3 :: tab3 :: bk3 ::
          ntab3 :: rest4 :: [] =>
          if open1 == o1 && open2 == o2 &&
              [toks2, toks3].all (· == toks) &&
              [tab2, tab3].all (· == tab) &&
              [bk2, bk3].all (· == bk) &&
              [ntab2, ntab3].all (· == ntab) &&
              [rest2, rest3, rest4].all (· == rest) &&
              isVarTok name && isNumTok idx &&
              [open1, open2].all (·.endsWith "_open") then
            some s!"{name} : [[~{toks}] [~{tab}] [~{bk}] {ntab} [~{rest}]] ?\n\t{rest} ' {idx} : {(open1.take (open1.length - 5)).toString} {toks} {tab} {bk} {ntab} {rest}\n\t{(open2.take (open2.length - 5)).toString} {toks} {tab} {bk} {ntab} {rest}"
          else none
      | _, _, _ => none
  | _ => none

/-- The reader with lex-go guards. -/
def lean2signLexGoFull (text : String) :
    Except String String :=
  if text.contains "unread" && text.contains "_open" then
    .error "lean2sign: unread axiom present"
  else
    let lines := text.splitOn "\n"
    match lines with
    | _ :: _ :: _ :: rest =>
        match readLexGo rest with
        | some s => .ok (s ++ "\n")
        | none => lean2signBkEqFull text
    | _ => lean2signBkEqFull text

theorem lex_go_skeleton_returns :
    lean2signLexGoFull (transpileFileEntrance
        "lexGo : [[~toks] [~tab] [~bk] ntab [~rest]] ?\n\trest ' 1 : lexDisp [toks, tab, bk, ntab, rest] (rest ' 0)\n\t[toks, tab, bk, ntab, 0]\n")
      = .ok "lexGo : [[~toks] [~tab] [~bk] ntab [~rest]] ?\n\trest ' 1 : lexGo_branch toks tab bk ntab rest\n\tlexGo_fallback toks tab bk ntab rest\n"
    := by native_decide

end Lean2Sign
end Lambek
