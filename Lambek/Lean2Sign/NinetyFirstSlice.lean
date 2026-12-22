import Lambek.Lean2Sign.NinetiethSlice
import Lambek.TwoHundredFourthSlice

-- Lean2Sign, ninety-first slice (2026-12-23)
-- Lex-zero skeleton returns.
-- 326-line lexer.sn unread 59 to 54.
namespace Lambek
namespace Lean2Sign

/-- Read the lex-zero definition. -/
def readLexZero (lines : List String) : Option String :=
  match lines with
  | ax :: defn :: _ =>
      let atoks := tokenize 10000 ax.toList
      let dt := tokenize 10000 defn.toList
      match atoks, dt with
      | "axiom" :: openName :: _,
        "def" :: name :: ":" :: "List" :: "Int" :: "→" :: "List" ::
          "Int" :: "→" :: "List" :: "Int" :: "→" :: "Int" :: "→" ::
          "List" :: "Int" :: "→" :: "List" :: "Int" :: ":=" ::
          "fun" :: toks :: tab :: bk :: ntab :: rest :: "=>" ::
          o :: toks2 :: tab2 :: bk2 :: ntab2 :: rest2 :: [] =>
          if openName == o && toks == toks2 && tab == tab2 &&
              bk == bk2 && ntab == ntab2 && rest == rest2 &&
              isVarTok name && openName.endsWith "_open" then
            some s!"{name} : [[~{toks}] [~{tab}] [~{bk}] {ntab} [~{rest}]] ?\n\t{(openName.take (openName.length - 5)).toString} {toks} {tab} {bk} {ntab} {rest}"
          else none
      | _, _ => none
  | _ => none

/-- The reader with lex-zero chains. -/
def lean2signLexZeroFull (text : String) :
    Except String String :=
  if text.contains "unread" && text.contains "_open" then
    .error "lean2sign: unread axiom present"
  else
    let lines := text.splitOn "\n"
    match lines with
    | _ :: _ :: _ :: rest =>
        match readLexZero rest with
        | some s => .ok (s ++ "\n")
        | none => lean2signLexFloatFull text
    | _ => lean2signLexFloatFull text

theorem lex_zero_skeleton_returns :
    lean2signLexZeroFull (transpileFileEntrance
        "lexZero : [[~toks] [~tab] [~bk] ntab [~rest]] ?\n\t(tailC rest) ' 0 = 0u75 : lexU [toks, tab, bk, ntab, 0, 0, tailC (tailC rest)]\n\t(tailC rest) ' 0 = 0u72 : lexW [toks, tab, bk, ntab, 0, 0, 16, 0u72, 0, tailC (tailC rest)]\n\tlexNum [toks, tab, bk, ntab, 0, rest]\n")
      = .ok "lexZero : [[~toks] [~tab] [~bk] ntab [~rest]] ?\n\tlexZero_branch toks tab bk ntab rest\n"
    := by native_decide

end Lean2Sign
end Lambek
