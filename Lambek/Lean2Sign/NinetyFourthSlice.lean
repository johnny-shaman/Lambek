import Lambek.Lean2Sign.NinetyThirdSlice
import Lambek.TwoHundredSeventhSlice

-- Lean2Sign, ninety-fourth slice (2026-12-23)
-- Lex-u skeleton returns.
-- 326-line lexer.sn unread 50 to 43.
namespace Lambek
namespace Lean2Sign

/-- Read the lex-u definition. -/
def readLexU (lines : List String) : Option String :=
  match lines with
  | ax :: defn :: _ =>
      let atoks := tokenize 10000 ax.toList
      let dt := tokenize 10000 defn.toList
      match atoks, dt with
      | "axiom" :: openName :: _,
        "def" :: name :: ":" :: "List" :: "Int" :: "→" :: "List" ::
          "Int" :: "→" :: "List" :: "Int" :: "→" :: "Int" :: "→" ::
          "Int" :: "→" :: "Int" :: "→" :: "List" :: "Int" :: "→" ::
          "List" :: "Int" :: ":=" :: "fun" :: toks :: tab :: bk ::
          ntab :: m :: nd :: rest :: "=>" :: o :: toks2 :: tab2 ::
          bk2 :: ntab2 :: m2 :: nd2 :: rest2 :: [] =>
          if openName == o && toks == toks2 && tab == tab2 &&
              bk == bk2 && ntab == ntab2 && m == m2 && nd == nd2 &&
              rest == rest2 && isVarTok name &&
              openName.endsWith "_open" then
            some s!"{name} : [[~{toks}] [~{tab}] [~{bk}] {ntab} {m} {nd} [~{rest}]] ?\n\t{(openName.take (openName.length - 5)).toString} {toks} {tab} {bk} {ntab} {m} {nd} {rest}"
          else none
      | _, _ => none
  | _ => none

/-- The reader with lex-u chains. -/
def lean2signLexUFull (text : String) :
    Except String String :=
  if text.contains "unread" && text.contains "_open" then
    .error "lean2sign: unread axiom present"
  else
    let lines := text.splitOn "\n"
    match lines with
    | _ :: _ :: _ :: rest =>
        match readLexU rest with
        | some s => .ok (s ++ "\n")
        | none => lean2signDigValFull text
    | _ => lean2signDigValFull text

theorem lex_u_skeleton_returns :
    lean2signLexUFull (transpileFileEntrance
        "lexU : [[~toks] [~tab] [~bk] ntab m nd [~rest]] ?\n\trest ' 1 :\n\t\t(hexVal (rest ' 0)) >= 0 : lexU [toks, tab, bk, ntab, m * 16 + (hexVal (rest ' 0)), nd + 1, tailC rest]\n\t\tnd >= 1 : lexGo [[[7, m], toks], tab, bk, ntab, rest]\n\tlexName [[[1, 0], toks], tab, bk, ntab, [0u75, 0], rest]\n")
      = .ok "lexU : [[~toks] [~tab] [~bk] ntab m nd [~rest]] ?\n\tlexU_branch toks tab bk ntab m nd rest\n"
    := by native_decide

end Lean2Sign
end Lambek
