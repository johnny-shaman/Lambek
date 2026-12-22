import Lambek.Lean2Sign.EightyNinthSlice
import Lambek.TwoHundredThirdSlice

-- Lean2Sign, ninetieth slice (2026-12-23)
-- Lex-float skeleton returns.
-- 326-line lexer.sn unread 62 to 59.
namespace Lambek
namespace Lean2Sign

/-- Read the lex-float definition. -/
def readLexFloat (lines : List String) : Option String :=
  match lines with
  | ax :: defn :: _ =>
      let atoks := tokenize 10000 ax.toList
      let dt := tokenize 10000 defn.toList
      match atoks, dt with
      | "axiom" :: openName :: _,
        "def" :: name :: ":" :: "List" :: "Int" :: "→" :: "List" ::
          "Int" :: "→" :: "List" :: "Int" :: "→" :: "Int" :: "→" ::
          "Int" :: "→" :: "Int" :: "→" :: "Int" :: "→" :: "List" ::
          "Int" :: "→" :: "List" :: "Int" :: ":=" :: "fun" ::
          toks :: tab :: bk :: ntab :: m :: f :: d :: rest ::
          "=>" :: o :: toks2 :: tab2 :: bk2 :: ntab2 :: m2 ::
          f2 :: d2 :: rest2 :: [] =>
          if openName == o && toks == toks2 && tab == tab2 &&
              bk == bk2 && ntab == ntab2 && m == m2 && f == f2 &&
              d == d2 && rest == rest2 && isVarTok name &&
              openName.endsWith "_open" then
            some s!"{name} : [[~{toks}] [~{tab}] [~{bk}] {ntab} {m} {f} {d} [~{rest}]] ?\n\t{(openName.take (openName.length - 5)).toString} {toks} {tab} {bk} {ntab} {m} {f} {d} {rest}"
          else none
      | _, _ => none
  | _ => none

/-- The reader with lex-float chains. -/
def lean2signLexFloatFull (text : String) :
    Except String String :=
  if text.contains "unread" && text.contains "_open" then
    .error "lean2sign: unread axiom present"
  else
    let lines := text.splitOn "\n"
    match lines with
    | _ :: _ :: _ :: rest =>
        match readLexFloat rest with
        | some s => .ok (s ++ "\n")
        | none => lean2signPackPlusIdFull text
    | _ => lean2signPackPlusIdFull text

theorem lex_float_skeleton_returns :
    lean2signLexFloatFull (transpileFileEntrance
        "lexFloat : [[~toks] [~tab] [~bk] ntab m f d [~rest]] ?\n\trest ' 1 & isDigit (rest ' 0) : lexFloat [toks, tab, bk, ntab, m, f * 10 + (rest ' 0 - 48), d + 1, tailC rest]\n\tlexGo [[[9, m, f, d], toks], tab, bk, ntab, rest]\n")
      = .ok "lexFloat : [[~toks] [~tab] [~bk] ntab m f d [~rest]] ?\n\tlexFloat_branch toks tab bk ntab m f d rest\n"
    := by native_decide

end Lean2Sign
end Lambek
