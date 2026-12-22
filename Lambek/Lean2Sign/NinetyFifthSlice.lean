import Lambek.Lean2Sign.NinetyFourthSlice
import Lambek.TwoHundredEighthSlice

-- Lean2Sign, ninety-fifth slice (2026-12-23)
-- Lex-w skeleton returns. File is now
-- 332 lines; unread 38.
namespace Lambek
namespace Lean2Sign

/-- Read the lex-w definition. -/
def readLexW (lines : List String) : Option String :=
  match lines with
  | ax :: defn :: _ =>
      let atoks := tokenize 10000 ax.toList
      let dt := tokenize 10000 defn.toList
      match atoks, dt with
      | "axiom" :: openName :: _,
        "def" :: name :: ":" :: "List" :: "Int" :: "→" :: "List" ::
          "Int" :: "→" :: "List" :: "Int" :: "→" :: "Int" :: "→" ::
          "Int" :: "→" :: "Int" :: "→" :: "Int" :: "→" :: "Int" ::
          "→" :: "Int" :: "→" :: "List" :: "Int" :: "→" ::
          "List" :: "Int" :: ":=" :: "fun" :: toks :: tab :: bk ::
          ntab :: hi :: lo :: base :: letter :: nd :: rest ::
          "=>" :: o :: toks2 :: tab2 :: bk2 :: ntab2 :: hi2 ::
          lo2 :: base2 :: letter2 :: nd2 :: rest2 :: [] =>
          if openName == o && toks == toks2 && tab == tab2 &&
              bk == bk2 && ntab == ntab2 && hi == hi2 &&
              lo == lo2 && base == base2 && letter == letter2 &&
              nd == nd2 && rest == rest2 && isVarTok name &&
              openName.endsWith "_open" then
            some s!"{name} : [[~{toks}] [~{tab}] [~{bk}] {ntab} {hi} {lo} {base} {letter} {nd} [~{rest}]] ?\n\t{(openName.take (openName.length - 5)).toString} {toks} {tab} {bk} {ntab} {hi} {lo} {base} {letter} {nd} {rest}"
          else none
      | _, _ => none
  | _ => none

/-- The reader with lex-w chains. -/
def lean2signLexWFull (text : String) :
    Except String String :=
  if text.contains "unread" && text.contains "_open" then
    .error "lean2sign: unread axiom present"
  else
    let lines := text.splitOn "\n"
    match lines with
    | _ :: _ :: _ :: rest =>
        match readLexW rest with
        | some s => .ok (s ++ "\n")
        | none => lean2signLexUFull text
    | _ => lean2signLexUFull text

theorem lex_w_skeleton_returns :
    lean2signLexWFull (transpileFileEntrance
        "lexW : [[~toks] [~tab] [~bk] ntab hi lo base letter nd [~rest]] ?\n\trest ' 1 :\n\t\t(digVal base (rest ' 0)) >= 0 : lexW [toks, tab, bk, ntab, wHi hi lo base digVal base (rest ' 0), wLo lo base digVal base (rest ' 0), base, letter, nd + 1, tailC rest]\n\t\tnd >= 1 : lexGo [[[8, lo, hi], toks], tab, bk, ntab, rest]\n\tlexName [[[1, 0], toks], tab, bk, ntab, [letter, 0], rest]\n")
      = .ok "lexW : [[~toks] [~tab] [~bk] ntab hi lo base letter nd [~rest]] ?\n\tlexW_branch toks tab bk ntab hi lo base letter nd rest\n"
    := by native_decide

end Lean2Sign
end Lambek
