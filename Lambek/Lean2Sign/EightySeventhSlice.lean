import Lambek.Lean2Sign.EightySixthSlice
import Lambek.TwoHundredthSlice

-- Lean2Sign, eighty-seventh slice (2026-12-23)
-- Lex-disp skeleton returns. 326-line
-- lexer.sn unread 95 to 82.
namespace Lambek
namespace Lean2Sign

/-- Read the lex-disp definition. -/
def readLexDisp (lines : List String) : Option String :=
  match lines with
  | ax :: defn :: _ =>
      let atoks := tokenize 10000 ax.toList
      let dt := tokenize 10000 defn.toList
      match atoks, dt with
      | "axiom" :: openName :: _,
        "def" :: name :: ":" :: "List" :: "Int" :: "→" :: "List" ::
          "Int" :: "→" :: "List" :: "Int" :: "→" :: "Int" :: "→" ::
          "List" :: "Int" :: "→" :: "Int" :: "→" :: "List" ::
          "Int" :: ":=" :: "fun" :: toks :: tab :: bk :: ntab ::
          rest :: n :: "=>" :: o :: toks2 :: tab2 :: bk2 ::
          ntab2 :: rest2 :: n2 :: [] =>
          if openName == o &&
              [toks2].all (· == toks) && [tab2].all (· == tab) &&
              [bk2].all (· == bk) && [ntab2].all (· == ntab) &&
              [rest2].all (· == rest) && n == n2 &&
              isVarTok name && openName.endsWith "_open" then
            some s!"{name} : [[~{toks}] [~{tab}] [~{bk}] {ntab} [~{rest}]] {n} ?\n\t{(openName.take (openName.length - 5)).toString} {toks} {tab} {bk} {ntab} {rest} {n}"
          else none
      | _, _ => none
  | _ => none

/-- The reader with lex-disp chains. -/
def lean2signLexDispFull (text : String) :
    Except String String :=
  if text.contains "unread" && text.contains "_open" then
    .error "lean2sign: unread axiom present"
  else
    let lines := text.splitOn "\n"
    match lines with
    | _ :: _ :: _ :: rest =>
        match readLexDisp rest with
        | some s => .ok (s ++ "\n")
        | none => lean2signLexGoFull text
    | _ => lean2signLexGoFull text

theorem lex_disp_skeleton_returns :
    lean2signLexDispFull (transpileFileEntrance
        "lexDisp : [[~toks] [~tab] [~bk] ntab [~rest]] n ?\n\tn = 0u0A : lexNl [toks, tab, bk, ntab, 0, tailC rest]\n\tn <= 0u20 : lexGo [toks, tab, bk, ntab, tailC rest]\n\tlexGo [toks, tab, bk, ntab, tailC rest]\n")
      = .ok "lexDisp : [[~toks] [~tab] [~bk] ntab [~rest]] n ?\n\tlexDisp_branch toks tab bk ntab rest n\n"
    := by native_decide

end Lean2Sign
end Lambek
