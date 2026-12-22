import Lambek.Lean2Sign.NinetySixthSlice
import Lambek.TwoHundredTenthSlice

-- Lean2Sign, ninety-seventh slice (2026-12-23)
-- Name pack skeletons return.
-- 332-line lexer.sn unread 36 to 30.
namespace Lambek
namespace Lean2Sign

/-- Read one pack-6 definition. -/
def readPack6 (ax defn : String) : Option String :=
  let atoks := tokenize 10000 ax.toList
  let dt := tokenize 10000 defn.toList
  match atoks, dt with
  | "axiom" :: openName :: _,
    "def" :: name :: ":" :: "List" :: "Int" :: "→" :: "List" ::
      "Int" :: "→" :: "List" :: "Int" :: "→" :: "Int" :: "→" ::
      "List" :: "Int" :: "→" :: "List" :: "Int" :: "→" ::
      "List" :: "Int" :: ":=" :: "fun" :: toks :: tab :: bk ::
      ntab :: acc :: rest :: "=>" :: o :: toks2 :: tab2 ::
      bk2 :: ntab2 :: acc2 :: rest2 :: [] =>
      if openName == o && toks == toks2 && tab == tab2 &&
          bk == bk2 && ntab == ntab2 && acc == acc2 &&
          rest == rest2 && isVarTok name &&
          openName.endsWith "_open" then
        some s!"{name} : [[~{toks}] [~{tab}] [~{bk}] {ntab} [~{acc}] [~{rest}]] ?\n\t{(openName.take (openName.length - 5)).toString} {toks} {tab} {bk} {ntab} {acc} {rest}"
      else none
  | _, _ => none

/-- Read the name pack pair. -/
def readNamePack (lines : List String) :
    Option String :=
  match lines with
  | ax1 :: def1 :: ax2 :: def2 :: _ =>
      match readPack6 ax1 def1, readPack6 ax2 def2 with
      | some a, some b => some (a ++ "\n" ++ b)
      | _, _ => none
  | _ => none

/-- The reader with name packs. -/
def lean2signNamePackFull (text : String) :
    Except String String :=
  if text.contains "unread" && text.contains "_open" then
    .error "lean2sign: unread axiom present"
  else
    let lines := text.splitOn "\n"
    match lines with
    | _ :: _ :: _ :: rest =>
        match readNamePack rest with
        | some s => .ok (s ++ "\n")
        | none => lean2signWordHiLoFull text
    | _ => lean2signWordHiLoFull text

theorem name_pack_skeletons_return :
    lean2signNamePackFull (transpileFileEntrance
        "lexName : [[~toks] [~tab] [~bk] ntab [~acc] [~rest]] ?\n\trest ' 1 :\n\t\tisNameChar (rest ' 0) : lexName [toks, tab, bk, ntab, [rest ' 0, acc], tailC rest]\n\t\tlexEmit [toks, tab, bk, ntab, acc, rest]\n\tlexEmit [toks, tab, bk, ntab, acc, rest]\n\nlexEmit : [[~toks] [~tab] [~bk] ntab [~acc] [~rest]] ?\n\tlexEmitRev [toks, tab, bk, ntab, rest] (revCons acc)\n")
      = .ok "lexName : [[~toks] [~tab] [~bk] ntab [~acc] [~rest]] ?\n\tlexName_branch toks tab bk ntab acc rest\nlexEmit : [[~toks] [~tab] [~bk] ntab [~acc] [~rest]] ?\n\tlexEmit_branch toks tab bk ntab acc rest\n"
    := by native_decide

end Lean2Sign
end Lambek
