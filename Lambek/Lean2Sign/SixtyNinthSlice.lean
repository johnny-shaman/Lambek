import Lambek.Lean2Sign.SixtyEighthSlice
import Lambek.HundredEightySecondSlice

-- Lean2Sign, sixty-ninth slice (2026-12-22)
-- The join shape returns. Lambek's
-- hundred-and-eighty-second slice reads
-- `convJoin` nested seats. Selfhost
-- unread 138 to 136.
namespace Lambek
namespace Lean2Sign

/-- Read the join definition. -/
def readJoin (lines : List String) : Option String :=
  match lines with
  | ax1 :: ax2 :: defn :: _ =>
      let a1 := tokenize 10000 ax1.toList
      let a2 := tokenize 10000 ax2.toList
      let dt := tokenize 10000 defn.toList
      match a1, a2, dt with
      | "axiom" :: open1 :: _,
        "axiom" :: open2 :: _,
        "def" :: name :: ":" :: "List" :: "Int" :: "→" :: "List" ::
          "Int" :: "→" :: "Int" :: "→" :: "List" :: "Int" :: "→" ::
          "List" :: "Int" :: ":=" :: "fun" :: cells :: rest :: x ::
          tl :: "=>" :: o1 :: cells2 :: "(" :: o2 :: rest2 ::
          tl2 :: ")" :: [] =>
          if open1 == o1 && open2 == o2 && cells == cells2 &&
              rest == rest2 && tl == tl2 && isVarTok name &&
              [open1, open2].all (·.endsWith "_open") then
            some s!"{name} : [[~{cells}] [~{rest}] ~{x}] [~{tl}] ?\n\t{(open1.take (open1.length - 5)).toString} {cells} {(open2.take (open2.length - 5)).toString} {rest} {tl}"
          else none
      | _, _, _ => none
  | _ => none

/-- The reader with join shapes. -/
def lean2signJoinFull (text : String) :
    Except String String :=
  if text.contains "unread" && text.contains "_open" then
    .error "lean2sign: unread axiom present"
  else
    let lines := text.splitOn "\n"
    match lines with
    | _ :: _ :: _ :: rest =>
        match readJoin rest with
        | some s => .ok (s ++ "\n")
        | none => lean2signBlockGuardFull text
    | _ => lean2signBlockGuardFull text

theorem join_shape_returns :
    lean2signJoinFull (transpileFileEntrance
        "convJoin : [[~cells] [~rest] ~x] [~tl] ?\n\tjoinW cells convBlock rest tl\n")
      = .ok "convJoin : [[~cells] [~rest] ~x] [~tl] ?\n\tjoinW cells convBlock rest tl\n"
    := by native_decide

end Lean2Sign
end Lambek
