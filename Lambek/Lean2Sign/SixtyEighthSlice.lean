import Lambek.Lean2Sign.SixtySeventhSlice
import Lambek.HundredEightyFirstSlice

-- Lean2Sign, sixty-eighth slice (2026-12-22)
-- The block guard returns. Lambek's
-- hundred-and-eighty-first slice reads
-- `convBlock`. Selfhost unread 141 to 138.
namespace Lambek
namespace Lean2Sign

/-- Read the block guard definition. -/
def readBlockGuard (lines : List String) : Option String :=
  match lines with
  | ax1 :: ax2 :: ax3 :: defn :: _ =>
      let a1 := tokenize 10000 ax1.toList
      let a2 := tokenize 10000 ax2.toList
      let a3 := tokenize 10000 ax3.toList
      let dt := tokenize 10000 defn.toList
      match a1, a2, a3, dt with
      | "axiom" :: open1 :: _,
        "axiom" :: open2 :: _,
        "axiom" :: open3 :: _,
        "def" :: name :: ":" :: "List" :: "Int" :: "→" :: "List" ::
          "Int" :: "→" :: "List" :: "Int" :: ":=" :: "fun" :: b ::
          tl :: "=>" :: "if" :: idx :: "<" :: b2 :: "." ::
          "length" :: "then" :: o1 :: "(" :: o2 :: b3 :: ")" ::
          tl2 :: "else" :: o3 :: b4 :: tl3 :: [] =>
          if open1 == o1 && open2 == o2 && open3 == o3 &&
              b == b2 && b == b3 && b == b4 && tl == tl2 &&
              tl == tl3 && isVarTok name && isNumTok idx &&
              [open1, open2, open3].all (·.endsWith "_open") then
            some s!"{name} : [~{b}] [~{tl}] ?\n\t{b} ' {idx} : {(open1.take (open1.length - 5)).toString} ({(open2.take (open2.length - 5)).toString} {b}) {tl}\n\t{(open3.take (open3.length - 5)).toString} {b} {tl}"
          else none
      | _, _, _, _ => none
  | _ => none

/-- The reader with block guards. -/
def lean2signBlockGuardFull (text : String) :
    Except String String :=
  if text.contains "unread" && text.contains "_open" then
    .error "lean2sign: unread axiom present"
  else
    let lines := text.splitOn "\n"
    match lines with
    | _ :: _ :: _ :: rest =>
        match readBlockGuard rest with
        | some s => .ok (s ++ "\n")
        | none => lean2signChunkFull text
    | _ => lean2signChunkFull text

theorem block_guard_returns :
    lean2signBlockGuardFull (transpileFileEntrance
        "convBlock : [~b] [~tl] ?\n\tb ' 32 : convJoin (take32 b) tl\n\tcbFwd b tl\n")
      = .ok "convBlock : [~b] [~tl] ?\n\tb ' 32 : convJoin (take32 b) tl\n\tcbFwd b tl\n"
    := by native_decide

end Lean2Sign
end Lambek
