import Lambek.Lean2Sign.SeventyFifthSlice
import Lambek.HundredEightyNinthSlice

-- Lean2Sign, seventy-sixth slice (2026-12-22)
-- Call body returns. Selfhost unread
-- 112 to 111.
namespace Lambek
namespace Lean2Sign

/-- Read the call-body definition. -/
def readCallBody (lines : List String) : Option String :=
  match lines with
  | ax1 :: ax2 :: defn :: _ =>
      let a1 := tokenize 10000 ax1.toList
      let a2 := tokenize 10000 ax2.toList
      let dt := tokenize 10000 defn.toList
      match a1, a2, dt with
      | "axiom" :: open1 :: _,
        "axiom" :: open2 :: _,
        "def" :: name :: ":" :: "List" :: "Int" :: "→" :: "List" ::
          "Int" :: ":=" :: "fun" :: tab :: "=>" :: o1 :: tab2 ::
          n :: o2 :: [] =>
          if open1 == o1 && open2 == o2 && tab == tab2 &&
              isVarTok name && isNumTok n &&
              [open1, open2].all (·.endsWith "_open") then
            some s!"#{name} : [~{tab}] ?\n\t{(open1.take (open1.length - 5)).toString} {tab} {n} {(open2.take (open2.length - 5)).toString}"
          else none
      | _, _, _ => none
  | _ => none

/-- The reader with call bodies. -/
def lean2signCallBodyFull (text : String) :
    Except String String :=
  if text.contains "unread" && text.contains "_open" then
    .error "lean2sign: unread axiom present"
  else
    let lines := text.splitOn "\n"
    match lines with
    | _ :: _ :: _ :: rest =>
        match readCallBody rest with
        | some s => .ok (s ++ "\n")
        | none => lean2signSliceGetFull text
    | _ => lean2signSliceGetFull text

theorem call_body_returns :
    lean2signCallBodyFull (transpileFileEntrance
        "#bkOf : [~tab] ?\n\tbkOfGo tab 1 bkEmpty\n")
      = .ok "#bkOf : [~tab] ?\n\tbkOfGo tab 1 bkEmpty\n"
    := by native_decide

end Lean2Sign
end Lambek
