import Lambek.Lean2Sign.NinetyFifthSlice
import Lambek.TwoHundredNinthSlice

-- Lean2Sign, ninety-sixth slice (2026-12-23)
-- Word hi/lo skeletons return.
-- 332-line lexer.sn unread 38 to 36.
namespace Lambek
namespace Lean2Sign

/-- Read one plain multi-seat definition. -/
def readPlainSeatDef (ax defn : String) :
    Option String :=
  let atoks := tokenize 10000 ax.toList
  let dt := tokenize 10000 defn.toList
  match atoks, dt with
  | "axiom" :: openName :: _,
    "def" :: name :: rest =>
      let body := rest.dropWhile (fun t => t != ":=")
      match body with
      | ":=" :: "fun" :: bt' =>
          let seats := bt'.takeWhile (fun t => t != "=>")
          let call := bt'.drop (seats.length + 1)
          if isVarTok name && openName.endsWith "_open" &&
              call.head? == some openName &&
              call.tail == seats then
            some s!"{name} : {String.intercalate " " seats} ?\n\t{(openName.take (openName.length - 5)).toString} {String.intercalate " " seats}"
          else none
      | _ => none
  | _, _ => none

/-- Read the word hi/lo pair. -/
def readWordHiLo (lines : List String) :
    Option String :=
  match lines with
  | ax1 :: def1 :: ax2 :: def2 :: _ =>
      match readPlainSeatDef ax1 def1,
          readPlainSeatDef ax2 def2 with
      | some a, some b => some (a ++ "\n" ++ b)
      | _, _ => none
  | _ => none

/-- The reader with word hi/lo. -/
def lean2signWordHiLoFull (text : String) :
    Except String String :=
  if text.contains "unread" && text.contains "_open" then
    .error "lean2sign: unread axiom present"
  else
    let lines := text.splitOn "\n"
    match lines with
    | _ :: _ :: _ :: rest =>
        match readWordHiLo rest with
        | some s => .ok (s ++ "\n")
        | none => lean2signLexWFull text
    | _ => lean2signLexWFull text

theorem word_hi_lo_skeletons_return :
    lean2signWordHiLoFull (transpileFileEntrance
        "wHi : hi lo base d ?\n\t(hi * base + (lo * base + d) / 4294967296) % 4294967296\n\nwLo : lo base d ?\n\t(lo * base + d) % 4294967296\n")
      = .ok "wHi : hi lo base d ?\n\twHi_branch hi lo base d\nwLo : lo base d ?\n\twLo_branch lo base d\n"
    := by native_decide

end Lean2Sign
end Lambek
