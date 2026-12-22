import Lambek.Lean2Sign.ThirtyEighthSlice
import Lambek.HundredFiftyFirstSlice

-- Lean2Sign, thirty-ninth slice (2026-12-22)
-- Selective import returns. Lambek's
-- hundred-and-fifty-first slice reads
-- `say : say @ io@`; the open place comes
-- out named in the ledger:
--   `axiom say_open : Int → Int`
--   `def say : Int → Int := say_open`
-- The module name is not in the emit, so
-- the canonical writing is `io@`; which
-- module it was is lost on the emit side.
namespace Lambek
namespace Lean2Sign

/-- The imported name, if this line opens one. -/
def importOpenName (line : String) : Option String :=
  let toks := collapseTypedVoid (tokenize 10000 line.toList)
  match toks with
  | "axiom" :: name :: ":" :: _ =>
      if name.endsWith "_open" then
        some ((name.take (name.length - 5)).toString)
      else none
  | _ => none

/-- The reader with selective import. -/
def lean2signImportFull (text : String) :
    Except String String :=
  let lines := text.splitOn "\n"
  match lines.findSome? importOpenName with
  | none => lean2signDefaultFull text
  | some name =>
      lines.foldlM
        (fun acc line =>
          let toks := collapseTypedVoid (tokenize 10000 line.toList)
          match toks with
          | "axiom" :: n :: ":" :: _ =>
              if n == name ++ "_open" then .ok acc
              else .error s!"lean2sign: unreadable axiom: {line}"
          | "def" :: n :: ":" :: "Int" :: "→" :: "Int" :: ":=" ::
              m :: [] =>
              if n == name && m == name ++ "_open" then
                .ok (acc ++ s!"{name} : {name} @ io@\n")
              else
                (lean2signDefaultFull
                  ("import Lambek\nopen Lambek\nnamespace Signet\n" ++
                    line ++ "\nend Signet\n")).map (acc ++ ·)
          | _ =>
              if line == "import Lambek" || line == "open Lambek" ||
                  line == "namespace Signet" || line == "end Signet" ||
                  line == "" then
                .ok acc
              else
                (lean2signDefaultFull
                  ("import Lambek\nopen Lambek\nnamespace Signet\n" ++
                    line ++ "\nend Signet\n")).map (acc ++ ·))
        ""

theorem selective_import_returns :
    lean2signImportFull (transpileFileEntrance
        "say : say @ io@\n")
      = .ok "say : say @ io@\n"
    := by native_decide

theorem selective_import_keeps_earlier :
    lean2signImportFull (transpileFileEntrance "half : 3/4\n")
      = .ok "half : 3/4\n"
    := by native_decide

end Lean2Sign
end Lambek
