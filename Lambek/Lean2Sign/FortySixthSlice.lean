import Lambek.Lean2Sign.FortyFifthSlice
import Lambek.HundredFiftyEighthSlice

-- Lean2Sign, forty-sixth slice (2026-12-22)
-- The module line returns. Lambek's
-- hundred-and-fifty-eighth slice reads
-- `tools@~`; the open place comes out
-- named in the ledger:
--   `axiom tools_open : Int → Int`
namespace Lambek
namespace Lean2Sign

/-- Read a module-line axiom. -/
def readModuleLine (line : String) :
    Except String (Option String) :=
  let toks := collapseTypedVoid (tokenize 10000 line.toList)
  match toks with
  | "axiom" :: name :: ":" :: "Int" :: "→" :: "Int" :: [] =>
      if name.endsWith "_open" then
        let base := (name.take (name.length - 5)).toString
        if isVarTok base then
          .ok (some s!"{base}@~")
        else .ok none
      else .ok none
  | _ => .ok none

/-- The reader with the module line. -/
def lean2signModuleFull (text : String) :
    Except String String :=
  let lines := text.splitOn "\n"
  -- A selective import also opens a `_open`
  -- axiom, but its def carries the same name;
  -- that shape belongs to the earlier reader.
  if lines.any (fun l =>
        match readModuleLine l with
        | .ok (some m) =>
            lines.any (fun d =>
              d.startsWith ("def " ++
                (m.take (m.length - 2)).toString ++ " "))
        | _ => false) ||
      lines.all (fun l =>
        (readModuleLine l).toOption.join.isNone) then
    lean2signSurvivalFull text
  else
    lines.foldlM
      (fun acc line =>
        match readModuleLine line with
        | .ok (some s) => .ok (acc ++ s ++ "\n")
        | .ok none =>
            if line == "import Lambek" || line == "open Lambek" ||
                line == "namespace Signet" || line == "end Signet" ||
                line == "" then
              .ok acc
            else
              (lean2signSurvivalFull
                ("import Lambek\nopen Lambek\nnamespace Signet\n" ++
                  line ++ "\nend Signet\n")).map (acc ++ ·)
        | .error e => .error e)
      ""

theorem module_line_returns :
    lean2signModuleFull (transpileFileEntrance "tools@~\n")
      = .ok "tools@~\n"
    := by native_decide

theorem module_full_keeps_earlier :
    lean2signModuleFull (transpileFileEntrance
        "say : say @ io@\n")
      = .ok "say : say @ io@\n"
    := by native_decide

end Lean2Sign
end Lambek
