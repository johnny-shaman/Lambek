import Lambek.Lean2Sign.ThirtyNinthSlice
import Lambek.HundredFiftySecondSlice

-- Lean2Sign, fortieth slice (2026-12-22)
-- IO returns. Lambek's hundred-and-fifty-
-- second slice reads `0x1000 # 65` and
-- `@0x1000`; the outside comes out named
-- in the ledger as `write_open`/`read_open`:
--   `axiom write_open : Address → Int → Address`
--   `theorem sequence0 : (write_open ⟨4096⟩ 65) = …`
--   `axiom read_open : Address → Int`
--   `theorem sequence0 : (read_open ⟨4096⟩) = …`
-- IO carries no type and does not close;
-- the ledger name is the honest shape.
namespace Lambek
namespace Lean2Sign

/-- Read an IO line; ledger axioms are skipped. -/
def readIOLine (line : String) :
    Except String (Option String) :=
  let toks := collapseTypedVoid (tokenize 10000 line.toList)
  match toks with
  | "axiom" :: "write_open" :: ":" :: _ => .ok (some "")
  | "axiom" :: "read_open" :: ":" :: _ => .ok (some "")
  | "theorem" :: _name :: ":" :: "(" :: "write_open" :: "⟨" ::
      addr :: "⟩" :: v :: ")" :: "=" :: _rhs =>
      if isNumTok addr && isNumTok v then
        .ok (some s!"0x{toHex addr.toNat!} # {v}")
      else .ok none
  | "theorem" :: _name :: ":" :: "(" :: "read_open" :: "⟨" ::
      addr :: "⟩" :: ")" :: "=" :: _rhs =>
      if isNumTok addr then
        .ok (some s!"@0x{toHex addr.toNat!}")
      else .ok none
  | _ => .ok none

/-- The reader with IO. -/
def lean2signIOFull (text : String) :
    Except String String :=
  let lines := text.splitOn "\n"
  if lines.all (fun l =>
      (readIOLine l).toOption.join.isNone) then
    lean2signImportFull text
  else
    lines.foldlM
      (fun acc line =>
        match readIOLine line with
        | .ok (some "") => .ok acc
        | .ok (some s) => .ok (acc ++ s ++ "\n")
        | .ok none =>
            if line == "import Lambek" || line == "open Lambek" ||
                line == "namespace Signet" || line == "end Signet" ||
                line == "" then
              .ok acc
            else
              (lean2signImportFull
                ("import Lambek\nopen Lambek\nnamespace Signet\n" ++
                  line ++ "\nend Signet\n")).map (acc ++ ·)
        | .error e => .error e)
      ""

theorem io_write_returns :
    lean2signIOFull (transpileFileEntrance "0x1000 # 65\n")
      = .ok "0x1000 # 65\n"
    := by native_decide

theorem io_read_returns :
    lean2signIOFull (transpileFileEntrance "@0x1000\n")
      = .ok "@0x1000\n"
    := by native_decide

theorem io_full_keeps_earlier :
    lean2signIOFull (transpileFileEntrance "half : 3/4\n")
      = .ok "half : 3/4\n"
    := by native_decide

end Lean2Sign
end Lambek
