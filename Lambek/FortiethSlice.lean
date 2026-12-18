import Lambek.ThirtyNinthSlice

-- Lambek, fortieth slice (2026-12-18)
-- IO and modules in text. `#` writes once and answers the
-- destination address on success, absence otherwise; `@` reads
-- once, and the world outside is the one named axiom. A module
-- is a file, named by identifier — `io@`, not a string — and a
-- selective import binds: `say : say @ io@`.
namespace Lambek

/-- Parse a selective import `say : say @ io@` from tokens. -/
def parseImport : List Tok → Option (String × String)
  | [Tok.name bound, Tok.colon, Tok.name _, Tok.at, Tok.name mod,
     Tok.at] => some (bound, mod)
  | _ => none

theorem parse_import_text :
    parseImport (tokenize 100 "say : say @ io@".toList)
      = some ("say", "io")
    := by native_decide

/-- Writing once: success answers the address. -/
theorem io_write_once :
    writeOnce (Value.val ⟨4096⟩) (Value.val (65 : Int))
      = Value.val ⟨4096⟩ := rfl

/-- Absent place or value writes nothing and answers absence. -/
theorem io_write_absent :
    writeOnce Value.void (Value.val (65 : Int)) = Value.void := rfl

/-- A selective import binds; a missing name binds nothing. -/
theorem module_import_binds :
    call (importOne ⟨"io", [("say", Arrow.addN 1)]⟩ "say") "say" (lit 41)
      = lit 42 := rfl

theorem module_import_missing :
    call (importOne ⟨"io", [("say", Arrow.addN 1)]⟩ "shout") "shout"
        (lit 41)
      = voidSign := rfl

#print axioms io_write_once
#print axioms io_write_absent
#print axioms module_import_binds
#print axioms module_import_missing

end Lambek
