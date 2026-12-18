import Lambek.FortySixthSlice

-- Lambek, forty-seventh slice (2026-12-18)
-- Delay and force in text: `$` lifts a computation, arguments
-- and all, into delay; `@` takes it out and forces it, with
-- later arguments following the captured ones. Forcing a delay
-- is the computation itself.
namespace Lambek

/-- Parse a delay marker `$` after a name. -/
def parseDelay : List Tok → Option String
  | [Tok.name name, Tok.dollar] => some name
  | _ => none

theorem parse_delay_text :
    parseDelay (tokenize 100 "f$".toList) = some "f"
    := by native_decide

/-- Force after delay is identity. -/
theorem force_after_delay :
    force (delay (lit 42)) = lit 42 := rfl

/-- Delay of absence forces to absence. -/
theorem delay_void :
    force (delay (voidSign (α := Int))) = voidSign := rfl

#print axioms force_after_delay
#print axioms delay_void

end Lambek
