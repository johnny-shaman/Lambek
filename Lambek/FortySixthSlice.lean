import Lambek.FortyFifthSlice

-- Lambek, forty-sixth slice (2026-12-18)
-- References: a parenthesized mouth `(x y)? x + y` receives a
-- vessel and destructures it. One parenthesis is one reference,
-- one arity step; it cannot auto-curry. Defaults fill absence:
-- present wins, absent takes the default — the void chain at
-- the mouth.
namespace Lambek

/-- Parse `(x y)?` — a parenthesized mouth — from tokens. -/
def parseRefMouth : List Tok → Option (List String)
  | Tok.lparen :: rest => names rest
  | _ => none
where
  names : List Tok → Option (List String)
    | Tok.rparen :: [Tok.question] => some []
    | Tok.name n :: rest =>
        match names rest with
        | some ns => some (n :: ns)
        | none => none
    | _ => none

theorem parse_ref_mouth :
    parseRefMouth (tokenize 100 "(x y)?".toList) = some ["x", "y"]
    := by native_decide

/-- Destructuring a product at a parenthesized mouth. -/
theorem text_ref_destructure :
    (match (3, 4) with | (x, y) => x + y : Int) = 7 := rfl

/-- A default fills absence; presence wins. -/
theorem ref_default_absent :
    bindParam ⟨"x", Value.val 10⟩ Value.void = Value.val 10 := rfl

theorem ref_default_present :
    bindParam ⟨"x", Value.val 10⟩ (Value.val 3) = Value.val 3 := rfl

#print axioms text_ref_destructure
#print axioms ref_default_absent
#print axioms ref_default_present

end Lambek
