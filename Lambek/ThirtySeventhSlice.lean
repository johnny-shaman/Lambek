import Lambek.ThirtySixthSlice

-- Lambek, thirty-seventh slice (2026-12-18)
-- Ranges and structs in text: `[1 ~ 4]` is a range descriptor,
-- `[x: 1 y: 2]` is a struct — anonymous, the structure itself
-- the type, field names carrying the ledger. Both read from
-- text and emit as plain Lean.
namespace Lambek

/-- Parse `[a ~ b]` from tokens. -/
def parseRange : List Tok → Option (Nat × Nat)
  | [Tok.lbrack, Tok.num a, Tok.tilde, Tok.num b, Tok.rbrack] =>
      some (a.toNat, b.toNat)
  | _ => none

theorem parse_range_text :
    parseRange (tokenize 100 "[1 ~ 4]".toList) = some (1, 4)
    := by native_decide

/-- Parse struct fields `[x: 1 y: 2]` from tokens. -/
def parseStruct : List Tok → Option Struct
  | Tok.lbrack :: rest => fields rest
  | _ => none
where
  fields : List Tok → Option Struct
    | [Tok.rbrack] => some []
    | Tok.name name :: Tok.colon :: Tok.num n :: rest =>
        match fields rest with
        | some fs => some ((name, Value.val n) :: fs)
        | none => none
    | _ => none

theorem parse_struct_text :
    parseStruct (tokenize 100 "[x: 1 y: 2]".toList)
      = some [("x", Value.val 1), ("y", Value.val 2)]
    := by native_decide

/-- A range descriptor emitted plainly: start, step, stop. -/
theorem emit_range :
    resolveSeats (rangeSeats 1 4) = [1, 2, 3] := rfl

/-- A struct read by field name; a missing field is absence. -/
theorem struct_fields :
    getField [("x", Value.val 1), ("y", Value.val 2)] "y" = Value.val 2 := rfl

theorem struct_missing :
    getField [("x", Value.val (1 : Int))] "z" = Value.void := rfl

/-- First field wins, as definitions do. -/
theorem struct_first_wins :
    getField [("x", Value.val (1 : Int)), ("x", Value.val 2)] "x" = Value.val 1 := rfl

#print axioms emit_range
#print axioms struct_fields
#print axioms struct_missing
#print axioms struct_first_wins

end Lambek
