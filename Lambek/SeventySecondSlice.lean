import Lambek.SeventyFirstSlice

-- Lambek, seventy-second slice (2026-12-19)
-- The reader wiring continues: vessels and multiplication in
-- definitions. A struct is a lens focus (projection is get);
-- set is the prism side. The rw guarantee — a definition name
-- rewrites to its contents, meaning preserved — is the anchor
-- when definitions are folded away.
namespace Lambek

/-- Parse `a * b`, tighter than addition. -/
def parseMul (toks : List Tok) : Option (SExpr × List Tok) :=
  match parsePrimary toks with
  | some (lhs, Tok.star :: rest) =>
      match parsePrimary rest with
      | some (rhs, rest') => some (SExpr.mul lhs rhs, rest')
      | none => some (lhs, Tok.star :: rest)
  | other => other

theorem parse_mul_text :
    parseMul (tokenize 100 "3 * 4".toList)
      = some (SExpr.mul (SExpr.lit 3) (SExpr.lit 4), [])
    := by native_decide

/-- A vessel definition transpiles through the program reader. -/
def parseDefVessel (toks : List Tok) : Option Line :=
  match toks with
  | Tok.name name :: Tok.colon :: rest =>
      match parseVessel 100 rest with
      | some (body, _) => some (Line.defn name body)
      | none => parseDefExt toks
  | _ => parseDefExt toks

def transpileFileVessel (text : String) : String :=
  emitProgramLines
    ((splitLines text).filterMap
      (fun line => parseDefVessel (tokenize 1000 line.toList)))

theorem vessel_def_transpiles :
    transpileFileVessel "g : [1 2 3]"
      = "def g : Int → Int := (1 :: (2 :: (3 :: [])))\n"
    := by native_decide

/-- Lens: projection from a struct is get; the field is the focus. -/
theorem lens_get :
    getField [("x", Value.val 1), ("y", Value.val 2)] "x"
      = Value.val 1 := rfl

/-- Prism side: setting a field embeds the value back. -/
def setField (s : Struct) (name : String) (v : Value Int) : Struct :=
  (name, v) :: s

theorem prism_set_then_get :
    getField (setField [("x", Value.val 1)] "y" (Value.val 2)) "y"
      = Value.val 2 := rfl

#print axioms lens_get
#print axioms prism_set_then_get

end Lambek
