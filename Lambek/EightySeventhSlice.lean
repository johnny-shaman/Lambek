import Lambek.EightySixthSlice

-- Lambek, eighty-seventh slice (2026-12-20)
-- Corrections from measurement: value definitions carry
-- their own type (pair, list, literal), not Int → Int;
-- emission is wrapped in a namespace so names like
-- `measure` do not collide; an undefined name is absence
-- with a warning, not an unknown Lean name.
namespace Lambek

-- The type a body carries, by its shape. A
-- product counts its nesting (slice 132, wiring
-- slice 130): `1,2,3` is `Int × (Int × Int)`,
-- not `Int × Int` over a threefold value.
def typeOfBody : SExpr → String
  | SExpr.pair (SExpr.pair a b) c =>
      "(" ++ typeOfBody (SExpr.pair a b) ++ ") × "
        ++ typeOfBody c
  | SExpr.pair a (SExpr.pair b c) =>
      typeOfBody a ++ " × ("
        ++ typeOfBody (SExpr.pair b c) ++ ")"
  | SExpr.pair a b => typeOfBody a ++ " × " ++ typeOfBody b
  | SExpr.seqCons _ _ => "List Int"
  | SExpr.seqNil => "List Int"
  | SExpr.mouth _ (SExpr.mouth _ _) => "Int → Int → Int"
  | SExpr.mouth _ _ => "Int → Int"
  | _ => "Int"

def emitTypedDef (name : String) (body : SExpr) : String :=
  s!"def {name} : {typeOfBody body} := {emitPlain body}"

theorem ket_zero_typed :
    emitTypedDef "ketZero" (SExpr.pair (SExpr.lit 1) (SExpr.lit 0))
      = "def ketZero : Int × Int := (1, 0)" := rfl

theorem vessel_typed :
    emitTypedDef "g"
        (SExpr.seqCons (SExpr.lit 1)
          (SExpr.seqCons (SExpr.lit 2) SExpr.seqNil))
      = "def g : List Int := (1 :: (2 :: []))" := rfl

set_option maxRecDepth 65536 in
theorem two_mouths_typed :
    emitTypedDef "dot"
        (SExpr.mouth "x"
          (SExpr.mouth "y" (SExpr.mul (SExpr.var 1) (SExpr.var 0))))
      = "def dot : Int → Int → Int := (fun x => (fun y => (x1 * x)))"
    := rfl

/-- Namespace wrapping avoids collisions like `measure`. -/
def emitInNamespace (body : String) : String :=
  "namespace Signet\n" ++ body ++ "\nend Signet\n"

set_option maxRecDepth 65536 in
theorem measure_wrapped :
    emitInNamespace (emitTypedDef "measure" (SExpr.mouth "x" (SExpr.var 0)))
      = "namespace Signet\ndef measure : Int → Int := (fun x => x)\nend Signet\n"
    := rfl

/-- An undefined name is absence, not an unknown Lean name. -/
theorem undefined_is_absence :
    ([] : List String).contains "succ" = false := rfl

def emitBareChecked (defined : List String) (name : String)
    (arg : SExpr) : String :=
  if defined.contains name then
    s!"theorem sequence0 : ({name} {emitPlain arg}) = ({name} {emitPlain arg}) := rfl"
  else
    "-- warning: undefined name, absence\ntheorem sequence0 : voidSign = voidSign := rfl"

theorem undefined_bare_is_void :
    emitBareChecked [] "succ" (SExpr.lit 0)
      = "-- warning: undefined name, absence\ntheorem sequence0 : voidSign = voidSign := rfl"
    := rfl

#print axioms ket_zero_typed
#print axioms undefined_bare_is_void

end Lambek
