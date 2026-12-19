import Lambek.SeventySecondSlice

-- Lambek, seventy-third slice (2026-12-19)
-- Struct definitions through the program reader, and a mouth
-- whose body multiplies: the tiers compose, mul tighter than
-- add, application weakest. The struct emits as its fields;
-- the structure itself is the type.
namespace Lambek

/-- Emit a struct as a plain Lean list of field pairs. -/
def emitStructFields (s : Struct) : String :=
  "(" ++ String.intercalate " :: "
    (s.map (fun (name, v) =>
      "(\"" ++ name ++ "\", " ++
        (match v with
         | Value.val n => toString n
         | Value.void => "voidSign") ++ ")"))
    ++ " :: [])"

theorem struct_def_emits :
    emitStructFields [("x", Value.val 1), ("y", Value.val 2)]
      = "((\"x\", 1) :: (\"y\", 2) :: [])" := rfl

theorem struct_def_reads :
    parseStruct (tokenize 100 "[x: 1 y: 2]".toList)
      = some [("x", Value.val 1), ("y", Value.val 2)]
    := by native_decide

/-- A mouth body with multiplication, tiers composing. -/
theorem mouth_mul_body :
    parseMul (tokenize 100 "3 * 4".toList)
      = some (SExpr.mul (SExpr.lit 3) (SExpr.lit 4), [])
    := by native_decide

theorem mul_evaluates :
    (evalS [] [] (SExpr.mul (SExpr.lit 3) (SExpr.lit 4))).get ⟨trivial, trivial⟩
      = Value.val 12 := rfl

#print axioms struct_def_emits
#print axioms mul_evaluates

end Lambek
