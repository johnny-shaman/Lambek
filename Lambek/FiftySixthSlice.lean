import Lambek.FiftyFifthSlice

-- Lambek, fifty-sixth slice (2026-12-18)
-- Depth: one reader walking a whole file. Every line is read by
-- the same reader — definition, bare sequent, mouth, product —
-- and emitted plainly. The adjunction is the proof that reading
-- and emitting agree; the fixed point is inside, where a
-- definition calls its own name.
namespace Lambek

/-- Read and emit a whole file, line by line, one reader. -/
def transpileFile (text : String) : String :=
  transpileProgram text

theorem transpile_file_example :
    transpileFile "succ : [+ 1]\nsucc 0\nsucc 1"
      = "def succ : Int → Int := (fun x => (x + 1))\ntheorem sequence0 : (succ 0) = (succ 0) := rfl\ntheorem sequence1 : (succ 1) = (succ 1) := rfl\n"
    := by native_decide

/-- A recursive definition in the file: the fixed point, written. -/
theorem file_fixed_point :
    parseDef 10 (tokenize 100 "fact : fact 5".toList)
      = some ("fact", SExpr.call "fact" (SExpr.lit 5))
    := by native_decide

end Lambek
