import Lambek.Transpiler.Parser

-- Actual emit: tree to Lean and back to Sign.
namespace Lambek.Transpiler

/-- Sign to Lean. -/
def toLean (text : String) : Option String :=
  (parse text).map emitTree

/-- Sign to Sign. -/
def toSign (text : String) : Option String :=
  (parse text).map treeSign

end Lambek.Transpiler
