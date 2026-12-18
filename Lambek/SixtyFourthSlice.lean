import Lambek.SixtyThirdSlice

-- Lambek, sixty-fourth slice (2026-12-18)
-- Library definitions transpile like any other definitions:
-- a small library, read and emitted whole.
namespace Lambek

theorem library_transpiles :
    transpileFile "double : [+ 2]\ndouble 21"
      = "def double : Int → Int := (fun x => (x + 2))\ntheorem sequence0 : (double 21) = (double 21) := rfl\n"
    := by native_decide

end Lambek
