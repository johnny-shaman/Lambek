import Lambek.SeventySixthSlice

-- Lambek, seventy-seventh slice (2026-12-19)
-- A whole fragment through the program reader: definitions,
-- a bare sequent, a vessel, a mouth. Measured, not claimed:
-- this is the shape that reads today.
namespace Lambek

theorem whole_fragment_transpiles :
    transpileFileVessel
        "succ : [+ 1]\nsucc 0\ng : [1 2 3]\nadd : x ? x + 1"
      = "def succ : Int → Int := (fun x => (x + 1))\n"
        ++ "theorem sequence0 : (succ 0) = (succ 0) := rfl\n"
        ++ "def g : Int → Int := (1 :: (2 :: (3 :: [])))\n"
        ++ "def add : Int → Int := (fun x => (x + 1))\n"
    := by native_decide

end Lambek
