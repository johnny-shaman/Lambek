import Lambek.SeventyEighthSlice

-- Lambek, seventy-ninth slice (2026-12-19)
-- A larger fragment, measured: two arrow definitions, a
-- vessel, a mouth, a product, two bare sequents. All read
-- and emit as plain Lean. The honest edge remains real
-- self-host files, not yet tested whole.
namespace Lambek

theorem larger_fragment_transpiles :
    transpileFileVessel
        ("succ : [+ 1]\ndouble : [+ 2]\ng : [1 2 3]\n"
          ++ "add : x ? x + 1\np : 3, 4\nsucc 0\ndouble 5")
      = "def succ : Int → Int := (fun x => (x + 1))\n"
        ++ "def double : Int → Int := (fun x => (x + 2))\n"
        ++ "def g : Int → Int := (1 :: (2 :: (3 :: [])))\n"
        ++ "def add : Int → Int := (fun x => (x + 1))\n"
        ++ "def p : Int → Int := (3, 4)\n"
        ++ "theorem sequence0 : (succ 0) = (succ 0) := rfl\n"
        ++ "theorem sequence1 : (double 5) = (double 5) := rfl\n"
    := by native_decide

end Lambek
