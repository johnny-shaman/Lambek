import Lambek.SeventyNinthSlice

-- Lambek, eightieth slice (2026-12-19)
-- Libraries are written in Sign. The Lean libraries were
-- models; the library definitions themselves live as Sign
-- text under library-sign/, and transpile like any other
-- definition — the rw guarantee carries them.
namespace Lambek

theorem sign_library_transpiles :
    transpileFileVessel "dot : x ? x + 1\nketZero : 1, 0"
      = "def dot : Int → Int := (fun x => (x + 1))\n"
        ++ "def ketZero : Int → Int := (1, 0)\n"
    := by native_decide

end Lambek
