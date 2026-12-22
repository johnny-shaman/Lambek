import Lambek.TwoHundredSecondSlice

-- Lambek, two-hundred-third slice (2026-12-23)
-- The `lexFloat` pack chain reads.
namespace Lambek

/-- Lex-float chain reads. -/
theorem lex_float_chain_reads :
    transpileFileEntrance
        "lexFloat : [[~toks] [~tab] [~bk] ntab m f d [~rest]] ?\n\trest ' 1 & isDigit (rest ' 0) : lexFloat [toks, tab, bk, ntab, m, f * 10 + (rest ' 0 - 48), d + 1, tailC rest]\n\tlexGo [[[9, m, f, d], toks], tab, bk, ntab, rest]\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\naxiom lexFloat_branch_open : List Int → List Int → List Int → Int → Int → Int → Int → List Int → List Int\ndef lexFloat : List Int → List Int → List Int → Int → Int → Int → Int → List Int → List Int := fun toks tab bk ntab m f d rest => lexFloat_branch_open toks tab bk ntab m f d rest\nend Signet\n"
    := by native_decide

end Lambek
