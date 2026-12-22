import Lambek.TwoHundredSixthSlice

-- Lambek, two-hundred-seventh slice (2026-12-23)
-- The `lexU` pack chain reads.
namespace Lambek

/-- Lex-u chain reads. -/
theorem lex_u_chain_reads :
    transpileFileEntrance
        "lexU : [[~toks] [~tab] [~bk] ntab m nd [~rest]] ?\n\trest ' 1 :\n\t\t(hexVal (rest ' 0)) >= 0 : lexU [toks, tab, bk, ntab, m * 16 + (hexVal (rest ' 0)), nd + 1, tailC rest]\n\t\tnd >= 1 : lexGo [[[7, m], toks], tab, bk, ntab, rest]\n\tlexName [[[1, 0], toks], tab, bk, ntab, [0u75, 0], rest]\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\naxiom lexU_branch_open : List Int → List Int → List Int → Int → Int → Int → List Int → List Int\ndef lexU : List Int → List Int → List Int → Int → Int → Int → List Int → List Int := fun toks tab bk ntab m nd rest => lexU_branch_open toks tab bk ntab m nd rest\nend Signet\n"
    := by native_decide

end Lambek
