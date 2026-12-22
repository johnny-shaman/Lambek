import Lambek.HundredNinetyNinthSlice

-- Lambek, two-hundredth slice (2026-12-23)
-- The `lexDisp` dispatch chain reads
-- as a named open branch.
namespace Lambek

/-- Lex-disp chain reads. -/
theorem lex_disp_chain_reads :
    transpileFileEntrance
        "lexDisp : [[~toks] [~tab] [~bk] ntab [~rest]] n ?\n\tn = 0u0A : lexNl [toks, tab, bk, ntab, 0, tailC rest]\n\tn <= 0u20 : lexGo [toks, tab, bk, ntab, tailC rest]\n\tlexGo [toks, tab, bk, ntab, tailC rest]\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\naxiom lexDisp_branch_open : List Int → List Int → List Int → Int → List Int → Int → List Int\ndef lexDisp : List Int → List Int → List Int → Int → List Int → Int → List Int := fun toks tab bk ntab rest n => lexDisp_branch_open toks tab bk ntab rest n\nend Signet\n"
    := by native_decide

end Lambek
