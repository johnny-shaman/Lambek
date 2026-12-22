import Lambek.TwoHundredThirdSlice

-- Lambek, two-hundred-fourth slice (2026-12-23)
-- The `lexZero` pack chain reads.
namespace Lambek

/-- Lex-zero chain reads. -/
theorem lex_zero_chain_reads :
    transpileFileEntrance
        "lexZero : [[~toks] [~tab] [~bk] ntab [~rest]] ?\n\t(tailC rest) ' 0 = 0u75 : lexU [toks, tab, bk, ntab, 0, 0, tailC (tailC rest)]\n\t(tailC rest) ' 0 = 0u72 : lexW [toks, tab, bk, ntab, 0, 0, 16, 0u72, 0, tailC (tailC rest)]\n\tlexNum [toks, tab, bk, ntab, 0, rest]\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\naxiom lexZero_branch_open : List Int → List Int → List Int → Int → List Int → List Int\ndef lexZero : List Int → List Int → List Int → Int → List Int → List Int := fun toks tab bk ntab rest => lexZero_branch_open toks tab bk ntab rest\nend Signet\n"
    := by native_decide

end Lambek
