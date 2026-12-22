import Lambek.TwoHundredSeventhSlice

-- Lambek, two-hundred-eighth slice (2026-12-23)
-- The `lexW` pack chain reads.
namespace Lambek

/-- Lex-w chain reads. -/
theorem lex_w_chain_reads :
    transpileFileEntrance
        "lexW : [[~toks] [~tab] [~bk] ntab hi lo base letter nd [~rest]] ?\n\trest ' 1 :\n\t\t(digVal base (rest ' 0)) >= 0 : lexW [toks, tab, bk, ntab, wHi hi lo base digVal base (rest ' 0), wLo lo base digVal base (rest ' 0), base, letter, nd + 1, tailC rest]\n\t\tnd >= 1 : lexGo [[[8, lo, hi], toks], tab, bk, ntab, rest]\n\tlexName [[[1, 0], toks], tab, bk, ntab, [letter, 0], rest]\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\naxiom lexW_branch_open : List Int → List Int → List Int → Int → Int → Int → Int → Int → Int → List Int → List Int\ndef lexW : List Int → List Int → List Int → Int → Int → Int → Int → Int → Int → List Int → List Int := fun toks tab bk ntab hi lo base letter nd rest => lexW_branch_open toks tab bk ntab hi lo base letter nd rest\nend Signet\n"
    := by native_decide

end Lambek
