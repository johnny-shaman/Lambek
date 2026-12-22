import Lambek.TwoHundredthSlice

-- Lambek, two-hundred-first slice (2026-12-23)
-- The pack-with-counter guard chain reads
-- as a named open branch (`lexNl` shape).
namespace Lambek

/-- Pack counter chain reads. -/
theorem pack_counter_chain_reads :
    transpileFileEntrance
        "lexNl : [[~toks] [~tab] [~bk] ntab m [~rest]] ?\n\trest ' 0 = 0u09 : lexNl [toks, tab, bk, ntab, m + 1, tailC rest]\n\tlexGo [[[5, m], [[4, 0], toks]], tab, bk, ntab, rest]\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\naxiom lexNl_branch_open : List Int → List Int → List Int → Int → Int → List Int → List Int\ndef lexNl : List Int → List Int → List Int → Int → Int → List Int → List Int := fun toks tab bk ntab m rest => lexNl_branch_open toks tab bk ntab m rest\nend Signet\n"
    := by native_decide

end Lambek
