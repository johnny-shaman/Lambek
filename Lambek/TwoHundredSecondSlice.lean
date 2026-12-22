import Lambek.TwoHundredFirstSlice

-- Lambek, two-hundred-second slice (2026-12-23)
-- The `lexStrEmit` pack-plus-id chain reads.
namespace Lambek

/-- Pack-plus-id chain reads. -/
theorem pack_plus_id_chain_reads :
    transpileFileEntrance
        "lexStrEmit : [[~toks] [~tab] [~bk] ntab acc [~rest]] id ?\n\tid = -1 : lexGo [[[6, ntab + 1], toks], [acc, tab], bk, ntab + 1, rest]\n\tlexGo [[[6, id], toks], tab, bk, ntab, rest]\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\naxiom lexStrEmit_branch_open : List Int → List Int → List Int → Int → List Int → List Int → Int → List Int\ndef lexStrEmit : List Int → List Int → List Int → Int → List Int → List Int → Int → List Int := fun toks tab bk ntab acc rest id => lexStrEmit_branch_open toks tab bk ntab acc rest id\nend Signet\n"
    := by native_decide

end Lambek
