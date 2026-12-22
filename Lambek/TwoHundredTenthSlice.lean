import Lambek.TwoHundredNinthSlice

-- Lambek, two-hundred-tenth slice (2026-12-23)
-- The name-reading pack chain reads.
namespace Lambek

/-- Name pack chain reads. -/
theorem name_pack_chain_reads :
    transpileFileEntrance
        "lexName : [[~toks] [~tab] [~bk] ntab [~acc] [~rest]] ?\n\trest ' 1 :\n\t\tisNameChar (rest ' 0) : lexName [toks, tab, bk, ntab, [rest ' 0, acc], tailC rest]\n\t\tlexEmit [toks, tab, bk, ntab, acc, rest]\n\tlexEmit [toks, tab, bk, ntab, acc, rest]\n\nlexEmit : [[~toks] [~tab] [~bk] ntab [~acc] [~rest]] ?\n\tlexEmitRev [toks, tab, bk, ntab, rest] (revCons acc)\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\naxiom lexName_branch_open : List Int → List Int → List Int → Int → List Int → List Int → List Int\ndef lexName : List Int → List Int → List Int → Int → List Int → List Int → List Int := fun toks tab bk ntab acc rest => lexName_branch_open toks tab bk ntab acc rest\naxiom lexEmit_branch_open : List Int → List Int → List Int → Int → List Int → List Int → List Int\ndef lexEmit : List Int → List Int → List Int → Int → List Int → List Int → List Int := fun toks tab bk ntab acc rest => lexEmit_branch_open toks tab bk ntab acc rest\nend Signet\n"
    := by native_decide

end Lambek
