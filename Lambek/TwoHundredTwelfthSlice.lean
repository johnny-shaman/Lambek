import Lambek.TwoHundredEleventhSlice

-- Lambek, two-hundred-twelfth slice (2026-12-23)
-- The `lexEmitGo` pack chain reads.
namespace Lambek

/-- Lex-emit-go chain reads. -/
theorem lex_emit_go_chain_reads :
    transpileFileEntrance
        "lexEmitGo : [[~toks] [~tab] [~bk] ntab [~acc] [~rest]] id ?\n\tid = -1 & ntab = 0 : lexGo [[[2, 1], toks], [acc, 0], bkPut bk ((headW acc) % 64) [1, acc], 1, rest]\n\tid = -1 : lexGo [[[2, ntab + 1], toks], [acc, tab], bkPut bk ((headW acc) % 64) [ntab + 1, acc], ntab + 1, rest]\n\tlexGo [[[2, id], toks], tab, bk, ntab, rest]\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\naxiom lexEmitGo_branch_open : List Int → List Int → List Int → Int → List Int → List Int → Int → List Int\ndef lexEmitGo : List Int → List Int → List Int → Int → List Int → List Int → Int → List Int := fun toks tab bk ntab acc rest id => lexEmitGo_branch_open toks tab bk ntab acc rest id\nend Signet\n"
    := by native_decide

end Lambek
