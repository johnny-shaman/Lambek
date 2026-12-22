import Lambek.TwoHundredTenthSlice

-- Lambek, two-hundred-eleventh slice (2026-12-23)
-- The `lexEmitRev` pack chain reads.
namespace Lambek

/-- Lex-emit-rev chain reads. -/
theorem lex_emit_rev_chain_reads :
    transpileFileEntrance
        "lexEmitRev : [[~toks] [~tab] [~bk] ntab [~rest]] [~acc] ?\n\tlexEmitGo [toks, tab, bk, ntab, acc, rest] findBk bk acc\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\naxiom lexEmitRev_branch_open : List Int → List Int → List Int → Int → List Int → List Int → List Int\ndef lexEmitRev : List Int → List Int → List Int → Int → List Int → List Int → List Int := fun toks tab bk ntab rest acc => lexEmitRev_branch_open toks tab bk ntab rest acc\nend Signet\n"
    := by native_decide

end Lambek
