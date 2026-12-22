import Lambek.TwoHundredFifteenthSlice

-- Lambek, two-hundred-sixteenth slice (2026-12-23)
-- The `lexStrEmitRev` pack shape reads.
namespace Lambek

/-- Lex-str-emit-rev pack reads. -/
theorem lex_str_emit_rev_pack_reads :
    transpileFileEntrance
        "lexStrEmitRev : [[~toks] [~tab] [~bk] ntab [~rest]] acc ?\n\tlexStrEmit [toks, tab, bk, ntab, acc, rest] findBk bk acc\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\naxiom lexStrEmitRev_branch_open : List Int → List Int → List Int → Int → List Int → List Int → List Int\ndef lexStrEmitRev : List Int → List Int → List Int → Int → List Int → List Int → List Int := fun toks tab bk ntab rest acc => lexStrEmitRev_branch_open toks tab bk ntab rest acc\nend Signet\n"
    := by native_decide

end Lambek
