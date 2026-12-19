import Lambek.NinetySecondSlice

-- Lambek, ninety-third slice (2026-12-20)
-- The mouth takes its parameters together: `dot : x y ? x * y`.
-- Names before `?` are the mouth's seats, in order; the body
-- follows. One `?`, several seats.
namespace Lambek

/-- Parse `name : p q ? body` with a name-mul body. -/
def parseTwoMouthDef : List Tok → Option Line
  | [Tok.name name, Tok.colon, Tok.name p, Tok.name q,
     Tok.question, Tok.name a, Tok.star, Tok.name b] =>
      some (Line.defn name
        (SExpr.mouth p
          (SExpr.mouth q
            (substTwo p q
              (SExpr.mul (SExpr.call a SExpr.void)
                (SExpr.call b SExpr.void))))))
  | _ => none


theorem dot_two_seats_emits :
    (parseTwoMouthDef (tokenize 100 "dot : x y ? x * y".toList)).map
        (emitTypedLineNamed [])
      = some "def dot : Int → Int → Int := (fun x => (fun y => (x * y)))"
    := by native_decide

end Lambek
