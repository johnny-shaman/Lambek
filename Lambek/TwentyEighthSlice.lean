import Lambek.TwentySeventhSlice

-- Lambek, twenty-eighth slice (2026-12-18)
-- Connecting the pieces: one tree for ordinary Sign, one evaluator,
-- one emitter. A whole small program — definitions and a call —
-- goes in one end and Lean text comes out the other, with the
-- semantics riding alongside so the two directions cannot drift.
namespace Lambek

/-- One tree for the fragment built so far. -/
inductive SExpr where
  | lit : Int → SExpr
  | void : SExpr
  | var : Nat → SExpr
  | add : SExpr → SExpr → SExpr
  | mul : SExpr → SExpr → SExpr
  | pow : SExpr → SExpr → SExpr
  | seqNil : SExpr
  | seqCons : SExpr → SExpr → SExpr
  | pair : SExpr → SExpr → SExpr
  | mouth : String → SExpr → SExpr
  | call : String → SExpr → SExpr
deriving DecidableEq, Repr

/-- Multiplication with survival, like addition. -/
def mulValue : Value Int → Value Int → Value Int
  | Value.void, y => y
  | x, Value.void => x
  | Value.val a, Value.val b => Value.val (a * b)

def mulSign (x y : Sign Int) : Sign Int :=
  ⟨x.Dom ∧ y.Dom, fun h => mulValue (x.get h.1) (y.get h.2)⟩

/-- Power with survival. -/
def powValue : Value Int → Value Int → Value Int
  | Value.void, y => y
  | x, Value.void => x
  | Value.val a, Value.val b => Value.val (a ^ b.toNat)

def powSign (x y : Sign Int) : Sign Int :=
  ⟨x.Dom ∧ y.Dom, fun h => powValue (x.get h.1) (y.get h.2)⟩

/-- Direction 2: evaluate under an environment and a program. -/
def evalS (prog : Program) (env : List (Sign Int)) : SExpr → Sign Int
  | SExpr.lit n => lit n
  | SExpr.void => voidSign
  | SExpr.var i => lookupEnv env i
  | SExpr.add a b => addSign (evalS prog env a) (evalS prog env b)
  | SExpr.mul a b => mulSign (evalS prog env a) (evalS prog env b)
  | SExpr.pow a b => powSign (evalS prog env a) (evalS prog env b)
  | SExpr.seqNil => voidSign
  | SExpr.seqCons _ rest => evalS prog env rest
  | SExpr.pair a _ => evalS prog env a
  | SExpr.mouth _ body => evalS prog env body
  | SExpr.call name arg => call prog name (evalS prog env arg)

/-- Direction 1: emit Lean text for the same tree. -/
def emitS : SExpr → String
  | SExpr.lit n => s!"(lit {n})"
  | SExpr.void => "voidSign"
  | SExpr.var 0 => "x"
  | SExpr.var i => s!"x{i}"
  | SExpr.add a b => s!"(addSign {emitS a} {emitS b})"
  | SExpr.mul a b => s!"(mulSign {emitS a} {emitS b})"
  | SExpr.pow a b => s!"(powSign {emitS a} {emitS b})"
  | SExpr.seqNil => "(resolveSeats [])"
  | SExpr.seqCons a rest => s!"(gather {emitS a} {emitS rest})"
  | SExpr.pair a b => s!"(pairSign {emitS a} {emitS b})"
  | SExpr.mouth param body => s!"(fun {param} => {emitS body})"
  | SExpr.call name arg => s!"({name} {emitS arg})"

/-- The whole program, end to end:
      succ : [+ 1]
      succ 0 = 1
    as one tree, evaluated. -/
theorem end_to_end_eval :
    evalS [("succ", Arrow.addN 1)] [] (SExpr.call "succ" (SExpr.lit 0))
      = lit 1 := rfl

-- And emitted: the same program as Lean text.
set_option maxRecDepth 65536 in
theorem end_to_end_emit :
    emitS (SExpr.call "succ" (SExpr.lit 0)) = "(succ (lit 0))" := rfl

/-- A mouth through both directions at once. -/
theorem mouth_both_ways :
    (evalS [] [lit 41]
        (SExpr.mouth "x" (SExpr.add (SExpr.var 0) (SExpr.lit 1)))).get
        ⟨trivial, trivial⟩
      = Value.val 42 := rfl

set_option maxRecDepth 65536 in
theorem mouth_emit :
    emitS (SExpr.mouth "x" (SExpr.add (SExpr.var 0) (SExpr.lit 1)))
      = "(fun x => (addSign x (lit 1)))" := rfl

#print axioms end_to_end_eval
#print axioms mouth_both_ways

end Lambek
