# Lambek

A theorem-proving system written in [Sign](https://github.com/johnny-shaman/Sign).

In Sign, a proposition and its proof are the same text. What distinguishes
them is the reading: read as a proof, the text is the proof. Sign programs
form a regular language over the Lambek category — the set of texts a finite
recognizer accepts and the set of normal forms of morphisms coincide, in both
directions. Reading is therefore already normalization, and already proof
checking.

Lambek takes this seriously as a proof assistant:

- **Front end**: Sign itself. No separate proof language, no tactic language
  bolted on. You write Sign; read as a proof, it is one.
- **Back end**: transpilation to [Lean](https://lean-lang.org/), whose kernel
  checks the result. Execution goes to LLVM; proof goes to Lean. Two exits
  from the same text.
- **Partiality**: `!_` (absence) and presence are received by Lean's `Part`.
  Being present is the proposition `Part.Dom` itself.
- **Trust boundary**: whatever the type ledger (`*.st`) leaves open — a `?`,
  a human-written assertion, the outside of IO — becomes a Lean `axiom`.
  `#print axioms` then audits the whole boundary at once. The danger stays
  visible, in the ledger and in the proof alike.

Speed does not matter here. A proof only has to be right.

The purpose behind Lambek is the common meadow: associativity,
commutativity, distributivity, and the relations of negative, 0, 1
— `x + (-x) = 0x`, not plain 0 — with the absorbing element and
inverse `x * x^-1 = 1 + 0x^-1`, `(1 + 0x)^-1 = 1 + 0x` (a fixed
point), `0^-1 = α`, `x + α = α`. This gives a bundle of rings;
complex numbers carrying the absorbing element then handle every
calculation. A fraction literal is where this becomes convenient:
`3/4` written attached is born a fraction, `3 / 4` spaced is
division evaluated, and `3/0 * 0 = 3` because the fraction is not
crushed to an error first — the inverse cancels against the
multiplication.

The goal is that any form of proof can be written. Not one preferred
style — direct, by contradiction, by induction, by computation, by
diagram — but every form, in the same text, with the reading deciding
which form it is. A proof assistant that only admits one form of proof
has mistaken its house style for logic.

For example: write the proposition you want to prove in Sign, and the
answer already comes out as something proved in the sequent calculus.
The context on the left of the turnstile is the mouths and the gathered
sequence; composition of arrows is cut; reading the text normalizes the
derivation. You do not first state a proposition and then go looking for
its proof — stating it in Sign, in a form that reads, is already the
derivation, and what remains open shows up as `!_` or as an axiom in the
ledger, never as silence.

```sign
succ : [+ 1]
succ 0 = 1
```

The equation is the proposition; reading the left-hand side normalizes
it to `1`, and that reading is the proof. No tactic script follows.
Even if a rewrite `rw succ [+ 1]` is happening implicitly — unfolding
the name to its contents before computing — it is the same proof: in
Sign a name and its contents are exchangeable, so making the rewrite
explicit adds no step, it only spells out a reading that was already
there. Calling a defined name is the trivial rewrite
`rw name → [name] → [contents]`, and it can literally be done as text
substitution in preprocessing — the triviality is not a metaphor, it is
an implementation fact. That triviality is, in a sense, all of Sign.

It also means Sign is reverse mathematics made into a language: you
write a new axiom system as definitions, and proofs inside it are
automatic, because reading is normalization. Even a tyrannical
definition like `[?] :` — defining the open slot itself — is writable;
what it costs shows up in the ledger, as an axiom you chose, not as a
hidden assumption. And because a diagram is a set of paths and paths
that read the same are the same proof, commuting diagrams are native:
there is no separate diagram chase after the text.

The language design itself is a deductive model, so proof here is
induction and adjunction: induction over the structure as written,
adjunction between the two directions of reading. Deduction is
cheaper for the brain than induction from cases; induction over
the tree is not case-collecting, it is following the structure the
deduction already laid down.

Proof here is by adjunction alone. Sign looks natural because of
an adjunction; where a reading feels wrong, the transformation is
broken, and the discomfort is the diagnostic. Correctness is not
"no contradiction in each case" — it is commutativity, structure
preserved under transformation. The transpiler erases Sign types
to Lean types, and what is checked is that the adjunction holds:
reading and emitting are the two directions, and they agree.

Dependence on an axiom system is not a proof. Inside the system it
reads as one, but from outside it is only conditional: *if* the axioms
are granted. So dependence is never hidden — it is written in the
ledger and audited by `#print axioms`. No dependence means
unconditional; a named dependence is the condition, spelled out.

The self-reference here is of the other kind. A name and its contents
are exchangeable, so the system contains its own rewriting trivially:
what is written is already the proof. That is not the self-reference
that incompleteness breaks; it is self-reference by completeness —
the text does not point at its proof from outside, it is the proof,
read.

## Status

Built slice by slice, each kernel-checked before it lands: the
semantics of ordinary Sign (survival law, coproduct resolution as a
quantale, products, sequences, ranges, structs, comparison's two
domains, get, characters and strings, branching as the void chain,
recursion, references and defaults, IO, operator overloading,
modules, numbers as double-doubles), a reader for actual Sign text,
and a transpiler from whole Sign programs to plain Lean text —
definitions become `def`s, bare lines become numbered sequents
(`sequence0`, `sequence1`, …), because a bare line is a derivation.
Proof forms stand side by side: direct, by contradiction, by
induction, by computation, by diagram. Correctness lemmas for the
transpiler have begun. See `docs/lean-mapping.md` for the Sign → Lean
mapping. The transpiler alone does not need the type ledger (`*.st`);
the ledger is where openness is written down, and for a closed
program it is nearly empty — that emptiness is the audit.

Sign itself has no further extension coming: what remains is
defining libraries in it. So Lambek's fragment is not a subset
waiting for the language to grow — covering ordinary Sign is
covering the language, and the rest is library definitions,
which transpile like any other definitions.

## License

Lambek is developed under the Sign Language License. Use without support
is free for everyone; proving mathematics is free, support included;
industrial support is licensed through the Sign side.
See `docs/license-model.md`.
