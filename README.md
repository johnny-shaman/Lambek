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

Just started, deliberately slowly. See `docs/lean-mapping.md` for the first
draft of the Sign → Lean mapping, and `Lambek/FirstSlice.lean` for the
smallest hand-translated example.

## License

Lambek is developed under the Sign Language License. Use without support
is free for everyone; proving mathematics is free, support included;
industrial support is licensed through the Sign side.
See `docs/license-model.md`.
