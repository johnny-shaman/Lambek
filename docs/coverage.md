# Coverage

Sign has no further extension coming; what remains is library
definitions. So covering ordinary Sign is covering the language.
The transpiler itself is mostly erasure: Sign types erase to Lean
types, closed parts emit as plain Lean, and the Sign layer shows
only where absence (`!_`) does.

## Covered

- Definitions: first wins, snapshot, name/content exchangeable
- Mouths `x? …`, parenthesized references `(x y)? …`, defaults
- Point-free arrows `[+ n]`, composition, application weakest
  (spec reading: `f 3 + 1` is `f (3 + 1)`)
- Coproduct sequences by adjacency, resolution, `!_` seats drop
- Products `a, b`, vessels `[1 2 3]`, map `[+ 2,]`
- Ranges `[a ~ b]` and the family `~+ ~- ~* ~/ ~^`
- Structs `[x: 1 y: 2]`, field get, missing field is `!_`
- Comparison's two domains, equality chains, get `'`
- Characters `0u…`, strings, addresses `0x…`, words `0r…`/`0b…`
- Branching as the void chain, recursion, delay `$` / force `@`
- IO `#` / `@`, modules `io@`, selective import `say : say @ io@`
- Operator overloading, operator tiers, attached negatives
- Numbers: maximum-precision FPU, double-double on the proof side
- Whole programs: definitions to `def`, bare lines to numbered
  sequents `sequenceN`
- Proof forms: direct, contradiction, induction, computation, diagram

## Remaining

The text inventory is read. What remains is depth, not breadth:
one reader that walks a whole file through every form above, and
correctness lemmas widened by induction over that reader. The
adjunction is the proof; Lawvere's fixed point is inside.

The boundary of depth: until the adjunction's triangles commute
for every form — the reader walks a whole file, correctness is
said by induction over that reader, and round trips agree form by
form. Past that boundary, formalization for its own sake would
erase the good of the deductive model; what remains beyond it is
library definitions.

## Backend candidate: PennyLane 2.0

PennyLane 2.0 (open beta, released 2026-12-16) integrates
resource profiling and quantum compilation in one pipeline;
`pip install --pre pennylane2` brings the Catalyst compiler with
it. Source: https://www.pennylane.ai/blog/2026/12/pennylane2-release-2.0.0b1

As a Lambek backend candidate, it sits beside Q (quantum itself,
independent) and Q2F (the bridge to classical logic): ordinary
Sign writing, read through Q2F, could target a quantum compiler
pipeline like this one. Candidate only; not adopted.

## Program reader wiring (2026-12-19, slices 71–79)

The extended reader is wired into the program reader: mouths
with parameter substitution, vessels, multiplication, struct
fields (lens get, prism set), range, get, comparison (failure
is absence), spread seats, delay/force, selective import, the
fraction literal body in the common meadow, indentation block
contents, and whole fragments measured through `transpileFileVessel`.
The honest edge: real self-host files have not yet been tested
whole; the reader is form-by-form plus partial unification, not
yet a complete reader for arbitrary Sign source.

## Signet

Signet is another name for Lambek: the type system made out
of Lambek, where a proposition is a type and a tactic is
sequent calculus made explicit. Sign is a regular language
over the Lambek calculus, which is what makes this possible.
The skew Boolean is a selector (K/SK), skewed by specification.

## Measured corrections (2026-12-20, slices 83–88)

Extensional checking runs through the translation itself:
one tree is emitted and evaluated, so the kernel makes the
connection. Value definitions carry their own type
(`Int × Int`, `List Int`); two mouths are `Int → Int → Int`
with the body kept. Emission is namespace-wrapped; an
undefined name is absence with a warning; what cannot be
translated is emitted as absence or a ledger axiom, never
silently dropped. A bare line's sequent carries the
evaluated value on the right, `(add 3) = 4`.

Honest edges: the two-mouth body still drops in text
reading, variable names emit as `x1`, indentation branches
are not yet wired into `transpileFileVessel`, and evaluated
values are not yet automatic for every bare line.
