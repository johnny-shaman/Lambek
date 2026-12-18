# Lambek: mapping Sign to Lean (draft, 2026-12-12)

Premise: in Sign, a proposition and its proof are the same text; the
distinction lives in the reading — "read as a proof". The back end is
transpilation to Lean. Speed is irrelevant. We proceed slowly.

## Units

- One file = one scope → one Lean namespace / module.
- One definition → one Lean declaration (`def` or `theorem`). The left of `?`
  in `*.st` (the mouth) is the hypothesis / domain, the right is the
  conclusion / codomain, and the body is the proof term itself.

```
-- *.st:  f : left ? right      the body, read as a proof
def f : ⟦left⟧ → ⟦right⟧ := ⟦body⟧
```

## Mapping table (first draft)

| Sign | Lean | Notes |
|---|---|---|
| `!_` (absence) | `Value.void` inside `Part (Value ⟦T⟧)` | a known absence, once the computation has arrived |
| a present value | `Part.some (Value.val x)` | arrival is `Dom`; the payload is inside |
| non-arrival | `Part` with empty domain | strict: never arriving stays absent |
| product `a , b` | `Prod` | per-factor records become nested `Prod` |
| coproduct | `Sum` | |
| list / cons | `List` | whether the terminator is `[]` or absence: to decide |
| function `?` | `→` (Pi type) | the shape of the mouth is the shape of the argument |
| `$` (delay) | `Unit → α`, or just `α` on the proof side | delay is an execution concern; read as a proof it may vanish |
| `@` (force) | application | |
| `A` (open slot) | close to `∀ α` | one slot of the ledger left open |
| `?` (unresolved) / human assertion | a Lean `axiom` declaration | `#print axioms` audits the trust boundary as-is |
| IO (the outside of `#` / `@`) | `axiom` / opaque | the outside world can only be posited, as an axiom |
| `==` (deep equality of data) | Lean `=` | equality of contents, not of type identity |

## Two large decisions

### 1. Encoding partiality — decided: `Part`

Lean only admits total functions, so Sign's recursion and `!_` need a home.

- Option A: `Option` + fuel. Computable, checkable by `#eval`, continuous
  with the countdown form. Proofs take the shape "present, given enough fuel".
- Option B: `Part α`, Lean's standard partial value. Being defined is itself
  a proposition. Not computable, but the most direct reading as a proof.

**Decision (2026-12-12): Option B, `Part`.**
Presence is the proposition `Part.Dom` itself. Consistent with the premise
that neither speed nor computability is required.

**Refinement (2026-12-18): two layers.** `Part` alone would make arithmetic
strict — one `!_` brings the whole computation down. That was tried before
and hurt: it fights the binding law (`g !_ = g`) and the survival law
(`7 + !_ = 7`; `!_` binds nothing, the operation stands on the present
operands). So the Lean side also encodes the survival law, by keeping the
layers apart:

- `Part` outside, strict: a computation that never arrives stays absent.
- `Value.void` inside: a known `!_`, with a decidable tag, so survival is
  definable without classical logic (`Part.Dom` is a proposition and not
  decidable in general).

A Sign computation of type `T` is `Part (Value ⟦T⟧)`. Measured in
`Lambek/SecondSlice.lean`: `[+ 2] !_ = 2`, `[+ 2] 5 = 7`, arrival preserved
exactly, all with no axioms.

### 2. Where numbers go

Execution puts pure numbers on the maximum-precision FPU. On the proof side:

- `Float` is a poor proof citizen (thin axioms).
- `ℚ` or `ℝ` closes mathematically. Integer-born things (addresses,
  characters, bit words) belong on the `ℤ` / `UInt64` side.
- The same reading split appears here: read as a proof, a number is a
  mathematical number.

## The spec reading is normative

The transpiler follows the specification's reading, not any implementation's
habit. Example (found 2026-12-13): in the spec, binary operators bind more
strongly than application (application is tier 10.4, addition tier 13), so
`f 3 + 1` reads as `f (3 + 1)`. An implementation that reads it as
`(f 3) + 1` diverges from the spec, and the correctness direction exists
precisely to catch that kind of divergence: the semantics in Lean is the
spec's semantics, and the transpiler is proved against it.

## Coproduct resolution is a quantale

Coproduct (adjacency) resolution depends on context, and the priority of
contexts is ordered. Function application binds weakest of all, inside
the coproduct: the coproduct gathers first, application last. When the
coproduct's object is a list, `push` / `unshift` / `concat` are products
of the same layer — one monoid, one tier — so gathering a sequence and
extending it are the same operation at the same strength, and only then
does the weakest context, application, fire. Above adjacency (tier 11)
sit ranges (12), comparisons (13), addition (14), up to `get` (18). Resolution can be interpreted in a quantale: contexts
form a complete lattice under the priority order, composing contexts is
the tensor, and resolution is the join. The load-bearing law is that
tensor distributes over joins — resolving before composing and resolving
after composing give the same answer. That distributivity is exactly
what a missing resolution stage breaks: each site picks its own local
priority, the picks disagree across compilation stages, and the
self-hosting ladder escapes its fixpoint. In Lambek terms, the category
of arrows is enriched over this quantale: an arrow carries a context
weight, composition multiplies weights, and coproduct resolution joins
them. (Noted 2026-12-18, when the missing resolution stage was found to
be the reason the ladder would not close.)

## Does the transpiler need `*.st`?

As a transpiler alone, probably not. Closed shapes — mouths, products,
sequences, struct fields — map directly to Lean types, and the kernel
checks the result. The ledger earns its place on the proof side, not
the translation side: it is where openness is written down. Theorem
proving usually has no word for this — a remaining goal, a hole, a
`sorry`, an axiom dependency — but none of those write "this is not
decided" into the type itself. The `?` in `*.st` does. So: direct
Lean types are the main line; `*.st` runs alongside as the ledger of
what is open, what the address types are, and what coverage a type
assignment rests on. For a closed program the ledger is nearly empty,
and that emptiness is itself the audit.

## First step

Hand-translate one smallest example, Sign → Lean, and pass it through the
Lean kernel. Candidates: the identity `_`, or a partial application like
`[+ 2]`. Once it passes, only the rows of the table actually used become
"measured".
