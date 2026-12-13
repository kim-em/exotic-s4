# C3 marked sewing: reflection must precede associativity

Worker p37-c3-associativity starts from merged
[#2071](https://github.com/kim-em/exotic-s4/pull/2071), at `3fe503e0a`.
The requested first construction encounters an orientation obstruction in
that operation. This PR proves the obstruction; it does not construct the
induced marked sewings, the prefoam associator or the rounded-Hom adapter.
Evaluation and BHPW (2.10) remain outside this worker's scope.

## The binary operation and the first missing construction

Write `S(F,G)` for the existing `MarkedWebSewing.webPrefoam`, with its
specified common marked web and local blue-side compatibility. This
notation is only used in this note. Its boundary retains the first input's
external flags with their original directions and the second input's flags
with reversed directions. Both formulas are proved in
[`MarkedSewingOrientation`](../ExoticS4/Lib/Gl2/Blanchet/MarkedSewingOrientation.lean).
`MarkedWebSewing.ends_orientation`, on the other hand, requires the two
occurrences of every common flag to have equal directions **before**
reflection.

Suppose `D : MarkedWebSewing F G` and `E : MarkedWebSewing G H` are original
selections, and a common vertex `v` of `E` is not sewn by `D`. In the output
of `D` its retained occurrence is `Sum.inr ⟨E.vertexLeft v, hv⟩`. An induced
sewing from `D.webPrefoam h` to unchanged `H`, with this occurrence matched
to `E.vertexRight v`, would require

```text
not(direction_G(v)) = direction_H(v) = direction_G(v).
```

`no_induced_sewing_right` proves this is impossible. It quantifies over
**every** candidate induced `MarkedWebSewing` and its proposed vertex,
with the required original vertex matching. The contradiction uses only
the distinguished red flag; it precedes enumeration of regular paths,
new marked points, boundary-circle comparisons, genera and dots. It is
not an unproved injectivity or termination condition. The theorem does
not prohibit a sewing with a differently oriented third input or a
different vertex matching.

## A canonical associator for the unchanged operation is impossible

For any actual binary sewings giving both parenthesizations, a third-input
vertex which survives them has directions

```text
S(S(F,G),H):  not(direction_H(v))
S(F,S(G,H)):  not(not(direction_H(v))) = direction_H(v).
```

`no_reflected_associator_at_right_vertex` proves that there is no
`TauCeti.ClosedWeb.Iso` between those two output webs which sends this
vertex to its corresponding original occurrence and preserves the local
flags. Hence a prefoam isomorphism with the requested canonical external
identification cannot exist for the unchanged operation. This does not
claim that the two unoriented webs, or webs with unrestricted vertex
permutations, can never be isomorphic.

[`EmptyMarkedSewing`](../ExoticS4/Lib/Gl2/Blanchet/EmptyMarkedSewing.lean)
constructs genuine empty common-web selections for arbitrary prefoams.
They sew no intervals or circles and have no common vertices or ports;
ordered blue-side compatibility is proved. `emptyRightVertex` retains
each actual second-input vertex. `empty_no_reflected_associator` applies
the obstruction to these selections and their actual intermediate
`WebPrefoam` outputs. Thus it already occurs for valid empty selections,
for example when the third prefoam is `ThetaPrefoam.foam`. It is not an
inconsistency caused by assuming nonexisting induced markings. The result
applies to closed trivalent boundary webs as well as to the marked
partial-boundary setting; it does not assert an obstruction when the
third boundary has no trivalent vertices.

## Required correction and the assigned order

The binary operation is a reflected sewing pairing. To obtain stacking,
the relative incoming/outgoing boundary convention must be implemented
explicitly. If `R` denotes actual reflection of a prefoam, ordinary
orientation-preserving stacking should use `S(F,R(G))`, with common flags
of `F` and `R(G)` matched before the reflection built into `S`. On the
original foams these flags have opposite induced directions. This is a
proposed construction, not a newly assumed reflection or associator.
It must define reflection on interval endpoints, regular subdivisions,
corner permutations, ordered binding sides, cut surfaces and dots, and
compare it with the actual rounded-Hom boundary. Negating one Boolean or
supplying an isomorphism of final outputs does not implement it.

With the existing pairing, an orientation-consistent triple comparison
has the form

```text
S(S(F,G),H)  versus  S(F,S(G,R(H))).
```

Both sides have original-input signs `(+,-,-)`. This formula states only
the necessary orientation correction: its induced marked selections and
full isomorphism remain unconstructed. More generally one can construct
oriented partial gluing directly and compare it to `S` with reflection.
No orientation-reversing automorphism of an original web should be
assumed to repair the problem: the requested canonical comparison must
retain the actual original flags.

Consequently the assigned steps have the following status:

1. Transporting the remaining original `G`–`H` marked sewing to
   `S(F,G)` and unchanged `H`, with the original common vertices, is
   disproved whenever such a vertex remains. Induced marked sewings with
   the corrected reflection convention, including regular boundary points
   and whole circles, remain unconstructed.
2. General associativity of incoming/outgoing composition up to a
   prefoam isomorphism remains unproved. For the unchanged reflected
   operation the canonical version is disproved as above. Neither
   `BindingContinuation.trace_trace` nor equality of facet sums removes
   the direction obstruction.
3. The direct adapter from `TauCeti.WebWithBoundary` to the rounded Hom
   boundary remains unconstructed. The assigned order stops at step 1;
   no weaker adapter is presented as its replacement.
4. The remaining C3 requirements of #2033 are specified below.

## What the signed spatial disk action still needs from C3

The binary cut surfaces and output prefoam of #2071 retain actual connected
facets, attachments, nonnegative genera, summed dots and the proved
componentwise Euler characteristic. Their gluing of each regular interval
subtracts one and their gluing of a whole regular circle subtracts zero.
These results are unchanged.

For the signed spatial disk action in
[#2033](https://github.com/kim-em/exotic-s4/pull/2033), C3 still needs:

- The rounded-Hom adapter with the correct incoming/outgoing and
  reflection conventions, including the regular boundary points.
- Actual induced marked sewings on intermediate outputs for that
  convention, followed by the general associator preserving external
  flags, incidence, interval and circular bindings, ordered sides,
  connected facets, genera and dots.
- Units and coherence of those identifications, and interchange with
  planar placement; an endpoint continuation identity alone is insufficient.
- The independent signed saddle relation and preservation under gluing
  in BHPW (2.10), l.514–520 and l.774 (p35's task), compatibility with every
  complementary closing foam, and descent of composition and planar
  placement through the closed-evaluation radicals.
- The comparison of the abstract boundary-state presentations with
  embedded foams and their relations. Separate interval-matching and
  corner-permutation summands do not yet give the boundary web state space.

The further signed open comparison, coherent planar motion and spatial
recovery, and full-bar self-gluing in F l.263–266 remain the downstream
requirements recorded in #2033. No C9 hypothesis or the existing
`exists_derivedGluingTheory` admission in `Lib/Gluing/Theory.lean` is removed.

## Paper check

No false paper assertion is established. BHPW l.601–603 explicitly places
`ω₁` at the top and `−ω₀` at the bottom and defines composition by stacking.
Its rounded Hom identification at l.616–620 and contravariant involution
at l.621–627 distinguish reflection from that composition. F l.1191–1195
uses planar composition, and l.1272–1283 distinguishes the target from
the reflected source. The error is treating the current same-direction
reflected pairing as an associative stacking operation without first
implementing this relative boundary convention. It is a formal model
issue, not a new paper gap. PI-013 is updated with this evidence; no new
paper-issue row is added.

No new `sorry`, axiom, `native_decide`, standard-topology admission,
structure field or unused hypothesis is introduced. Main.lean and PLAN.md
are unchanged. Both new Lean files are below 100 lines.

Final validation: regenerated `ExoticS4/CILint.lean` immediately before
full local `nice -n 10 lake build` (35,123 jobs), which passed, and again
immediately before full local `nice -n 10 lake lint`, which passed. The
generated imports contain both new modules. Kernel audits of both
obstructions, the empty marked selections, their compatibility and the
empty-selection obstruction report only `propext`, `Classical.choice` and
`Quot.sound`. `git diff --check` passed; active paper-issue IDs have no
duplicates. Only prepared packages and cached artifacts were used, with
one lake process at a time and the required resource checks.
