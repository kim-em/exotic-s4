# MM7: the missing recutting interface

Current update: [PR #339 phase obstruction](MM7-phase.md) supersedes the remaining-algebraic-assembly paragraphs below. e1/e2 chain cylinders and the full raw composite are now proved; the complete two-entry test gives **−Id**, ruling out the old positive target for this candidate. Actual oriented normalization and framed paths remain open. The original free-syntax obstruction remains valid.

VERDICT: BLOCKED — the current `Movie ReidemeisterEvent` syntax cannot express the R1/R1/R2 circular clip as a loop. A geometrically justified change of diagram presentation is required before MM7 can be certified. MM7 is not DONE.

This spike follows the explicit stop condition for mmB. It adds a proved obstruction, rather than another test of the supplied R1/R2 maps. MM9 is deferred at this stop; MM6/MM8/MM10 were not started.

## Checked obstruction

[`Movie/RecutObstruction.lean`](../../ExoticS4/Lib/Gl2/Tangle/Movie/RecutObstruction.lean) defines `reglues D`, the number of `Diagram.reglue` constructors in an expression, and `weight m`, the number of R2 insertions minus R2 removals. It proves, for **every** movie and arbitrary nested contexts,

```text
movie_reglues : reglues Y = reglues X + weight m
loop_weight_zero : m : Movie ReidemeisterEvent X X → weight m = 0
no_unrecut_mm7 : m : Movie ReidemeisterEvent X X → weight m ≠ -1
```

Each R1 event has weight zero; each R2 removal has weight minus one. The left-to-right MM7 word in Bar-Natan Figure 12 is two R1 insertions followed by one R2 removal, hence has weight minus one. It cannot be a loop of this syntax. This remains true if the initial strand is represented by arbitrarily many flat pieces, tensors, closures, and permutations. Thus adding a spectator flat leaf does not solve the circular endpoint problem. These counts are **syntactic**, not invariants of geometric tangles. No mathematical impossibility of MM7 follows.

The underlying issue is visible in [`Basic.lean`](../../ExoticS4/Lib/Gl2/Tangle/Movie/Basic.lean): the movie constructors are identity, Morse, primitive event, composition, and context insertion. They contain no cylinder for changing a cut presentation. [`Placement.mapBetween`](../../ExoticS4/Lib/Gl2/Tangle/Movie/Placement.lean) transports evaluated maps along caller-supplied chain isomorphisms, but neither constructs the missing isomorphisms nor turns them into geometric movie steps. Equalities of expressions cannot bypass `no_unrecut_mm7`.

## Exact missing input

The needed statement is a **finite, explicit MM7 recutting theorem**, not a general assumption that isomorphic complexes represent the same tangle:

> For the four successive scenes of Bar-Natan Figure 12, MM7, give cut diagrams for the bent initial strand, the first curl, the two nested opposite curls, and the final strand. Give the two R1 insertion placements and the R2 removal placement, their local signs and common quantum offsets, and explicit presentation cylinders between consecutive placed endpoints. Prove that these cylinders are the identity isotopies of those scenes relative to the two external ends and the framing. In particular, identify the returning arc on which the second curl is inserted and identify the resulting two-crossing scene with the appropriate retained-cut R2 bigon. Prove that their termwise web cylinders commute with the actual signed cube differentials and specify the final cylinder back to the initial strand.

More concretely, write `S+`, `C+`, `S-`, `C-` for the standard signed R1 strand/curl endpoints, `B` for the appropriate signed R2 bigon, and `S2` for its matching. For specified contexts `H1`, `H2`, `H3`, total quantum shifts `n1`, `n2`, `n3`, and initial complex `K`, the missing cylinders have types

```text
e0 : K ≅ shift(n1, (H1.plug S+).complex)
e1 : shift(n1, (H1.plug C+).complex)
       ≅ shift(n2, (H2.plug S-).complex)
e2 : shift(n2, (H2.plug C-).complex)
       ≅ shift(n3, (H3.plug B).complex)
e3 : shift(n3, (H3.plug S2).complex) ≅ K
```

The sign/order shown is a candidate convention to be checked against the shaded realization; it is not asserted as a completed diagram dictionary. The actual cut permutations, embeddings, arc labels, and offsets must be delivered with the cylinders. Existing `FoamCat.shiftCx` supplies the displayed shift functor. A movie presentation-change constructor or a finite recut-event extension must evaluate these cylinders and allow the displayed word to be a formal movie. Its geometric meaning must be justified; allowing arbitrary chain isomorphisms as isotopies would hide the problem.

Only after this input is built should one compose the **actual** two R1 inclusions and R2 projection, with `e0`–`e3`, and compute its two reduced constant-pigment entries. PRs [256](https://github.com/kim-em/exotic-s4/pull/256) and [269](https://github.com/kim-em/exotic-s4/pull/269) already supply the retained-cut bigon contractions and a complete two-entry homotopy test. These give a way to avoid waiting for the integral Hom theorem. They do not supply `e1` or `e2`. The empty-web Hom equivalence is over the full matrix ring and likewise does not construct a recutting cylinder. The integral spanning work remains open in [234](https://github.com/kim-em/exotic-s4/pull/234); this blocker does not depend on it.

## MM9 and crossing bending

MM9's R2 insertion/removal word has weight zero, so the obstruction above does **not** prove MM9 impossible. Its two overlapping placements still require an explicit common three-crossing presentation and geometric endpoint cylinders. They have not been built in this spike. No MM9 comparison, crossing-bending faithfulness, or certificate is claimed. In particular, `Bent.toCommonStrand` is a homotopy equivalence of specified bent bigon complexes, not a homotopy-reflecting crossing-adjoining operation on arbitrary tangles.

For crossing peeling the exact further target is to specify the adjacent boundary crossing context `A` and its inverse-crossing context, construct their R2 cancellation relative to the retained exterior, and prove

```text
Cx.Homotopic (A.map f) (A.map g) → Cx.Homotopic f g
```

for the needed endpoints. `DiagramContext.map_homotopic` proves the forward implication only. This is the interface used by Bar-Natan Lemmas 8.8–8.9, text lines 1381–1411. MM7 can instead be based at its initial crossingless interval once its recuts exist; no crossing-peeling theorem is required for that choice of base scene.

## Paper audit and proof boundary

No false statement in the paper was found. Bar-Natan's text lines 1279–1290 requires writing the actual clip maps, Figure 12 is at lines 1298–1319, and lines 1418–1427 deduce the circular-clip result up to sign using Kh-simplicity. The missing input above is in this formalization's presentation layer. F lines 1272–1283 invokes the signed mirrored movie functor and fixes framing shifts; F lines 1295–1302 invokes its snake identities and bending compatibility. None of those geometric identifications is supplied by the existing free syntax or assumed here.

The added Lean declarations have no admissions, `axiom`, or `native_decide`. The positive MM7 movie, its coefficient-one calculation, geometric recuts, and any needed orientation/mirror dictionary remain unproved. The result of this spike is the checked syntax obstruction and this exact delivery target, not a new assumed movie theorem.

Validation: the module passed `lake env lean`; full `nice -n 10 lake build` completed successfully (23959 jobs), and `nice -n 10 lake lint` passed. `#print axioms no_unrecut_mm7` reports only `propext`, `Classical.choice`, and `Quot.sound`, with no `sorryAx`.

## Follow-up #312: finite candidate cut data, not a completed clip

`Movie/MM7Recut.lean` now gives a concrete finite candidate for the earlier missing
data. Take `K = positiveStrand.complex`, `H1 = hole`, `n1 = 0`,
`H2 = MM7Recut.secondExterior`, `n2 = 1`, `H3 = Bent.exterior false`, `n3 = 1`.
The candidate e0 is the identity. The final equality and constructed e3 are proved
in `final_complex` / `e3`.

`secondPerm` is the three-cycle on the positive crossing's two cuts and the
retained cut of the negative R1 strand. `secondEnd` retains the positive
crossing's true arc. `returningRecut i n` subdivides the first curl's true arc
twice and applies `returningArcLabels`. `first_vertex`, `second_vertex` and
`returning_web` identify **actual** first/second-source resolution objects,
including their common +1 offset. `nested_eq_bent` / `e2_vertex` identify all
second-target vertices with the retained-left-cut antiparallel bigon. No
arbitrary chain isomorphism is used for any of these finite identifications.

The remaining algebraic assembly is now concrete: use the first/second vertex
equalities around `returningRecut` to define e1's blocks, and `e2_vertex` for
e2's blocks; prove their `CubeRecut.edge` squares against the actual signed
differentials. `RecutSaddle.lean` / `RecutCrossing.lean` prove the general
subdivision-tail and actual crossing squares that this assembly can reuse.
Neither e1/e2 chain isomorphism nor the R1/R1/R2 composite's two reduced entries
is asserted here. The #269 comparison test is therefore still unapplied.

This candidate is also not a geometric orientation/framing dictionary. The
actual planar embedding, chosen path, protected ends and full framing must
still be constructed and retained under `PlanarRecut`'s independent GM witness.
#312 implements that adapter, not an instance of geometric `LocalTemplates`.
The MM1–MM15 presentation audit is in `Tangle/STATUS.md`. MM9's common
three-crossing overlap remains unconstructed. MM7 and MM9 are not DONE.
