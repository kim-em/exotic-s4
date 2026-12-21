# C7 stabilized based generators, meridian pants and framed ribbons

Worker: p29-c7-meridian-pants-ribbons. Draft
[#2069](https://github.com/kim-em/exotic-s4/pull/2069) is stacked on
[#2064](https://github.com/kim-em/exotic-s4/pull/2064), after merging main.
It has no auto-merge and adds no admission.

[`KnotBarStabilizedBasis.lean`](../../ExoticS4/Paper/Manifold/KnotBarStabilizedBasis.lean)
constructs `Pants.stabilizedBasisEquiv` for every `g + k = Pants.genus n`
with `7 ≤ k`. The unreserved positions are identified with all `g` initial
positions and `k - 7` new positions. The seven reserved constituent positions
are identified with the remaining new positions. Thus no bound on the initial
genus is needed, and every target genus at least `max 27 (g + 7)` works.

`BarRelativeStabilization.knotPantsBasis` relabels the actual final positive
free basis. `knotPantsInclusion` composes it with the actual positive inclusion
and path conjugation to the marked ambient basepoint. Its surjectivity and
triviality on the seven reserved positions are proved. An elementary free-group
factorization shows that a surjection trivial on the reserved generators is
already surjective on the unreserved generators. This supplies precisely the
previously conditional hypotheses of #2041's two free-basis changes.

`exists_stabilizedKnotPants_cuff_images` chooses the ambient basing path and
applies both changes simultaneously, for either actual marked knot bar and
any `KnotPantsWords n i`. If `T` is the supplied relative stabilization, it
constructs a path `δ` and a free-group automorphism `A` such that

```lean
∀ q, bar.groupEquiv (T.knotPantsInclusion hgen hseven δ (A (Pants.cuffWord q))) =
  e.knotPantsWord w (Pants.edge q).1 * (e.knotPantsWord w (Pants.edge q).2)⁻¹
```

This is an equation in the actual based ambient group. It is not an embedded
cuff or a smooth identification of handlebodies. The theorem introduces no
new geometric hypothesis. The preceding stack constructs its relative
stabilization using the two authorized external admissions; the new theorem,
quantified over that stabilization, does not invoke either admission.

The first remaining construction is still the planar-graph meridian pants
on the actual stabilized surface (X 1489–1496, 1512–1513). The finite
triangulation and the free-group isomorphism do not supply smooth circle
embeddings, disjoint annular coordinates, the complementary open pants or
their six leg parametrizations. `positiveComplete` is a homeomorphism after
cutting, not a smooth identification with a specified graph exterior.

An additional standard fact needed by the proposed handlebody-identification
argument is the following smooth realization statement. Let `V` be a compact
oriented smooth handlebody of genus `G ≥ 27`, let `v ∈ V`, and fix
`β : FreeGroup (Fin G) ≃ π₁(V,v)`. For each automorphism `A` of the free
group there are an orientation-preserving diffeomorphism `F : V → V` and a
path `η : v → F(v)` such that `Cη ∘ F_* ∘ β = β ∘ A`, where `Cη` sends a
loop `γ` to `η · γ · η⁻¹`. Only the corresponding outer action is needed
for cuff conjugacy classes. No ambient isotopy or extension over the negative
compression body is required.

A precise numbered reference for the outer action is S. Hensel,
[*A primer on handlebody groups*](https://www.math.lmu.de/~hensel/papers/hno4.pdf#page=21),
Theorem 6.3, p.21 (July 24, 2018): the orientation-preserving handlebody mapping
class group maps onto `Out(F_G)`. Its proof realizes elementary Nielsen
transformations. For the original explicit handle-slide construction see
S. Suzuki, [*On homeomorphisms of a 3-dimensional handlebody*](https://doi.org/10.4153/CJM-1977-011-1),
Canadian J. Math. 29 (1977), 111–124, §3.5, pp.115–117, and §3.8, p.118.
Both sources are stated with homeomorphisms (Suzuki explicitly uses PL maps).
The smooth statement above requires constructing smooth representatives of
these elementary maps, for example with smooth twists constant near the
ends of their collars, and checking their induced action. The exact based
equation then follows from the outer action by adjusting `η` by a loop.
These smooth and based refinements are explained here as the required
specialization, not attributed verbatim to the numbered theorem. Neither
external admission in the stack supplies this realization. No such theorem
is added as a hypothesis or admission. Work stops at this standard fact,
as required by the no-further-admission instruction.

Even that standard fact alone would not construct the paper's planar pants:
the model smooth graph exterior, its oriented difference-word meridians and
complementary pants would still have to be constructed and transported.
For a splitting `s : BarHeegaardSplitting H (Pants.genus n)`, an actual based
positive free basis `β`, and a path `δ` from the ambient basepoint, the missing
paper-specific conclusion is

```lean
∃ D : BarPantsDecomposition s.surface (Pants.indexedPants n),
  ∀ q, IsConj (D.cuffClass q)
    (PathGroup.conjPath δ
      (s.positiveInclusion _ (β (Pants.cuffWord ((Pants.edgeEquiv n).symm q)))))
```

For the basis after the proved automorphism `A`, this would feed directly
into `KnotBarPantsRealization.ofConjugateCuffs`. The existing exact basing
argument then supplies `cuffClass_eq`. This conclusion remains unproved;
it has not been moved into another detection input.

The two actual surgery ribbons and their prescribed surface framings also
remain unconstructed (X 976–978, 1445–1455). `BarSurfaceRibbons` describes
already placed annuli, and relative stabilization preserves such annuli.
Neither assertion identifies those annuli with the given surgery curves.
Moreover, `KnotBarPantsRealization` records pants but has no surgery-ribbon
field, so constructing that structure alone would not discharge the separate
ribbon-placement task.

`ReducedDetectionInputs.c7` and `ReducedDetectionPin.knotMarking` are retained.
`Detection.lean`, `Main.lean`, `PLAN.md` and `External/DiffTopKnotBar.lean`
are unchanged. PI-040 records the remaining implicit geometry; PI-042 stays
discharged for eigenvalue-ratio independence. There is no new error in X,
and no new independence assumption.

Validation: regenerated `ExoticS4/CILint.lean` immediately before the final
full local `lake build` (35,081 jobs), which passed, and again immediately
before full local `lake lint`, which passed. The generated import list
contains the new module. A kernel axiom audit of the reserved-position
statement, surjectivity, trivial reserved images and the principal cuff-word
theorem reports only `propext`, `Classical.choice` and `Quot.sound`.
There is no new `sorry`, `axiom` or `native_decide`. The two authorized
external admissions and the existing joint-construction admission in
Detection remain unchanged. The new Lean file has 123 lines. No GitHub
comments were posted. The PR remains draft with auto-merge disabled.
