# C7 positive handlebody fundamental group

Worker: p25-c7-handlebody-free-group. Draft [#2064](https://github.com/kim-em/exotic-s4/pull/2064)
is stacked on [#2062](https://github.com/kim-em/exotic-s4/pull/2062), after merging main.
It adds no admission and keeps the two authorized external Heegaard admissions unchanged.

[`ClosedHandles.lean`](../../ExoticS4/Lib/HomotopySphere/VanKampen/ClosedHandles.lean)
proves a general topological statement: a compact contractible core with finitely many
pairwise disjoint embedded products `D × [0,1]`, with contractible compact `D`, meeting
the core precisely in their end disks, has free fundamental group on the handle labels.
The compact quotient presentation proves openness of the handle interiors. A continuous
interval deformation collapses the outer thirds onto their attaching disks while fixing
the core. The central open region is therefore homotopy equivalent to the core. Each
handle meets it in two disjoint contractible regions. The existing star-cover van Kampen
universal property gives the free basis, retaining its exact stable letters.

[`BarHeegaardFreeGroup.lean`](../../ExoticS4/Paper/Manifold/BarHeegaardFreeGroup.lean)
constructs that decomposition directly from `positiveDisks` and `positiveComplete`.
The interval normalization is `t ↦ 2t−1`. Injectivity and disjointness come from the
actual disk charts. The cut-open side meets each handle exactly at its two end disks.
`BarHeegaardSplitting.exists_positiveFreeBasis_dual` proves

```lean
∃ e : FreeGroup (Fin g) ≃* PathGroup S.positive S.positivePoint,
  ∀ i, e (FreeGroup.of i) = S.positiveDualLoop i
```

and `exists_positiveFreeBasis` is the requested `Nonempty` statement. These implications
use neither external admission. `positiveDualLoop_eq_crossing` identifies each generator
with central based tails and a straight arc in its actual handle. By
`positive_center_avoids_disk`, both tails avoid every disk. By
`positiveCrossing_middle_iff`, the straight arc meets original disk `j` only when `j=i`,
at transverse coordinate zero and the unique time `1/2`. Thus the generators are dual to
the specified disks, rather than arbitrary free generators.

[`KnotBarStabilization.lean`](../../ExoticS4/Paper/Manifold/KnotBarStabilization.lean)
now supplies those bases to relative stabilization. The simultaneous theorem
`exists_initialKnotBarSplittings_with_free_stabilizations` chooses both actual initial
splittings, points and dual bases before quantifying over already placed ribbons.
`BarSurfaceRibbons.empty` and `exists_targetKnotBarSplitting` produce an actual splitting
of genus `Pants.genus n = max 27 (g+7)` without any initial basis or ribbon hypothesis.
The stabilization consumers inherit the authorized relative stabilization admission;
choosing the initial splittings also inherits the authorized Heegaard existence admission.
The original conditional API is retained.

The next missing construction is X 1489–1496 and 1512–1513: smooth meridian pants for
the planar trivalent graph and their identification with the actual stabilized positive
handlebody, with a based free basis giving the oriented difference words. X 1518–1522
then requires realizing the two already proved free-basis changes by smooth handle slides.
A sufficient precise next statement is: for `S : BarHeegaardSplitting H (Pants.genus n)`,
a based isomorphism `β : FreeGroup (Pants.BasisLabel n) ≃* PathGroup S.positive S.positivePoint`,
and a path `δ : Path H.basepoint S.positivePoint.val`, construct
`D : BarPantsDecomposition S.surface (Pants.indexedPants n)` with

```lean
∀ r, IsConj (D.cuffClass r)
  (PathGroup.conjPath δ
    (S.positiveInclusion S.positivePoint.property
      (β (Pants.cuffWord ((Pants.edgeEquiv n).symm r)))))
```

For the planar geometric basis this is the first identification; allowing arbitrary `β`
also includes the handle-slide realization. This is a missing theorem, not a new Lean
hypothesis or admission. Its existing consumer is
`KnotBarPantsRealization.nonempty_of_basisRealizations`. Transporting the stabilized
basis and ambient basepoint and allocating seven reserved stabilization positions must
also be carried through that consumer. An isomorphism of fundamental groups alone does
not construct smooth pants. The actual surgery ribbons and their framings at X 976–978
and 1445–1455 remain to be placed. `ReducedDetectionPin.knotMarking` remains unchanged;
eigenvalue-ratio independence remains discharged. No contradiction to X is established.

Validation: regenerated `ExoticS4/CILint.lean` immediately before the final full
local `lake build` (35,055 jobs), which passed, and again immediately before
full local `lake lint`, which passed. Kernel axiom audits of the general
free-group theorem, its straight-arc representative, the actual positive
free-basis theorem and its original-disk crossing criterion report only
`propext`, `Classical.choice` and `Quot.sound`. The stabilization consumers
additionally inherit `sorryAx` from the two authorized external admissions.
There is no new source admission. `Main.lean`, `PLAN.md`, `Detection.lean`
and `External/DiffTopKnotBar.lean` are unchanged relative to #2062. The new
general and paper modules have 491 and 240 lines respectively. No GitHub
comments were posted; the PR remains draft with auto-merge disabled.
