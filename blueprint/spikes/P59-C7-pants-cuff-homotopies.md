# C7 boundary pants and oriented cuff homotopies

Worker: p59-c7-pants-cuff-homotopies. Base:
[#2098](https://github.com/kim-em/exotic-s4/pull/2098), commit
`2e6d3e33c127aacbf83cc29b747d9e623cfa039b`.
This continuation stays draft, stacked on #2098, with auto-merge disabled.

Continuation: [#2101](https://github.com/kim-em/exotic-s4/pull/2101).
This is partial progress on task (1). The full marked boundary pants are not
constructed. Tasks (2) and (3), the actual oriented cuff homotopies and both
framed surgery ribbons, remain open. No model annulus is substituted for an
edge cuff or for an actual surgery ribbon.

## What is proved

[PlanarHandlebodyBoundaryConnected](../../ExoticS4/Paper/Manifold/PlanarHandlebodyBoundaryConnected.lean)
proves path connectedness of the actual solid and its planar region, then of
the whole intrinsic smooth boundary. In the sharp product boundary, paths
on the two planar faces and full vertical walls join every point to the
bottom of a specified outer wall. The original boundary homeomorphism
transfers this result to the intrinsic boundary; no manifold classification
is used.

[PlanarHandlebodyEuler](../../ExoticS4/Paper/Manifold/PlanarHandlebodyEuler.lean)
uses the actual central region and open handles from the closed-handle
decomposition. The central region has Euler characteristic one, the `g`
disjoint handle interiors contribute `g`, and their `2g` disjoint overlaps
contribute `2g`. The singular open-cover formula therefore gives `1-g` for
the chosen solid. Its existing product homeomorphism, followed by the
contraction of the interval factor, gives the same singular Euler
characteristic for the planar region.

[PlanarHandlebodyBoundaryCover](../../ExoticS4/Paper/Manifold/PlanarHandlebodyBoundaryCover.lean)
constructs two actual open regions in the sharp product boundary. They are
defined by normalized interval coordinates `s > 1/3` and `s < 2/3`.
The upper region deforms to the upper planar face by
`s ↦ 1-(1-t)(1-s)`. This stays on the boundary: a point outside a planar
endpoint face is over a planar boundary circle. Reflection gives the lower
homotopy equivalence. Both planar coordinates are retained throughout.

[PlanarHandlebodyBoundaryEuler](../../ExoticS4/Paper/Manifold/PlanarHandlebodyBoundaryEuler.lean)
identifies their intersection with the actual smooth boundary at ambient
heights `-1/3 < h < 1/3`. The original circular wall coordinates identify
each component with `Circle × (-1/3,1/3)`. These components are open and
pairwise disjoint, exhaust the intersection, and have Euler characteristic
zero. The open-cover formula gives `2-2g` for the whole intrinsic boundary.
This is a singular Euler characteristic computation, not a genus assigned
to a finite list of cells.

[KnotBarModelBoundaryTopology](../../ExoticS4/Paper/Manifold/KnotBarModelBoundaryTopology.lean)
specializes this to every `g = 27+n`. `euler_modelBoundary` has exactly the
same Euler characteristic as #2072's `euler_modelSurface`. The actual
boundary is compact and path connected, and has the previously constructed
outward-normal-first smooth orientation. The glued pants surface is already
compact, path connected and smoothly oriented by #2072. None of these
statements asserts a diffeomorphism or identifies a cuff in the solid.

## The first missing standard theorem on the classification route

The route checked here would now use the following standard theorem:

> If two compact connected orientable smooth two-manifolds without boundary
> have equal Euler characteristic, there exists a smooth diffeomorphism
> between them.

The source is M. W. Hirsch, *Differential Topology*, Chapter 9, §3,
Theorem 3.5, together with the uniqueness of the genus explained in §1:
[scan, PDF page 109](https://people.dm.unipi.it/benedett/HIRSCH.pdf#page=109).
The numbered statement and proof were checked in the scan. This is a smooth
classification theorem, not just a classification of topological surfaces.

For the already constructed surfaces, the narrow conclusion needed is

```text
∀ n : ℕ, Nonempty
  (ModelSurface n ≃ₘ⟮𝓘(ℝ, ℂ), 𝓡 2⟯ ModelBoundary n).
```

No theorem providing this conclusion was found in the pinned Mathlib,
Tau Ceti or project sources. In particular, Tau Ceti's `SurfaceModel` and
polygonal pants results concern combinatorial incidence, and do not provide
a smooth diffeomorphism of these surfaces. Following the task's stop rule,
the standard theorem is recorded precisely here and is neither admitted
nor added as a hypothesis. No new external theorem or admission entry is
introduced. This is the stopping point of this classification route; a
direct construction could avoid classification.

Even this unmarked diffeomorphism would only permit transport of the full
smooth pants coordinates. It would not establish compatibility of their
inclusions with `modelCutFreeBasis`, or identify their cuffs with the sphere
edge meridians. Those assertions require the geometric construction below.

## Exact remaining knot-bar input to Detection, apart from decision 11

1. Construct the full smooth boundary pants matching `ModelSurface n`,
   preserving all annular coordinates, complementary pants and leg
   parameters. For the subsequent word calculation choose the placement
   compatibly with the original labelled graph and cutting-disk basis.
   Euler characteristic, connectedness and an unmarked surface
   diffeomorphism do not supply this compatibility. #2098's abstract
   `sphereSolidGroupEquiv` and `sphereSolidPathEquiv` are not induced by a
   constructed ambient comparison map. The full compact smooth graph
   exterior identification remains an alternative geometric route. No
   independent ball-complement identification is required by this work
   (decision 06).
2. For every actually placed oriented edge cuff, construct the ambient
   homotopy, with basing paths, to the ordered two-path loop through its
   endpoint faces. Its image must be `modelCutFreeBasis n (cuffWord e)`.
   Preserve the corrected angular convention of
   `KnotBarModelCuffOrientation`: positive planar legs can invert a cuff,
   so neither an unordered edge nor the pants relation fixes its sign.
   Conjugacy of the actual oriented cuffs is enough afterward, because
   `KnotBarPantsRealization.ofConjugateCuffs` constructs exact basing paths.
   The new boundary computations do not prove any such homotopy.
3. For the paper's framed surgery construction at X 976–978 and 1445–1455,
   construct the two actual braid-axis and small-meridian ribbons on a
   common initial knot-bar splitting. Prove equality of the ambient
   parametrized maps on every `u ∈ Circle` and every transverse
   `t ∈ [-1,1]`, with the original framing parameter. The existing standard
   relative stabilization only preserves already supplied ribbons. Its
   empty-ribbon specialization constructs no initial surgery placement.
4. On both placed knot bars, combine these constructions, the already proved
   positive disk-dual basis and based stabilized generator allocation, and
   the unchanged decision-11 interface. The word assignment must be exactly
   `Characters.independentKnotPantsWords` for the resulting `n` on each bar.
   `ReducedDetectionPin.ofKnotPantsRealizations` then constructs C7; no new
   generation, narrowness, eigenvalue-ratio independence or specialization
   input is needed.

Decision 11 remains exactly #2072's smooth handlebody identification `F`
and basepoint path `η` satisfying `Cη ∘ F_* ∘ β_V = β_T ∘ A`, where
`Cη(γ) = η · γ · η⁻¹`. It is neither proved nor admitted. The model boundary
and cuff construction is separate from that interface.

In the current Lean dependency graph, `ReducedDetectionPin.knotMarking`
requests only the zoned triangulation, splitting, embedded pants and exact
based cuff equations of `PlacedKnotBarGeometricMarking`. It has no framed
ribbon field. Item 3 is needed for the requested paper construction; it is
not a hidden additional hypothesis of that Detection structure. No such
field is added. `Detection.lean`'s joint existence admission is unchanged.

## Paper check and validation

No false assertion of X was found. PI-040 remains IMPLICIT at X 976–978,
1445–1455, 1489–1496 and 1512–1522 for the missing marked model geometry,
actual oriented cuff homotopies and initial framed ribbon placement. This
PR adds the boundary connectedness and Euler characteristic computation
to its evidence. The unavailable smooth classification theorem is a
formalization prerequisite, not a new flaw in the paper. PI-042 is unchanged.

No new sorry, axiom, native_decide, external admission, structure field or
unused hypothesis is introduced. The inherited
`External.DiffTop.exists_barHeegaardSplitting` and
`External.DiffTop.exists_barRelativeStabilization` admissions and the joint
construction admission in `Detection.lean` remain. Main.lean, PLAN.md,
Detection, decision-11 and realization interfaces and dependency files are
unchanged. No GitHub comments were posted.

Full local `nice -n 10 lake build` passed (35,323 jobs), without new
warnings. Full local `nice -n 10 lake lint` passed. `ExoticS4/CILint.lean`
was regenerated immediately before each final command and includes all
five new modules. All 21 kernel audits of the public named declarations
report only `propext`, `Classical.choice` and `Quot.sound`; no new theorem
inherits an admission. The five Lean files have 84, 92, 125, 112 and 33
lines. `git diff --check` passed and active paper-issue IDs have no
duplicates. Shared prepared packages only, one lake process at a time,
with the prescribed disk, available-memory and load checks. Worktree build
output is removed after pushing.
