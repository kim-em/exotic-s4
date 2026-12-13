# C7 smooth model pants surface and remaining three-dimensional construction

Worker: p30-c7-model-pants-ribbons. Branch from draft
[#2069](https://github.com/kim-em/exotic-s4/pull/2069), with main merged first.
This work remains draft, stacked on #2069, with auto-merge disabled.
It adds no admission. The requested planar-graph exterior and actual surgery
ribbon placement are **not complete**.

## Constructed in Lean

`ModelPantsEnds.lean` constructs either oriented attachment of a full cuff
cylinder to any of the three planar pants ends, smooth in both directions.
`ModelPantsSurface.lean` glues finitely many such pants and cylinders using a
bijection of pants legs with cuff sides. The surface is compact and Hausdorff.
The cylinders have disjoint images; the complementary pants are exactly the
complement of their zero-height circles. The attaching graph is closed, proved
by equality of the planar end coordinates and the extended disk coordinates.
No quotient separation or compactness assertion is assumed.

`ModelPantsOrientation.lean` proves orientation preservation of the attaching
maps for either choice of side. `ModelPantsSmooth.lean` constructs the smooth
atlas and its orientation, disjoint smooth annuli, smooth planar pants charts,
and every leg parametrization. `ModelPantsEuler.lean` computes the rational
singular Euler characteristic from the open cover: each pants contributes
minus one and all annuli and overlaps contribute zero. These are generalized
versions of the established genus-two constructions, with the same planar
pants and the same positive leg loops.

`KnotBarModelPants.lean` proves injectivity of each triangle's three cuff labels
and constructs `cuffSideEquiv` from the two explicit incident faces. Its first
coordinate is the existing pants incidence. `ModelSurface n` has all these
smooth coordinates and Euler characteristic `2 - 2 * (27+n)`. The two side
labels occur exactly once per cuff. `ModelPantsConnected.lean` constructs paths
through the cylinders, and `KnotBarModelPantsConnected.lean` proves connectedness
for every `n`. An explicit spanning tree of the original dual graph avoids
the subdivided face, except when starting there. Each new face is connected
through the sequence of stellar subdivisions to an original face. Thus this
is an actual connected compact oriented smooth surface in every genus at least
27, rather than just cell counts (X 1489–1504).

`KnotBarModelPantsTransport.lean` constructs

```lean
Pants.transportedDecomposition
  (S : BarHeegaardSurface H (Pants.genus n))
  (f : Pants.ModelSurface n ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S.carrier) :
  BarPantsDecomposition S (Pants.indexedPants n)
```

It transports the actual cuff maps, both directions of each smooth chart,
disjointness, the complementary sets, the side labels and every leg equation.
Ambient basing paths are chosen afterward; they prescribe no word. The input
`f` is consumed in every transferred coordinate. No existence of `f`,
three-dimensional identification or new Detection hypothesis is asserted.

## Remaining model geometry and decision 11 interface

The following are still unproved parts of the requested task, separate from
Kim's decision 11:

1. Construct a smooth regular neighborhood of the specified planar dual graph
   in the three-sphere, its exterior `V`, and a smooth identification of
   `ModelSurface n` with `∂V` carrying these very annular and pants coordinates.
2. Construct the free basis of the exterior using the face-0 reference crossing
   (X 1491–1495). For each oriented model cuff prove that its free homotopy class
   is the image of `Pants.cuffWord q` under this basis, with the specified endpoint
   order. The current surface construction does not establish this orientation
   comparison, or even a map to the exterior. The existence of two local annular
   sides alone cannot establish the difference-word equation.
3. Construct both actual framed surgery ribbons and an initial splitting
   containing them with their prescribed surface framings (see below).

Once (1) and (2) are proved, the exact input expected from the realization
step is as follows. For the stabilized actual positive handlebody `V_T`, its
chosen basis `β_T`, the model basis `β_V`, and the automorphism `A` chosen by
`exists_stabilizedKnotPants_cuff_images`, supply a smooth handlebody
identification `F : V → V_T` whose boundary restriction gives the surface
diffeomorphism `f` above, and a basepoint path `η` for which

```text
Cη ∘ F_* ∘ β_V = β_T ∘ A.
```

Here `Cη` transports a loop by `η · γ · η⁻¹`; its endpoints must match the
chosen model and actual positive basepoints. One may obtain `F` by composing
a fixed model identification with decision 11's self-diffeomorphism realizing
`A`. Only the resulting cuff conjugacy equations are needed by
`KnotBarPantsRealization.ofConjugateCuffs`; it already chooses tails giving the
exact ambient group equalities. In particular the consumed conclusion, for
`D := Pants.transportedDecomposition S.surface f`, is

```lean
∀ r, IsConj (bar.groupEquiv (D.cuffClass r))
  (bar.groupEquiv
    (T.knotPantsInclusion hgen hseven δ
      (A (Pants.cuffWord ((Pants.edgeEquiv n).symm r)))))
```

The surface-coordinate transfer is now proved. The missing model exterior and
its cuff-word computation prevent deriving that conclusion from the
handlebody realization statement alone. No realization theorem is proved or
admitted in this PR.

## Actual surgery ribbons

X 976–978 chooses a braid-axis core and a small meridian core with prescribed
parallels. X 1445–1455 starts from a splitting carrying their annular ribbons
and then keeps them fixed. The present `BarHeegaardSplitting` existence input
has no conclusion identifying specified annuli with either surgery ribbon.
The preservation theorem for `BarRelativeStabilization` therefore cannot
supply their initial placement. Neither an arbitrary pair of model annuli
nor matching two elements of the fundamental group would prove that placement.

The required equality is parametrized, not just equality of image sets:
construct the two actual smooth annular maps `ρ_a`, then a splitting `S₀` and
`R : BarSurfaceRibbons S₀.surface 2` such that

```text
S₀.surface.incl (R.annulus a (u,t)) = ρ_a (u,t)
  for every a, u and -1 ≤ t ≤ 1.
```

The transverse parameter must be the prescribed framing parameter. The
existing `ribbons_preserved` equation then retains this equality after
stabilization. Constructing `ρ_a`, this splitting and the equality remains
open. No new ribbon assumption is added to Detection, and no two arbitrary
cuff ribbons are presented as the actual surgery ribbons.

## Paper check and validation

PI-040 records partial progress on X 1489–1496 and the unchanged remaining
geometry at X 976–978, 1445–1455 and 1512–1522. No contradiction to X is found.
The missing three-dimensional constructions are Lean proof gaps in the
paper's implicit geometric steps. PI-042's eigenvalue-ratio independence
remains discharged, with no new independence or specialization assumption.
The existing external admissions in the prerequisite stack and the joint
construction admission in Detection remain unchanged.

Full local `lake build` passed (35,099 jobs), with `ExoticS4/CILint.lean`
regenerated immediately beforehand and confirmed to import all nine new modules.
Full local `lake lint` also passed after regenerating that file immediately
beforehand. Kernel audits of the cuff-side bijection, Euler characteristic,
orientation, path-connectedness and both transport constructions report only
`propext`, `Classical.choice` and `Quot.sound`. There is no new `sorry`, `axiom`,
`native_decide` or external admission. All new Lean files have fewer than 1,000
lines. `Main.lean`, `PLAN.md`, `Detection.lean` and
`External/DiffTopKnotBar.lean` are unchanged relative to #2069. No GitHub comments
were posted.
