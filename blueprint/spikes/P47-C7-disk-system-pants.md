# C7 cutting-disk neighborhoods and the dual free basis

Worker: p47-c7-disk-system-pants. Base: [#2086](https://github.com/kim-em/exotic-s4/pull/2086), commit `9ab41918e`.
Continuation: [#2089](https://github.com/kim-em/exotic-s4/pull/2089).
This PR remains draft, stacked on #2086, with auto-merge disabled. Knot bars only.

## Actual closed neighborhoods

[PlanarHandlebodyHandles.lean](../../ExoticS4/Paper/Manifold/PlanarHandlebodyHandles.lean)
constructs closed product neighborhoods of the existing topological disks in the actual
chosen smooth solid, for every genus `g`. Put `cᵢ=3i+3` and `R=3g+3`. The planar strip
has coordinates

```text
xᵢ(r) = cᵢ + 2r - 1,
a(r) = sqrt(1-(2r-1)²),
bᵢ(r) = sqrt(R²-xᵢ(r)²),
zᵢ(s,r) = xᵢ(r) + (a(r)+(bᵢ(r)-a(r))s) I.
```

All parameters range over `[0,1]`. The strip is embedded and its image is exactly
`{z ∈ Region g : |Re z-cᵢ| ≤ 1 and 0 ≤ Im z}`. The vertical fiber parameter `t`
and the actual `productHomeomorph` give

```text
Hᵢ((s,t),r) = productHomeomorph (zᵢ(s,r),t).
```

Each entire `Hᵢ` is a closed embedding, different handles are disjoint, and
`Hᵢ((s,t),1/2)=cutDisk i (s,t)` with the original disk parameters. The relative
interior `0<r<1` is open in the actual solid and contains the entire middle disk.
These are topological product neighborhoods; no smoothness at their corners is asserted.

The planar core is the closed set

```text
K_g = {z ∈ Region g : for every i, 1 ≤ |Re z-cᵢ| or Im z ≤ 0}.
```

The solid core is `productHomeomorph (K_g × [0,1])`. It is compact; together with
these actual handles it covers the solid; and its intersection with each handle
is exactly `r=0` or `r=1`. Thus `cutClosedHandles g` constructs every field of
#2064's general `ClosedHandles` decomposition directly, without any added hypothesis.

## Explicit contraction and free basis

[PlanarHandlebodyCore.lean](../../ExoticS4/Paper/Manifold/PlanarHandlebodyCore.lean)
constructs the vertical homotopy

```text
z ↦ (1-u)z + u(Re z - sqrt(R²-(Re z)²) I).
```

Every point remains in `K_g`: the outer disk is convex, the height only decreases,
and whenever a vertical line passes through a hole the core lies at nonpositive
height, so the distance from that hole's center does not decrease. The endpoint
is on the lower outer semicircle. Horizontal projection and this semicircle section
give an actual homotopy equivalence with `[-R,R]`. This proves contractibility of
both the planar core and its actual solid product.

[PlanarHandlebodyFreeGroup.lean](../../ExoticS4/Paper/Manifold/PlanarHandlebodyFreeGroup.lean)
then applies #2064's proved van Kampen theorem, with transverse square `[0,1]²`.
The resulting theorem is

```lean
exists_cutFreeBasis_dual (g : ℕ) :
  ∃ e : FreeGroup (Fin g) ≃* Loops (Solid g) (cutBasepoint g),
    ∀ i, e (FreeGroup.of i) = cutDualLoop i
```

`Loops` uses the same traversal-order convention as `PathGroup`. The basepoint is
the bottom point of the outer circle at vertical height zero. Each based generator
has two central tails and one straight arc across its actual handle. The tails avoid
every original cutting disk. The crossing meets disk `j` exactly when `j=i`, at
the chosen middle-square point and the unique path parameter `1/2`. The corresponding
criterion is also proved for #2086's unit-disk parametrizations. This is an actual
dual free basis, not an inference from circle intersection counts.

[KnotBarModelFreeGroup.lean](../../ExoticS4/Paper/Manifold/KnotBarModelFreeGroup.lean)
specializes this to the chosen C7 model in every genus `27+n`, using #2086's
`basisHoleEquiv`. It constructs

```lean
modelCutFreeBasis (n : ℕ) : FreeGroup (BasisLabel n) ≃*
  PathGroup (ModelHandlebody n) (modelCutBasepoint n)
```

with the proved generator equations, central-tail avoidance and original-disk crossing
criterion. This supplies the actual model free basis removed with the unused quotient
in #2083. No equation for the smooth circular representatives is claimed.

## Exact stopping point

Task (1) is partially proved: the topological product neighborhoods, compact core,
explicit core contraction and actual disk-dual free basis are complete. The compact
core is not yet identified with a closed three-ball. The precise remaining target is

```lean
Nonempty (SolidCore g ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)
```

Contractibility alone is not substituted for that homeomorphism. A concrete route is
to prove that the planar core is the closure of a Jordan domain, apply the existing
proved theorem `TauCeti.exists_homeomorph_closedBall_closure_of_isJordanCurve_frontier`
(in `TauCeti/Analysis/Complex/Conformal/Jordan/Approach.lean`), and then take its interval
product. The missing step is the actual Jordan-boundary and enclosed-region construction
for `K_g`, not an unavailable or admitted general Schoenflies theorem. No additional
standard fact has been established unavoidable. Smooth disk neighborhoods and a smooth
complete compression also remain unproved.

Because task (1) is incomplete, tasks (2)–(5) have not been replaced by abstract
consequences of the free-group isomorphism. There is still no realized triangulated
sphere and dual graph in the chosen model with its actual face-zero crossing and based
tails (X 1493–1495). The full boundary diffeomorphism from `Pants.ModelSurface n`, carrying
all annular coordinates, complementary pants and leg parametrizations, remains
unconstructed. The actual inclusion-induced oriented cuff difference words with the
ordered edge endpoints remain open. Both actual surgery ribbons and equality on their
entire transverse framing parameters remain open at X 976–978 and 1445–1455.

Decision 11 remains open with #2072's unchanged interface
`Cη ∘ F_* ∘ β_V = β_T ∘ A`. No handlebody automorphism realization is proved or admitted.
The new model free basis imposes no new condition on that interface. Main.lean, PLAN.md,
Detection and all realization interfaces are unchanged.

## Paper check and validation

No new false assertion of X was found. PI-040 records the actual model free basis and
its topological neighborhoods as partial progress, retaining the missing ball
identification, marked pants and based face-zero comparison at X 1489–1496 and
1512–1522 and both framed surgery ribbons at X 976–978 and 1445–1455. PI-042 is unchanged.
No new sorry, axiom, native_decide, admission, structure field or unused hypothesis is
added. The stack's inherited relative Heegaard existence, stabilization and Detection
admissions remain unchanged. No GitHub comments.

Full local `nice -n 10 lake build` passed (35,129 jobs), without new warnings.
Full local `nice -n 10 lake lint` passed. CILint was regenerated immediately before
each command and imports all four new modules. All 22 kernel audits report only
`propext`, `Classical.choice` and `Quot.sound`. `git diff --check` passed. The new Lean
files have 368, 180, 102 and 74 lines. Active paper-issue IDs have no duplicates.
The prescribed disk, memory and load checks and one-lake-process limit were observed.
The worktree’s build output is removed after pushing.
