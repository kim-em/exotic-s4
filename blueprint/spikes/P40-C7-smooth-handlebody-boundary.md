# C7 smooth planar thickening and the remaining marked comparison

Current continuation: [P42](P42-C7-thickening-pants.md) selects the smooth
thickening as the sole C7 model and removes the unused quotient construction
and its C7 basis wrapper. References below to that quotient describe the
historical branch, not a remaining comparison required by P42.

Worker: p40-c7-smooth-handlebody-boundary. Base: draft
[#2077](https://github.com/kim-em/exotic-s4/pull/2077), commit `ea98ffbf5`.
Continuation: [#2080](https://github.com/kim-em/exotic-s4/pull/2080).
This PR targets #2077 and remains draft, with auto-merge disabled. Knot bars only.

## Proved explicit smoothing

The precise outstanding construction in [P36](P36-C7-explicit-handlebody.md)
was the starting point. Rather than assume smooth partial-boundary gluing,
this PR constructs an explicit regular sublevel in `ℂ × ℝ` for every natural
number `g`, including all C7 values `g = 27+n`.

[PlanarHandlebodyFunction.lean](../../ExoticS4/Paper/Manifold/PlanarHandlebodyFunction.lean)
uses unit circles centred at `3,6,...,3g` inside the circle of radius
`R = 3g+3`. Their closed disks are pairwise disjoint and lie strictly inside
the outer disk. Put

```text
P_g(z) = (|z|²-R²) ∏_{i<g} (|z-(3i+3)|²-1).
```

`polynomial_nonpos` proves that `P_g ≤ 0` is exactly the closed outer disk
minus the open unit disks. `polynomial_regular` proves that zero is a regular
value, and `isCompact_region` proves compactness of this actual region.
A positive constant obtained from the supremum on this compact region scales
`-P_g` to a smooth function `p_g`, with `0 ≤ p_g < 1/2` there.
`planar_zero_iff` identifies its zero set with precisely the outer circle and
the `g` inner circles. There is no supplied regularity or compactness hypothesis.

[SmoothPlanarHandlebody.lean](../../ExoticS4/Paper/Manifold/SmoothPlanarHandlebody.lean)
defines

```text
F_g(z,t) = expNegInvGlue(t²-1) - p_g(z),
H_g = {F_g ≤ 0}.
```

`equation_regular` proves regularity at every zero. On `|t| ≤ 1` it follows
from regularity of the planar function; outside that interval the height
derivative is nonzero. Every point lies in `Region g × [-2,2]`. Thus `H_g`
is a compact smooth three-manifold with boundary, explicitly equipped with
the ambient orientation and outward-normal-first boundary orientation.
`boundaryDiffeomorph` identifies its intrinsic smooth boundary with the
regular level `F_g = 0`, with their actual induced atlases. This applies
TauCeti's proved regular-sublevel theorem, not an admission; see
`TauCeti.Geometry.Manifold.RegularValue.Scalar.Sublevel.Basic` and
`Scalar.Boundary` (the latter cites Lee, *Introduction to Smooth Manifolds*,
2nd ed., Proposition 5.47).

[PlanarHandlebodyProduct.lean](../../ExoticS4/Paper/Manifold/PlanarHandlebodyProduct.lean)
proves that the upper rounded face projects homeomorphically onto the whole
planar region. Its continuous height `h_g(z) ≥ 1` solves the actual equation,
and `fibre_iff` identifies every fibre as `[-h_g(z), h_g(z)]`.
`productHomeomorph` is the resulting homeomorphism

```text
Region g × [0,1] → H_g,
(z,s) ↦ (z,(2s-1)h_g(z)).
```

`height_eq_one_iff` proves that `h_g=1` exactly on the circular walls.
`product_boundary_iff` and `sharpBoundaryHomeomorph` identify the full sharp
product boundary (both endpoint faces and every circular wall) with the
intrinsic smooth boundary. `productHomeomorph_wall` proves that the full
closed interval coordinate on each wall is retained, up to `t=2s-1`.
This is an entire-solid homeomorphism and an exact boundary identification,
not only a deformation retraction or a regularity test on an unrelated level.
The product has corners; no diffeomorphism from a manifold with corners is
asserted for this homeomorphism.

## Precise remaining construction

Task (1) is still partial. Neither a homeomorphism from `H_(27+n)` to
`Pants.ModelHandlebody n` of #2077 nor the required boundary diffeomorphism
from `Pants.ModelSurface n` of #2072 is constructed. The product theorem
alone does not identify either of those marked objects. In particular this
PR does not prove a genus-classification theorem and use it as a substitute
for the marked comparison.

The next concrete step is a planar system of cutting arcs for `Region (27+n)`,
with its product disks, and an identification with #2077's specified attaching
feet and co-cores. A homeomorphism compatible with these data would transport
the constructed smooth atlas to that quotient. One must then construct a
boundary diffeomorphism from the corrected `Pants.ModelSurface n`, carrying
its full pants and annular coordinates, and compare the actual loops with
the reference crossing through face zero. The required positive cuff image
is the conjugacy class of
`modelHandlebodyBasis n (Pants.cuffWord e)`, with the orientations fixed in
#2077. No theorem here supplies this geometric word equality.

Consequently tasks (2) and (3), the face-zero/co-core free-basis comparison
and the actual oriented cuff difference words, remain open. Task (4), both
actual framed surgery ribbons with their prescribed initial placements,
also remains open at X 976–978 and 1445–1455. The task order is respected:
no later algebraic theorem is presented as a solution of the earlier geometry.

The explicit regular-sublevel route works analytically and as a product
thickening. A general smoothing theorem for corners or partial boundary
gluing is therefore not asserted necessary. The remaining construction is
an explicit marked geometric comparison; neither route has been ruled out,
and no additional standard theorem is proposed or admitted.

Decision 11 remains open with its unchanged consumed equation
`Cη ∘ F_* ∘ β_V = β_T ∘ A`. Neither handlebody automorphism realization nor
any replacement interface is added.

## Paper check and validation

No new false assertion in X was found. PI-040 remains open at X 1489–1496
and 1512–1522 for the marked model comparison and at X 976–978 and
1445–1455 for the actual framed ribbons. Its existing row records this
explicit smoothing progress. The sign repair in #2077 is retained unchanged;
X 1493–1496 explicitly permits inversion. PI-042 is unchanged.

There is no new sorry, axiom, native_decide, external admission, structure
field, or unconsumed hypothesis. All declarations construct the displayed
regions and maps or prove properties of them. The inherited standard
Heegaard/stabilization admissions and Detection's joint-construction
admission are unchanged. Main.lean, PLAN.md, the realization interfaces,
dependency files, and all earlier Lean modules are unchanged. No GitHub
comments were posted.

Final full local `nice -n 10 lake build` passed (35,113 jobs) without new
warnings, and full local `nice -n 10 lake lint` passed. CILint was regenerated
immediately before each command and includes all three new modules. All
17 kernel audits (sign and zero-set descriptions, both regularity theorems,
orientations, boundary diffeomorphism, continuous height, fibres, entire-solid
and boundary homeomorphisms, and wall-coordinate preservation) report only
`propext`, `Classical.choice`, and `Quot.sound`. `git diff --check` passed,
and paper-issue IDs have no duplicates. The new Lean files have 233, 138,
and 259 lines, all below 1,000.
