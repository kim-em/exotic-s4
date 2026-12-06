# GM.2: exact-height spatial transport after PR #311

VERDICT: PASS for closed protected sets disjoint from the band (PRs #343 and #377). [T8](T8.md) gives a FAIL for touching stationary collars with only carrier and framing-differential compatibility.

[PR #343](https://github.com/kim-em/exotic-s4/pull/343) constructs the original-normal
framed tubes and relative exact-time extension.
[PR #377](https://github.com/kim-em/exotic-s4/pull/377) constructs both the padded
stored flow and the actual `RegularSlabProduct` via
[`exists_regularSlabProduct`](../../ExoticS4/Lib/Movie/RegularSlabExistence.lean).
It retains the original normal map on an open neighborhood of the closed band,
including both ends, and treats empty and zero-length bands. This discharges the
regular-product obligation at TRL 6 for disjoint protection. Touching protection
requires a compatible full product germ in the chosen fixed collar, and is decided
separately in T8. The analysis below records the earlier audit from PR #333.

## Constraints on readings of arbitrary fillings

- F l.583–586 and 587–589 allow a local chart at each Morse event. One fixed
  quadratic with a fixed ordered normal equation need not match every event
  by an exact-height chart. In the example checked by
  `curvedBirthNormal_obstruction`, the nearby normal fibres have critical
  values that differ by the square of one ordered normal coordinate. A
  normalized event model must carry this critical-value germ. See
  [Morse model notes](../notes-gm2-morse-models.md).
- F l.589–598 and 698–701 allow a larger chart and a chosen continued
  product collar. [T8](T8.md) rules out exact stationary transport through
  a touching fixed collar whose defining equation varies with height, even
  with the same carrier and normal differential at the end cuts. Use a
  common padded height-product germ on retained contacts.
- With a fixed flag, a height-product collar can still project to coincident
  planar strands. [PR #523](https://github.com/kim-em/exotic-s4/pull/523)
  derives the protected derivative rank from transverse projected crossings
  and the absence of protected projected triples. This condition is joint
  across the retained patches. F l.589–598 allows a choice of continuation
  and time direction, and l.599–601 uses ordinary local movie comparisons.

## Scope and audited base

Worker: gm2. Branch: `codex-gm2-exact-spatial`. Audited upstream base:
`0cbf3d4d6`, with merged [#311](https://github.com/kim-em/exotic-s4/pull/311)
(`03db506985849e0ba6fedd1cc291bc917cb12619`). TauCeti is the stock pinned
`1b626015c500a5dcdeedabfe87e3fcd52cf28248`. No dependency patch, new axiom,
new sorry, or change to a Lean declaration is made by this spike.

The task's order is exact-height spatial transport, framed frozen Morse-template
instances, compatible pasting, and only then filling/cut/coupon adapters consumed
by GM.6 or the marking. The task explicitly requires a spike and stopping when
an obligation is structurally harder than expected. This audit stops at the first
obligation. It does not claim a refutation of geometric regular-slab triviality.

## Exact obligation

Write the ambient space as `ℝ × V`, with `dim V = 3`. For the compact saturated
regular band, let

- `e : M → ℝ × V` be the actual smooth sheet embedding;
- `f = Prod.fst ∘ e`, and `D : RegularSlabFlow I f a b`;
- `L = {x | f x = a}`, with its regular-level smooth structure;
- `q(s,x) = (e (D.flow (a - s) x)).2`, for `x ∈ L`;
- `N(s,y) = normal (s,y)` be the original complete normal defining map.

The output must **construct** a real-height family `P(s) : V ≃ₘ V`, its jointly
smooth inverse, a uniform compact spatial support and the required fixed exterior,
with `P(a) = id` and `P(s)(q(a,x)) = q(s,x)` at the original height `s`.
`SpatialTransport` is that output, not an acceptable existence hypothesis.

The framed discharge must also construct, near the whole original product band,

`N(s, P(s)(y)) = N(a,y)`.

With a suspension clock equal to actual height on an **open neighbourhood**
of `[a,b]`, this yields `RegularSlabProduct.normal_germ`.
The existing field asks for equality on a neighbourhood of the closed band,
including its ends, not just equality on the sheet or at interior heights.

Relevant contracts:
[`SpatialTransport`](../../ExoticS4/Lib/Movie/SpatialSlabs.lean),
[`RegularSlabProduct`](../../ExoticS4/Lib/Movie/SlabRealization.lean), and
[`SurfaceData.sameGerm_map_iff`](../../ExoticS4/Lib/Movie/GermTransport.lean).
In the audited base these are respectively at lines 31–44, 91–102 and 31–52.
`RegularSlabProduct.paths` already proves the carrier identity; its separate
`normal_germ` field cannot be inferred from that identity.

## Reuse: exact time is not absent from all the pinned APIs

1. [`RegularSlabs.lean`](../../ExoticS4/Lib/Movie/RegularSlabs.lean), lines
   112–121 and 132–156, constructs the actual intrinsic paths and an ambient
   extension. For a sheet embedded in four-space the extension acts in four-space.
   It follows `unitInterval.smoothTransition`, and it does not assert spatial
   height preservation. Taking its spatial coordinate does not give spatial
   diffeomorphisms.
2. TauCeti `Geometry/Manifold/SmoothIsotopy/Extension.lean`, lines 95–102,
   exposes the same smooth time change. It is not an exact-height result.
3. Crucially, TauCeti
   `Geometry/Manifold/SmoothIsotopy/Velocity/Basic.lean`, lines 135–147,
   **does** expose `TauCeti.exists_ambientVelocityField` for a jointly smooth
   **real-time** family `G : ℝ × L → V` through smooth embeddings, stationary
   before/after a finite time interval. It produces the exact velocity of `G`;
   its conclusion does not insert `smoothTransition`. The source may be
   noncompact, with a compact subset on which agreement is required.
4. TauCeti `Geometry/Manifold/Flow/TimeDependent.lean` provides complete
   time-dependent flows with smooth dependence and reverse-time inverses.
   `Geometry/Diffeomorphism/Diffeotopy/Flow.lean` packages the flow and fixed-point
   laws. The real-time flow, based at `a`, is the appropriate source of the
   real-height maps and inverse needed by `SpatialTransport`. The flow module
   also supplies `isOpen_setOf_forall_timeDependentFlowOf_mem` for compact-time
   neighbourhood control; the relative application still has to be constructed.
5. TauCeti `Geometry/Manifold/VectorBundle/Hom/Splitting.lean`, line 46,
   provides `ContMDiff.exists_contMDiff_clm_bundle_rightInverse`. Smooth
   right inverses therefore need not be developed from scratch. The section
   extension used inside `Velocity/Basic.lean` is another reusable primitive.

A valid unframed route is to construct the embedded regular-level family on a
slightly larger **local** height window, make its clock stationary outside that
window while keeping it equal to actual height on `[a,b]`, then use item 3 and
flow uniqueness. Closed protected sets disjoint from the moving spatial trace
can be handled by a cutoff equal to one near that compact trace and zero there.
One cannot recover the missing exact-time conclusion merely by composing with a
smooth inverse of `smoothTransition` at its ends: the transition has zero
derivative there, so a differentiable endpoint inverse would contradict the
chain rule. The real-time primitive avoids that problem.

This is a route to implement, not a theorem delivered by this PR. In particular,
we have not supplied the padded embedding family or its exterior compatibility.

Do not justify padding by silently asserting compactness of a larger saturated
band: compactness of `f ⁻¹' Icc a b` alone does not imply compactness of
`f ⁻¹' Icc (a-ε) (b+ε)`. On a noncompact continued sheet, remote components can
approach a cut height from outside without ever entering the original band.
Local neighbourhoods of the actual compact band need their own construction.

## Negative control: exact paths and equal framing differentials do not suffice

Consider the stationary cylinder of circles

`e(s,θ) = (s, cos θ, sin θ, 0)`, with `θ ∈ ℝ / 2πℤ` and `0 ≤ s ≤ 1`,

and the smooth original defining map

`N(s,x,y,z) = (x² + y² - 1, z + s² z³)`.

Its zero set is exactly that cylinder, since `1 + s² z² > 0`. Its derivative in
spatial variables on the cylinder is

`(δx,δy,δz) ↦ (2x δx + 2y δy, δz)`.

This is surjective and **independent of `s`**. The full ambient normal derivative
there also has zero height component. Thus the carrier, tangent planes, ordered
normal framing differentials, and all stored circle paths can be identical at
every height. The identity spatial family has empty support, smooth inverse,
`P(0) = id`, and satisfies all these carrier/path conditions at exact height.

Nevertheless it fails the required normal-germ equality. At any height
`s₀ > 0`, arbitrarily small nonzero `z` near a cylinder point give

`N(s₀,x,y,z) - N(0,x,y,z) = (0, s₀² z³) ≠ 0`.

Consequently equality fails on every neighbourhood of that point of the band.
This also defeats a repair based solely on matching the framing differential:
the difference already vanishes through first order on the entire cylinder.
The example is an explicit mathematical negative control, not a new Lean lemma.
It shows that an arbitrary unframed extension cannot discharge the contract; it
does not show that a suitably chosen framed extension is impossible.

## Construction requirement: preserve the defining map on a neighbourhood

A sufficient construction works with a spatial velocity `X(s,y)` satisfying,
on a suitable open neighbourhood of the actual band,

`d_y N(s,y) [X(s,y)] = - ∂_s N(s,y)`,

and agreeing with `∂_s q(s,x)` along every stored level path. Along its flow the
chain rule then gives `d/ds N(s,P(s)y) = 0`, yielding the full defining-map
identity. For the negative control the required normal correction can be seen
explicitly: its `z` velocity is

`-2s z³ / (1 + 3s² z²)`.

It is invisible on the sheet and to the first normal differential, but is needed
off the sheet. Arbitrary velocity extension does not impose this equation.

A construction from the actual geometric inputs still has to do all of this:

1. Use regular height on the regular normal zero sheet to prove that `d_y N`
   is surjective along the compact band, and on a genuine open neighbourhood.
   This is a spatial derivative statement, stronger than citing surjectivity
   of the full ambient normal derivative without using height regularity.
2. Choose a smooth right inverse `R` there. The particular solution
   `X₀ = -R(∂_s N)` satisfies the inhomogeneous equation. Along the sheet,
   `∂_s q - X₀` belongs to `ker d_y N`.
3. Extend that prescribed residual along the compact track and project the
   extension into the kernel with `id - R ∘ d_y N`. Its sum with `X₀` then
   preserves the defining map and follows the actual stored flow paths.
4. Construct the height padding and support cutoffs, retaining the equation
   on an open neighbourhood of the whole traced band and the required fixed
   exterior. Choose the suspension clock equal to height on an open
   neighbourhood of `[a,b]`: its existing `on_band` field alone certifies only
   equality on the closed interval, which is insufficient for this germ argument.
   If protected points lie on a stationary part of the sheet,
   their full normal germs must be compatible with fixing that part too.
5. Prove that a neighbourhood of the source product band follows trajectories
   inside the equation neighbourhood for every intervening height, including
   neighbourhoods of both cut ends. Equality only along the zero section is
   insufficient for `𝓝ˢ` germ equality. Integrate with exact height, establish
   uniform support/fixed-point laws and bundle the jointly smooth inverses.

The existing `FramedPerturbation.exists_relativeFramedDisplacement` transports
a defining map by **defining the new target to be its pullback**. It does not
identify this pullback with an independently fixed `normal` on an existing
regular band. Replacing the original target normal map to make `normal_germ`
definitional would change the requested obligation.

This is the structural increase in scope: a real-time carrier extension must be
upgraded to an extension satisfying an inhomogeneous normal equation on an open
set, with prescribed tangent motion, relative support and uniform neighbourhood
control. The pinned primitives help, but none of the audited applications supplies
those combined conclusions. No `SpatialTransport` input is added to disguise
this missing existence theorem.

## Consequences, ownership, and resumption gate

[#266](https://github.com/kim-em/exotic-s4/pull/266) still supplies distinct
critical heights; [#305](https://github.com/kim-em/exotic-s4/pull/305) still supplies
intrinsic slabs and ambient level paths. Their proved claims are unaffected.
[#311](https://github.com/kim-em/exotic-s4/pull/311) still supplies the conditional
adapted reader and conditional realization; no new instance is constructed here.

The regular-product gate is discharged by #377 for disjoint protection, using
the compatible flow data it constructs throughout the partition and reader. T8
identifies the remaining hypothesis at touching collars. The next geometric
obligation is the matching of framed Morse endpoint and trace instances with
the common chart, followed by compatible trace pasting and the filling adapter.
Projection strata and regular projected readings stay codex-gm3-owned.
Filling/ball-chart/dependent-label and arbitrary cut/coupon adapters remain open,
as do `Syntax.Presents`, K.12 and unconditional `readMovie_represents`.

## Paper audit and validation limits

No contradiction in the paper is established. F lines 587–598 compress event and
label straightening, regular product levels and frame alignment. F lines 698–713
need relative cuts, overlap cylinders, boundary bands and compatible pasting.
The full-germ transport obligation belongs to this repository's realization
contract; the stationary-cylinder example refutes an inference from path/framing
data to that contract. The paper allows compatible chart choices. F lines 599–601 still
use the genuine geometric marking's comparisons.

Validation is a source/interface audit and the explicit calculations above.
This Markdown-only spike adds no formal proof or assumption. Build results and
the exact published scope are recorded in the PR body.
