# Smooth annular products from a depth flow

Claim `I.10.satellite-annular-products-from-depth-flow-full-gate`, based on
`92fa2653`. Paper X, §2.2, lines 652–656, describes the attaching pairs of
pants and their identifications. Section 2.4, lines 864–883, describes the
knot-bar gluing and the choice of the separating exterior cuff. The results
below give a conditional construction of annular products and parametrized
isotopies for the preferred exterior cuff comparison.
[Paper X](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Exotic-four-spheres-detected-by-Khovanov-homology-December-4-2026/paper.pdf)

## Annular embedding and its image

Given a jointly smooth flow `φ` on a boundaryless Hausdorff smooth surface, a
smooth real-valued depth function `d`, a smooth circle embedding `f`, and
`a < b`, suppose the orbit of each `f(w)` has depth `a + (b − a)t` at flow
time `(b − a)t` for `0 ≤ t ≤ 1`.
[`smoothAnnularProductOfDepthFlow`](../ExoticS4/Paper/Manifold/SatelliteSmoothAnnularProductDepthFlow.lean)
gives the smooth embedding `P(w,t) = φ((b − a)t, f(w))` of the compact annulus
`Circle × unitInterval`. Depth determines the time, and the inverse of the
fixed-time flow recovers the point on the lower circle. The smooth map
`x ↦ (φ(a − d(x), x), (d(x) − a)/(b − a))` recovers the lower point and
normalized time on the annulus. Its composite with `P` has injective
differential. The extension to `Circle × ℝ` is locally a diffeomorphism along
the annular parameter domain, including the two endpoints.

If the lower circle parametrizes the entire level `d⁻¹({a})` and every point
`x` of the closed band flows back to that level at time `a − d(x)`,
`range_smoothAnnularProductOfDepthFlow` identifies the annular image with
`d⁻¹([a,b])`.

## Prescribed upper parametrization

Given a smooth embedding `g` parametrizing the entire upper level
`d⁻¹({b})` whose backward flow at time `−(b − a)` lies in the lower
circle, `range_smoothAnnularProductOfDepthFlow_one` identifies the image of
`g` with that of `P(·,1)`. The circle diffeomorphism
[`smoothAnnularProductUpperPhase`](../ExoticS4/Paper/Manifold/SatelliteSmoothAnnularProductDepthFlowPhase.lean)
is uniquely determined by the pointwise equation `P(e(w),1) = g(w)`. Given
degree one for this change of parametrization, the phase module applies
`exists_smoothIsotopyOfSmoothAnnularProductWithBoundaryDiffeomorphisms`
from [#2214](https://github.com/kim-em/exotic-s4/pull/2214) with the identity
at the lower end. This yields a smooth isotopy with endpoints `f` and `g`
and compact track exactly `range P`. The degree is an independent hypothesis
on the prescribed parametrizations.

`exists_smoothIsotopyOfDepthFlowOnBand` assumes that `f` and `g`
parametrize the entire bounding levels and that the flow advances depth by
signed elapsed time whenever the initial and prescribed final depths lie in
`[a,b]`. It derives the forward depth equation and both backward-flow
conditions, and gives the same prescribed-endpoint isotopy with compact
track exactly `d⁻¹([a,b])`.

## Compact regular bands

Given a smooth depth and a smooth Riemannian metric on a boundaryless
finite-dimensional Hausdorff manifold, compactness of `d⁻¹([a,b])` and
nonvanishing differential throughout it are the hypotheses of
[`ExoticS4.exists_normalizedDepthFlow`](../ExoticS4/Lib/Topology/RegularDepthFlow.lean)
from [#2215](https://github.com/kim-em/exotic-s4/pull/2215). Its complete
jointly smooth flow and signed depth equation supply the flow inputs to the
band theorem upon application. The same landed module proves
`ExoticS4.mapsTo_depthFlow_uIcc`, which gives containment of the full orbit
segment for either sign of the time. The two modules here take the jointly
smooth flow and the required depth equations as hypotheses. The first module also proves `depth_globalFlow_eq_add_of_forall_mem`
from TauCeti for a complete vector field, with unit depth derivative and
containment of the relevant orbit segment supplied. The product and isotopy
proofs take the depth equations directly.

Applying the criterion to the preferred exterior cuff requires a supplied
physical regular depth, identification of its two full bounding levels
with the prescribed circle embeddings, the degree-one condition, and
containment of the resulting tracks in the specified open sets for
[relative isotopy extension](notes-satellite-relative-outer-level-transport.md).
