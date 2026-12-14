# Smooth annular products from a depth flow

Claim `I.10.satellite-smooth-annular-product-from-depth-flow`, based on `6e67a405`.
The criterion supplies annuli for the marked cuffs used in relative isotopy extension
for the preferred outer anchors (Paper X, §2.2, lines 652–656, and §2.4, lines 864–883).

On a smooth surface, let `f` be a smooth embedded circle at depth `a`, let `φ` be
a smooth flow, and let `a < b`.
[`smoothAnnularProductOfDepthFlow`](../ExoticS4/Paper/Manifold/SatelliteSmoothAnnularProductDepthFlow.lean)
parametrizes the annulus by `(w,t) ↦ φ ((b-a)t) (f w)` for `0 ≤ t ≤ 1`.
Its depth is `a + (b-a)t`. The depth determines the time, and injectivity of the
fixed-time diffeomorphism gives injectivity on the lower circle. The smooth
recovery of time and backward flow also show injectivity of the differential.
The unrestricted flow map on `Circle × ℝ` is therefore a local diffeomorphism
along the annulus, including at the two endpoint circles. The annular image is
compact.

If the prescribed upper circle parametrizes the upper level and its backward image
lies in the lower circle, the two upper images agree. The inverse time map proves
that every point of the prescribed upper circle is attained at time one. Equality
of images gives the smooth change of parametrization.
[`exists_smoothIsotopyOfDepthFlow`](../ExoticS4/Paper/Manifold/SatelliteSmoothAnnularProductDepthFlowPhase.lean)
uses the existing interpolation of degree-one circle diffeomorphisms to give a
smooth isotopy with both prescribed endpoints and the same compact track. If the
lower circle parametrizes the entire lower level and every band point flows back
to that level, the product image and the isotopy track are the entire closed band.

For a supplied regular depth on a compact band and a smooth Riemannian metric,
[`exists_normalizedDepthFlow`](../ExoticS4/Lib/Topology/RegularDepthFlow.lean)
constructs the complete smooth flow of the normalized gradient with compact support.
Starting at a depth in the band, the flow remains in the band for every signed time
whose prescribed depth lies in the band, and the actual depth at that time equals
the prescribed depth.

The pinned TauCeti theorem `exists_bandHomeomorph_diffeomorph` gives a homeomorphism
of the closed band, a diffeomorphism on the open band, and diffeomorphisms on the
levels. The annular embedding above uses the smooth structure on the closed interval
at both endpoints.

The three Lean modules and their twelve previously tracked imports elaborated with
Lean `4.37.0-rc1` and the manifest-pinned dependencies. The scoped Batteries audit
passed for all three modules. The fourteen exported declarations use only
`propext`, `Classical.choice`, and `Quot.sound`. A focused example checked that the
normalized flow supplies the exact-band isotopy criterion.
