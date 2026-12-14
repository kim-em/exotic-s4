# Smooth annular products from a given planar regular depth

Claim `I.10.satellite-planar-regular-depth-to-product-publication-prep`.
Paper X describes the attaching pairs of pants and their identifications in
§2.2, lines 652–656, and the separating exterior cuff for the knot-bar in
§2.4, lines 864–883.

Given a closed cylindrical annulus `K` with a homeomorphism from `Circle × I`,
let `f` and `g` be its prescribed smooth boundary embeddings at `0` and `1`.
Use the common `signedSideAnnulusPolar` coordinates followed by inclusion into
the plane. With `t = s * orientation` on side `s`, this map is
`p(w, r) = exp (t * r) • w`. The planar domain `Ω = p '' interior K` has
closure `p '' K`.
[Signed polar coordinates](../ExoticS4/Paper/Manifold/SatellitePreferredTransitionActualSideAnnulusPlanar.lean)

Given a scalar `U` continuous on `closure Ω`, assume it is smooth on `Ω`,
takes values in `(0, 1)` there, and has nonzero differential throughout `Ω`.
Require `U ∘ p ∘ f = 0` and `U ∘ p ∘ g = 1`, and let `D` be a continuous
extension of the planar differential to `closure Ω`. For each pair of inward
bicollars with the prescribed zero sections, assume that applying `D` to the
planar inward collar velocity at the boundary gives a positive value at
the zero level and a negative value at the unit level. The latter is the
positive inward derivative for `1 - U`.

The invertible manifold differential of `p` preserves regularity of `U ∘ p`
on the interior. In a bicollar `b`, the derivative with respect to the inward
collar parameter is `D` applied to the velocity of `r ↦ p (b (w, r))`.
Continuity of `D` and smoothness of the collar coordinates extend this formula to
the collar boundary. The annular interpolation theorem gives a smooth regular
depth on an open submanifold.
Inclusion into the cylinder maps the compact band onto `K` and the end levels
onto the two prescribed images.
[Planar differential transfer](../ExoticS4/Paper/Manifold/SatellitePlanarRegularDepthTransfer.lean)
[Annular regular depth](../ExoticS4/Paper/Manifold/SatelliteAnnularRegularDepth.lean)

The normalized depth flow gives a smooth annular embedding with image `K`.
It starts at `f` and reaches the image of `g` at time one. The given topological
parametrization yields a homotopy of the upper change of parametrization to
the identity, so its degree is one. Interpolating that change of
parametrization gives a smooth embedding `P` with `range P = K`,
`P(w, 0) = f(w)`, and `P(w, 1) = g(w)` pointwise.
[Product from a regular band](../ExoticS4/Paper/Manifold/SatelliteAnnularRegularDepthFlow.lean)
[Product from a planar differential](../ExoticS4/Paper/Manifold/SatellitePlanarRegularDepthFlow.lean)
