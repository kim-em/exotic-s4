# Hölder boundary of a prescribed planar side annulus

Given the homeomorphism `F : Circle × I ≃ₜ K`, the signed depth bound
`d ≤ a * q.2` on `K` for `a ≠ 0`, the exact latitude
`F(w, 1) = (w, a⁻¹ * d)`, and a smooth embedding agreeing with `F(·, 0)`,
`preferredTransition_sideAnnulus_planarHolderBoundary` gives `C^{2,α}` boundary
for every `α ≤ 1` in orthonormal real coordinates. The domain is the open
Jordan annulus between the signed polar image of `F(·, 0)` and the circle
of radius `exp d` (Paper X, §2.2, lines 652–656, and §2.4, lines 864–883).

`planarSideAnnulus_region_of_parametrization` identifies this domain with the
interior of the signed polar image of the supplied `K`. The cylindrical
defining function is transported into the plane and the Hölder boundary
criterion applies to that interior.
[Lean theorem](../ExoticS4/Paper/Manifold/PreferredTransitionSideAnnulusPlanarBoundary.lean)
