# Continuous harmonic separator on a prescribed side annulus

Given the compact cylindrical annulus `K`, its parametrization
`F : Circle × I ≃ₜ K`, and the bound `d ≤ a * q.2` on `K`, take
`p = sideAnnulusPolar a`. The chosen latitude `F(w, 1) = (w, a⁻¹ * d)`
maps onto the circle of radius `exp d`. The outer curve is the range
of `w ↦ p (F(w, 0))`. The connected round annulus between the latitude
and the minimum radius of the outer curve lies in the interior of
`p '' K`. This identifies `p '' K` and its interior with the closed
and open Jordan annuli, respectively.
[Planar region](../ExoticS4/Paper/Manifold/SatellitePlanarSideAnnulusRegion.lean)

`exists_preferredTransition_sideAnnulus_harmonicSeparator` applies
`exists_harmonic_separator_jordanAnnulus` to this region. It gives
continuity on `p '' K`, harmonicity and `0 < u < 1` on its interior,
and the exact traces zero on the outer curve and one on the selected
latitude. The orientation, latitude, and annulus are supplied by the
parametrization and signed depth data (Paper X, §2.2, lines 652–656,
and §2.4, lines 864–883).
[Prescribed separator](../ExoticS4/Paper/Manifold/SatellitePlanarSideAnnulusHarmonicSeparator.lean)

Lean 4.37.0-rc1 checked the two boundary ranges and the equality of the
open domain with `p '' interior K`. Scoped lint passed. The separator
depends on `propext`, `Classical.choice`, and `Quot.sound`.
