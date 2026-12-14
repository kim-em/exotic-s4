# Smooth isotopy from an embedded annular product

Paper X, §2.2, lines 652–656, specifies the cuff marking for the bar attachment.
Section 2.4, lines 864–883, describes the satellite bar, the two pairs of pants on
its boundary, and the separating exterior cuff. For the preferred exterior cuff
comparison, a supplied smooth annular product gives a parametrized isotopy of its
boundary circles.

[`smoothIsotopyOfSmoothAnnularProduct`](../ExoticS4/Paper/Manifold/SatelliteSmoothAnnularProductIsotopy.lean)
takes a smooth embedding `P : Circle × unitInterval → M` into a finite-dimensional
boundaryless manifold and pointwise identities for the two prescribed boundary maps.
It gives the TauCeti smooth isotopy `(t,w) ↦ P(w,t)`. Its full track is exactly `range P`,
so the track itself is compact and lies in any set containing the annular image.

[`exists_smoothIsotopyOfSmoothAnnularProductWithBoundaryDiffeomorphisms`](../ExoticS4/Paper/Manifold/SatelliteSmoothAnnularProductPhase.lean)
allows the endpoint equations to use degree-one smooth circle diffeomorphisms `e₀` and `e₁`.
It interpolates their real lifts by `(1 - t) F₀(x) + t F₁(x)`. The interpolated lift has unit
deck translation and strictly positive angular derivative on the closed time interval.
Descent gives a jointly smooth family `eₜ` realizing both diffeomorphisms pointwise at the
ends. The isotopy `(t,w) ↦ P(eₜ(w),t)` has the same compact track, since each `eₜ` is surjective.

For two supplied products in the cylinder, containment of their images in the
respective open sets gives the full-track containment required by
`exists_preferredTransition_outerLevelDiffeomorph`. The endpoint identities
give the prescribed parametrizations for that theorem. See the
[relative isotopy extension for the preferred outer level circles](notes-satellite-relative-outer-level-transport.md)
from #2199.

The Lean declarations in both modules depend only on `propext`,
`Classical.choice`, and `Quot.sound`.
