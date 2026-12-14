# Smooth isotopy from an embedded annular product

Claim `I.10.satellite-smooth-annular-product-gives-parametrized-isotopy`, based on
`3b34df79`. The construction gives the parametrized isotopies used in relative isotopy
extension for the preferred outer anchors (Paper X, §2.2, lines 652–656, and §2.4,
lines 864–883).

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

Verification used Lean `4.37.0-rc1` and the manifest-pinned dependencies. The repository
import closure of the two modules consists of ten previously tracked Lean sources, checked
against `3b34df79`. Scoped Batteries lint passed, and `#print axioms` found only `propext`,
`Classical.choice`, and `Quot.sound` for the seven exported declarations.
Cylinder examples checked that both constructions supply the isotopies and track containment
required by `exists_preferredTransition_outerAnchorDiffeomorph`.
