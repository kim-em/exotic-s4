# Harmonic separators on the preferred satellite transition annuli

Paper X, §2.2, lines 652–656, specifies the cuff marking for the bar attachment.
Section 2.4, lines 864–883, describes the satellite bar, the two pairs of pants on
its boundary, and their separating exterior cuff. The Dirichlet construction
below uses the two compact annuli of #2239. [Compact side annuli](notes-satellite-preferred-actual-side-annuli.md)

Let `0 < R < L` and let `E` be an open embedding of the cuff buffer `|t| < L`
into `Circle × ℝ` that fixes the depth-zero circle pointwise. Write `P` for
`preferredTransitionCuffCoordinates E`. Both constructions apply
`exists_preferredTransition_actualSideLatitudes` to obtain a sign `σ ∈ {−1, 1}`
and a common `d > 0`. On source side `s ∈ {−1, 1}`, the horizontal latitude
`w ↦ (w, sσd)` is in the image under `P` of the open source band `0 < s t < R`.
The actual outer level is `w ↦ P(w, sR)`, and its oriented target depth
`sσ · P(w, sR).2` is strictly greater than `d` for every `w`.

In the signed target cylinder the polar coordinate map sends `(w,t)` in the
original target to `exp(sσt)w ∈ ℂ`. Thus the image `Cₛ` of the actual outer level
has parametrization `w ↦ exp(sσ · P(w, sR).2) · P(w, sR).1`, and the selected
latitude maps to the circle of radius `r = exp d` centered at zero. The compact
annulus in the proof of #2239 is the inverse polar image, in the corresponding
signed depth, of `filledHull Cₛ \ ball 0 r`. Its two endpoint parametrizations
are the actual outer level and the selected latitude, in that order. The
planar topology lemmas show that `Cₛ` is a Jordan curve with the closed disk of radius `r` strictly
inside it. The open annulus `Ωₛ = (filledHull Cₛ \ Cₛ) \ closedBall 0 r`
is bounded and connected with closure `filledHull Cₛ \ ball 0 r` and frontier
`Cₛ ∪ sphere 0 r`. [Planar topology](../ExoticS4/Paper/Manifold/PreferredTransitionPlanarAnnulus.lean)

At a point of `Cₛ`, the inverse Riemann map of the bounded Jordan domain
extends homeomorphically to the boundary. At a point of the inner circle,
`z ↦ r/z` maps the closed annulus into the closed unit disk. These maps give
harmonic barriers that vanish at the specified point and are positive
elsewhere on the closure. [Harmonic barriers](../ExoticS4/Paper/Manifold/JordanDomainPeakFunction.lean)

The Perron construction uses the constants zero on `Cₛ` and one on `sphere 0 r`
as continuous data on the two disjoint compact boundary components. The
maximum principles give `0 < uₛ < 1` throughout `Ωₛ` from connectedness and
the distinct boundary values. [Perron construction](../ExoticS4/Paper/Manifold/PreferredTransitionHarmonicSeparator.lean)

For each side, `exists_preferredTransition_actualSideHarmonicSeparators` gives
a real function harmonic on `Ωₛ` and continuous on its closure, with value zero
on the image of the actual outer level and value one on the image of the
selected latitude. [Two-side theorem](../ExoticS4/Paper/Manifold/PreferredTransitionActualSideHarmonicSeparators.lean)

The four Lean modules linked above have identical source at `d0ea8c20` and
`1d61a52c`.
