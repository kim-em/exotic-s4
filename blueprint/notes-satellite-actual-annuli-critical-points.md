# Nonvanishing differential on the actual side annuli

Claim `I.10.satellite-actual-annuli-critical-points-publication-prep`. X, §2.2,
lines 652–656, identifies the two attaching pairs of pants left after removing
the three open marking annuli. X, §2.4, lines 864–883, constructs the satellite
bar and the external circle bounding the two punctured tori that contain the
self circles. The annuli used here lie between the actual outer levels of the
preferred cuff comparison and its two selected horizontal latitudes.

The theorem takes a preferred cuff buffer of half-width `L`, a level `0 < R < L`,
an open embedding `E` of the buffer into the cylinder fixing the central
circle pointwise, and smooth embeddings parametrizing both outer levels.
Writing `P` for the preferred cuff coordinates of `E`, the construction
chooses one orientation sign `ε` and one `d > 0` for both sides. For a side
`s ∈ {−1, 1}`, signed exponential polar coordinates send `(w,t)` to
`exp((s ε)t) w`. The outer Jordan curve `C` is the image of `P(w,sR)` and the
other endpoint is parametrized by `w ↦ (exp d) w`. With `r = exp d`, the open
annulus `Ω` is the bounded component of `ℂ \ C` with the closed disk of
radius `r` removed. Its closure is the filled hull of `C` with the open disk
removed. The closed disk is contained in the bounded component of `ℂ \ C`.
The open annulus is preconnected by the product parametrization with its
two end circles removed.
[Cylindrical annuli](../ExoticS4/Paper/Manifold/SatellitePreferredTransitionActualSideAnnuliAssembly.lean) ·
[Signed polar coordinates](../ExoticS4/Paper/Manifold/SatellitePreferredTransitionActualSideAnnulusPlanar.lean) ·
[Planar region](../ExoticS4/Paper/Manifold/SatellitePlanarSideAnnulusRegion.lean)

For each side the theorem takes a function `u : ℂ → ℝ` satisfying
`HarmonicOnNhd u Ω`, `ContDiffAt ℝ 1 u z` at every `z ∈ closure Ω`, `u = 0`
on `C`, `u = 1` on the radius-`r` circle, and `0 < u z < 1` for `z ∈ Ω`.
The `ContDiffAt` condition is ambient and supplies continuity of `u` on the
closure, ambient differentiability there, and continuity of the real
Fréchet derivative on the closure. The conclusion is `fderiv ℝ u z ≠ 0`
at every `z ∈ closure Ω`. Existence of a separator with this ambient
regularity remains a separate input to its application.
[Actual side annulus theorem](../ExoticS4/Paper/Manifold/SatellitePreferredTransitionActualSideHarmonicCriticalPoints.lean)

1. Disjoint inward bicollars give a product homeomorphism of the compact
   annulus that preserves both boundary parametrizations. It agrees with the
   smooth inward collars on intervals at both ends. In a planar bicollar `b`,
   the negative inverse depth `−(b⁻¹ z)₂` presents the annulus locally as a
   regular sublevel and has differential `−1` on the inward collar velocity.
   The interior tangent ball and Hopf theorems of #2258 give a positive
   derivative at the zero boundary and a negative derivative at the unit
   boundary in the respective inward directions.
   [Product with prescribed collars](../ExoticS4/Paper/Manifold/SatelliteSideAnnulusCollarProduct.lean) ·
   [Planar collars](../ExoticS4/Paper/Manifold/SatellitePlanarSideAnnulusCollars.lean) ·
   [Hopf signs](../ExoticS4/Paper/Manifold/SatellitePlanarAnnulusCollarDerivative.lean)
2. The angular parametrization is smooth and injective on a half-open turn
   on each collar level. The annular product supplies a homotopy in the
   punctured plane to the counterclockwise round latitude. The orientation
   theorem of #2258 gives Jordan sign `+1` for both interior contours.
   [Collar contours](../ExoticS4/Paper/Manifold/SatellitePlanarAnnulusContours.lean) ·
   [Round boundary orientation](../ExoticS4/Lib/Analysis/PlanarAnnulusContourOrientation.lean)
3. The generic contour theorem of #2258 uses the two Hopf signs and the
   continuity of the derivative to compare the windings of
   `∂ₓu − i∂ᵧu` on interior contours close to the two boundaries. The chord
   homotopy uses the product coordinate directed from the zero boundary to
   the unit boundary. Injectivity of the product keeps the chords nonzero.
   The critical set is compact and lies between the contours for sufficiently
   small offsets. The argument principle on the cycle given by the outer
   contour minus the inner contour gives zero total multiplicity, so the
   interior differential is nonzero. The Hopf signs give the boundary
   conclusion.
   [Contour comparison](../ExoticS4/Lib/Analysis/HarmonicAnnularContourWinding.lean) ·
   [Argument principle on the annulus](../ExoticS4/Lib/Analysis/AnnularCriticalPointCount.lean) ·
   [Application to the collared annulus](../ExoticS4/Paper/Manifold/SatelliteHarmonicAnnulusCriticalPoints.lean)
