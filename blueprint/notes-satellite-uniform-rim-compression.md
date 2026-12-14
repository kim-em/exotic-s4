# Uniform coordinates and angular compression at the satellite outer rim

Paper X, §2.2, lines 652–656, describes the cuffs and attaching annuli.
Section 2.4, lines 864–883, describes the pair-of-pants product and the
separating curve. The signed depth and the compression are coordinates and
maps of the formalization.

On a compact set of lifted native angles on the strict side of the separating
chord, `exists_uniform_roundedRim_calibration` gives one product neighborhood
with depth interval `(-r, r)` satisfying `0 < r < R` for any prescribed `R > 0`. The wall
map `B` and the end transition `F` are local diffeomorphisms there. The lift
`F` commutes with angular translation by `2 * Real.pi`, fixes the line at depth
zero, and has a uniform positive lower bound for its signed normal derivative.
The seam replacement equals `B ∘ F` at nonpositive depths and `B` at nonnegative
depths. [Uniform calibration](../ExoticS4/Paper/Manifold/SatelliteUniformRoundedRimCalibration.lean)

`exists_roundedRim_angular_compression` gives a common product neighborhood for
every positive compression radius `a`. Both compressed maps fix depth zero,
preserve the sign of depth, and have positive angular and signed normal partial
derivatives and positive Jacobian determinants. They give the original seam
replacement on their respective sides where the cutoff vanishes or
`2 * a ≤ |d|`. Where the cutoff is one and `|d| ≤ a`, the compressed map is
`(θ, d) ↦ (θ, c * d)` with `c > 0`.
[Angular compression](../ExoticS4/Paper/Manifold/SatelliteRoundedRimAngularCompression.lean)

In the type of `exists_compact_outerProfile_inverse`, the #2181
`rimAngleDiffeomorph` replaces `rimDirectionDiffeomorph`. Both send a strand
direction to the unit circle point obtained by dividing the radius-two
intersection of its ray by two.
The calibration uses the #2229 pointwise native phase and signed end-side
results and its positivity theorem for the transition in common wall
coordinates. The seam agreement uses #2213 and the compression uses the
Jacobian formula from #2170. The sign projections
`AngularCompressionOn.bank_neg` and `.bank_pos` in the selected source are now
`.depth_neg` and `.depth_pos`, with the same propositions.
