# Harmonic separators for the preferred exterior cuff comparison

Claim `I.10.satellite-planar-harmonic-annulus-generic-full-publication`.

Paper X, §2.2, lines 652–656, specifies the three marking annuli and the
two attaching pairs of pants. Section 2.4, lines 864–883, describes the
satellite bar, its boundary pairs of pants, and the separating exterior
cuff. In the formalization of this marking, the preferred exterior cuff
comparison uses the two side annuli between the outer levels and the
selected horizontal latitudes. The planar results here supply the
nonvanishing differential needed to use a harmonic separator as a regular
level function on such an annulus.

At a regular boundary sublevel, an
[interior tangent ball](../ExoticS4/Lib/Analysis/RegularSublevelTangentBall.lean)
can be chosen with its punctured closed ball in the strict sublevel.
[Hopf's lemma](../ExoticS4/Lib/Analysis/HarmonicSeparatorBoundaryDerivative.lean)
then gives positive derivative in every strictly inward direction at the
zero boundary and negative derivative at the unit boundary, given
harmonicity, continuity on the closure, differentiability at the contact
point, and values strictly between zero and one in the interior.

[The annulus theorem](../ExoticS4/Lib/Analysis/HarmonicAnnularContourWinding.lean)
takes an annular product agreeing with the collars near its ends, positively
oriented piecewise `C¹` collar contours, the inward derivative signs,
harmonicity, and continuity of the derivative on the closed annulus. It
proves that the differential is nonzero in the open annulus. The contour
comparison gives equal windings of `∂ₓu − i∂ᵧu` on nearby interior
contours, so the argument principle gives zero total multiplicity between
them. The inward derivative signs give nonvanishing on the boundary.
Applying these results to the two side annuli requires the collar and contour
data and a separator with the stated regularity and boundary values.
