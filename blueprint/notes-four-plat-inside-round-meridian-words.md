# Inside meridian words in the round halves

Paper X, §3.1, Figure 4 and lines 947–955, describes the crossing circle
and the opposite signs of the two intersections with its spanning disk.
Section 3.2, lines 1034–1039, gives the signed strand meridians, the two full
twists, and the ordered strand-meridian product.

In the Lean crossing model the two meridians are counterclockwise in the
physical slice. Angular untwisting fixes the straight outer whisker and
inserts two negative circuits at the inner boundary of the annulus on the
straight inward whisker. Both circuits contract in the lower round half.
In the upper round half a positive inner boundary circuit has word
`u = g₀ * g₁⁻¹`, where `g₀` and `g₁` are the stable letters of that half.

In order of the outer and inner punctures, the lower words are `g₀` and
`g₁⁻¹`, and the upper words are `g₀⁻¹` and `u⁻¹ * u⁻¹ * g₀ * u * u`.
The witnesses are small meridians with whiskers in the upper half of the
crossing disk. The formulas hold for every basing path class in the
positive transverse piece. At either cutoff, `insideCutoffRoundPath` takes
the exact image of the original inside mark to the initial point of the
physical whiskers in that piece.
