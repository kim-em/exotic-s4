# Intrinsic satellite self-band smoothing and wall protection

Paper X, §2.2, lines 649–656, specifies the two self annuli and the external
annulus in the genus-two boundary marking. Section 2.4, lines 857–875, describes
the pants product in the strand tube and the self and external circles of the
knot bar. The radial interpolation and height regularization below implement
that marking in the Lean model.

The radial profile is affine near a regular outer endpoint and agrees with
the original linear profile on the inner band. The literal standard self-band
height is \(C^1\) and fails to be \(C^2\) at the central cuff. Replacing it by a
smooth, strictly decreasing height gives a local diffeomorphism throughout
each open self band. The two height reparametrizations fix all three marked
cuffs and agree with the identity off their independently chosen supports.

Given the normalized end-pants maps and their open-puncture-wall formulas, the
comparison is a local diffeomorphism at the preimage of every open puncture-wall
point after self-band smoothing. The closure of the exterior slab is disjoint
from both closed puncture walls. An exterior reparametrization that is the
identity off this slab therefore preserves the local puncture-wall comparison.

Smooth compatibility across the remaining rims and a global marked
diffeomorphism require further comparisons.
