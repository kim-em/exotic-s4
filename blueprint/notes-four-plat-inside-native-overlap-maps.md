# Native inclusions of the marked inside overlap

Paper X, §3.1, Figure 4 and lines 947–955 identifies the two strands that
meet the crossing disk and their opposite intersection signs. Section 3.2,
lines 1034–1039 gives the two full twists and the ordered strand-meridian
product.

`insideNativeOverlapMap` is induced by the inclusion of the inside overlap
component into the selected original side. Its basing path goes from the
preferred point to the cutoff through the positive transverse piece, then
follows the native cutoff trace in reverse to the original inside mark.
Products of based loops are written in traversal order.

For the same positive physical meridians of the outer and inner punctures,
the lower inclusion gives `g₀` and `g₁⁻¹`. The upper inclusion gives `g₀⁻¹`
and `u⁻² * g₀ * u²`, where `u = g₀ * g₁⁻¹` and the letters are the stable
letters of the corresponding side. The formulas hold for every basing path
class in the indicated transverse piece. The two physical meridians can be
chosen with arbitrarily small radii and form one free basis of the marked
inside overlap group. The existence theorem gives disk containment, the
radius bounds and nonnegative imaginary coordinates for these same whiskers.

The module is ported from `f796d660868414aada836a9136882b4d74a943c6` over the
[physical overlap basis](notes-four-plat-inside-overlap-meridian-basis.md)
and the [round-half meridian words](notes-four-plat-inside-round-meridian-words.md).
