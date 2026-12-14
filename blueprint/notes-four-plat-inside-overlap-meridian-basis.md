# Positive meridian basis of the marked inside overlap

Paper X, §3.1, Figure 4 and lines 947–955, describes the crossing circle
around strands 1 and 2 and the opposite signs of their intersections with
its spanning disk. Section 3.2, lines 1034–1039, gives the ordered
strand-meridian product and the presentation conventions. Positivity of the
two meridians below refers to counterclockwise orientation in the physical
complex disk.

`FourPlatCrossingInsideMarkBasis` covers the physical punctured disk by
two open sets, each containing exactly one puncture before its removal.
Their intersection is convex and contains the marking. For sufficiently
small radii, each meridian and its straight whisker lie in the corresponding
open set. The basis theorem gives the radius bounds, disk containment, and
nonnegative imaginary coordinates for these whiskers. Seifert–van Kampen
identifies the two based classes with the generators of the free product
of two infinite cyclic groups.

`FourPlatCrossingInsideOverlapBasis` uses the height-preserving product to
deform the inside overlap onto its physical zero-height disk. The inclusion
takes the disk marking to the original inside marking.
`exists_insideOverlapMeridianBasis` gives, for every positive radius bound,
two positive based physical meridians and a single isomorphism to
`FreeGroup (Fin 2)` carrying the two classes to the corresponding generators.
The common-plane projection takes each class to the class of its physical
zero-height loop with the same whisker.

The modules come from `c1fdcb8146a169507f78c052ecb1f0b8ceafed03` and use the explicit
whisker properties proved in `FourPlatCrossingInsideAccess`.
