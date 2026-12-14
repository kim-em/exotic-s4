# Smooth local inverses on the preferred exterior cuff

Paper X, §2.2, lines 652–656, specifies the cuff marking for the bar
attachment. Section 2.4, lines 864–883, describes the separating exterior
cuff and its preferred longitude.

Assume the comparison `Q` agrees with the preferred bicollar `K` on
the specified band `|t| ≤ η` in the positive marking. The positive marking
sends `(w, t)` to `(w⁻¹, -t)` in the original cuff coordinates. For a point
`q` of the open cuff buffer with coordinates `(w, t)`, the given common
cylinder coordinates `E` therefore satisfy
`(c (E q)).val = (K.collar (w⁻¹, t)).val` on this band.

`preferredTransition_commonCylinder_inner_local_of_centerWidth` proves
that `E` has smooth local inverses at every point with `|t| < η`. On this
open set the target diffeomorphism `c` composed with `E` agrees with the preferred
bicollar composed with circle inversion at fixed depth.
`exists_preferredTransition_commonCylinder_smoothInnerBand_of_centerWidth`
gives one positive half-width `δ` below `η`, the source buffer half-width
`L`, `K.radius`, and any prescribed positive bound. The formula and local
smooth inverses hold throughout `|t| ≤ δ`, including its boundary circles.
