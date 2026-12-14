# The marked crossing cover and the cap meridian

Paper X, lines 947–955 and 1034–1039, describes the crossing circle and
the cap presentation. The upper and lower open sets in the plotted
link complement have two path-connected overlap components, inside and
outside the crossing disk. The marked cover takes the outside component
as preferred. Its upper and lower paths from the outside marking to
the inside marking are the reversed upper semicircle and the lower
semicircle. The nonpreferred stable letter is the inverse normal circle
based at the outside marking.

Conjugation along the upper semicircle moves that letter to the inside
marking. The two consecutive oppositely directed upper semicircles
cancel, giving the inverse normal circle based at the inside marking.
The inclusion into the spherical complement and change of basepoint
along `twistToCrossingParallel` then give the exact class
`capCrossingMeridian⁻¹` in traversal order.

The next step is to express the marked van Kampen universal property
using the three outside and two inside overlap generators. Evaluating
their images in the landed side-group bases gives the relators needed
for comparison with `LinkGroup`.
