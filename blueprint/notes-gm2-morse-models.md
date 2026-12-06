# Framed Morse model cores and regular end charts

F 582–586 reads the interior critical events in local charts.
F 587–598 straightens events and labels, takes regular product
levels between them and aligns frames in chosen charts. F
698–713 uses matching cylinders at moving cuts and relative
boundaries. The constructions here use ascending height.

## Local models and physical ports

In coordinates `(s,x,y,z)` use the graph `s = q(x,y), z = 0`
with ordered full defining map `(s − q(x,y), z)`. For birth
take `q = x²+y²`, for death its negative, and for saddle take
`q = xy`. The model coordinates `(x,y,n,z) ↦
(q(x,y)+n,x,y,z)` are globally smooth in both directions.
The tangent-first orientation on the graph is the `(x,y)`
orientation. At positive regular height the birth is an
untwisted circle and at negative height it is empty. For
death the nonempty slice is below the event, with the circle
orientation reversed in the same coordinates. The circle
covectors in a regular slice are radial and vertical, with
constant sign on the radial coordinate. Both model disks
extend the normal framing across the event. The two flat
decorated diagrams use the original shifted `Morse.birth`
and `Morse.death`, with zero framing correction.

For the saddle, cut the graph over `|x|,|y| ≤ 1` at heights
of absolute value smaller than one. The planar positive
height-slice tangent is proportional to `(-x,y)`; it points
into both `x` sides and out of both `y` sides. In clockwise
order the ports are `+x,-y,-x,+y`. Index each of the two
`x` ports and each of the two `y` ports by their sign.
Below the event the branches are in the opposite-sign
quadrants, and the matching is the transposition. Above
the event they are in the same-sign quadrants, and the
matching is the identity. The checkerboard outgoing ends
are the two `x` ports, with blue arrows in the reverse
direction. On each component the planar diagram has no
crossings and the planar and vertical normals give
zero twist in the induced port reference. The exact
`Morse.saddle` on the two distinct arcs realizes the
change of matchings with stored shift `+1`.

The Lean family `MorseModel.Core` is indexed by the actual
decorated endpoints and event. Its `trace` selects the
specified framed graph on the corresponding window.

## Regular seams in the model

On an open saddle port with `x ≠ 0`, use the coordinates
`(s,x,n,z) → (s,x,(s − n)/x,z)`. On a port with
`y ≠ 0`, keep `y` and solve for `x`. Both preserve the
actual height and the complete defining function at every
normal offset. The same chart is defined across both
adjacent cut levels. A regular circle chart uses
`(s,u,n,z) ↦ (s,√(ε(s − n))u,z)` for `u ∈ S¹`, with
`ε=1` for the birth and `ε=−1` for the death. The argument
of the square root is positive on a padded product collar
around the nonempty cut. When both leaves are restrictions
of the same graph and use the same spatial window, the two
source germs agree on open seam neighborhoods by construction.
The theorem `pastes_trace` proves the carrier union and this
full germ agreement. Common diagram names alone give no
such compatibility for independently placed leaves.

## Regular product bands of an actual filling

[`exists_regularFillingSlab`](../ExoticS4/Lib/Movie/RegularFillingSlab.lean)
uses the continuation of the original filling and the
chosen product chart. For a compact saturated regular band
clear of the holes and disjoint from the protected spatial
set, it produces the flow and product required by the
regular reader. The product has exactly the chart image of
the original carrier in that band and retains the original
defining map pulled through the chart. The other pieces and
their dependent labels stay in the input filling. The
converse construction from a supplied adapted reading to a
ball filling is already `AdaptedSurfaceMovie.exists_ballFilling`.

## The fixed-height comparison for general fillings

A general Morse event can have the same carrier and
first-order framing as the birth model while its full
height-normal germ differs. Compare the model equation
`N_0(s,x,y,z) = (s − x² − y²,z)` with
`N_1(s,x,y,z) = (s − x² − y² − z²,z)`. The sheet, its
height function and the ambient normal covectors along the
sheet coincide. If an ambient equivalence preserves height
and pulls `N_1` back to `N_0` near the event, the point
`(0,0,0,z)` for small nonzero `z` must map to
`(0,X,Y,z)` where `X²+Y²+z²=0`. This is impossible.
In normal coordinates the invariant is the critical value
of height on each nearby normal fiber. With a smooth
fiberwise critical section and the parametric Morse lemma,
the local form is `s = c(n) + q(x,y)`, where `n` is the
original *ordered* defining value and `c(n)) is this
critical-value germ. The example differs by a square in
one normal coordinate. Lean checks the obstruction in
`curvedBirthNormal_obstruction`. Changing the original defining map
would change the reader contract.

The quadratic models above give explicit elementary cores
and the adjacent endpoint data. A full trace on arbitrary
placed decorated syntax still needs the chart-dependent
normal-fiber critical-value datum, realizations of the
exterior and comparisons of the collar charts. GM.1's
fixed-height comparison takes actual band realizations
and stationary seams as inputs. To assemble a general
filling, choose the compatible parameters, construct the
padded regular and Morse leaves with those charts, and
thread the untouched exterior and dependent labelled
holes through that comparison. The present reader still
takes these data. The counterexample concerns a stronger
fixed-height full defining-map normal form than F
582–598 asserts.
