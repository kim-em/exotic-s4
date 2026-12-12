# K.7 RIII signs in the raw smoothing coordinates

MWW Proposition 3.13 (lines 686–694) compares twelve eligible pairs of physical resolutions
in equations (3.3) and (3.4) (lines 624–667). The corresponding raw shaded matrices in
`R3EqualGrade.lean` require a signed dictionary. An exact specialization shows a discrepancy
for **every filtered representative** satisfying the paper's parallel normalization
(lines 612–621) in these raw coordinates.

A state is written in physical turnback bits in the order of the signed Lean cube.
Split the `101` circle into its shifts `+1` and `−1` using the actual cup, cap, dotted
cup and dotted cap in `ThreeSignedDelooping.lean`. A saddle in crossing `j` on an
admissible colouring has weight `(-1)^e r(colour)`, where `e` counts the preceding
turnbacks. The bare cap and cup have weight `1/r(colour)` on the circle and their
dotted versions have weight `r(colour)/2`.

The matching span from `MatchingSpanning.lean` and `MatchingFibre.lean`
(F lines 1196–1211) uses `Θ λ` times dot monomials. A coefficient has quantum
degree `3 - c + 2d`, where `c` is the relative matching permutation's cycle count
and `d` is the number of dots. Degree-zero chain maps match the original quantum
shifts, since these are the cohomological degrees before splitting. Only the
circle shifts alter the difference, so matching coefficients need at most one
dot. The calculation imposes external filtration support and the chain equation
on every boundary colouring. Neither a specific RIII reduction nor a homotopy
classification is needed.

| Front and back signs on `212` | `011 → 110` cylinder | `101 → 101`, low to high |
| --- | --- | --- |
| `+++` and `--+` | `+1`, `−1` | `−4`, `+4` |
| `++-` and `---` | `−1`, `+1` | `+4`, `−4` |

The displayed values use `r(false) = 2`, `r(true) = 2i` and the all-false boundary
colouring. Every map in the check has coefficient `+1` at `000 → 000`. The circle
inclusion and projection use identical matrices for corresponding front and back webs,
so equality of the unsplit raw matrices would imply equality of the displayed
low-to-high coefficients.

The Lean certificate is `SweepCoefficients.coefficient_eq_phase_mul` in
`R3CoefficientCertificate.lean`. It checks all twelve physical resolution
pairs, both circle summands, and all eight boundary colourings. Its input
is a list of matching generators selected by the actual cube and external
gradings. In each passage nine coloured chain equations determine the
coefficients from the parallel entry. Lean checks the equations and that
each multiplier has Gaussian norm a power of two. With a common parallel
coefficient this forces the endpoint phase `(-1)^(a₁ + b₂)` on the back
entry. Here `a₁` is the first external bit of the `212` state and `b₂` is
the first external bit of the `121` state.

A coefficient of quantum degree `d` is expressed in units of
`(r(false)/2)^d`. In these coordinates the differential and matching
formulas have Gaussian-integer coefficients with imaginary unit
`r(true)/r(false)`. The interpretation and the agreement of the cut and
circle colourings with the actual resolution webs are in
`R3CoefficientCoordinates.lean`. The finite colourings detect all entries
of a supported foam matrix. `signedCubeMatrix_eq_saddles` evaluates the
raw differential for both words and all eight sign triples. Its nonzero
edges are diagonal saddles with the sign from the preceding turnbacks.
`signedCubeMatrix_colour` evaluates each edge in the finite colourings,
using the circle pigment at the circle vertex when an edge meets it.
This extends the mixed calculation in [#619](https://github.com/kim-em/exotic-s4/pull/619).
`exists_coefficients` identifies the
matching entries of filtered chain maps with solutions of the finite
equations, and `sweepEqualGradeEntry_eq_phase_smul` carries the
comparison back to the entries before delooping. `R3HalfStatePhase.lean` gives the RII phase product if
the two placed half-states read these active bits and a common spectator
state. The geometric placement and independent signed completions still
have to establish that description. The Python check remains a regression
check for the two raw signed witnesses above.

F lines 1756–1762 compare a fixed-link normal-frame rotation using unframed movies with
boundary framing shifts. The meridional pole-track argument of MWW Definition 4.10 and
Lemma 4.11 uses the fixed spherical framing. The GM.4 handoff keeps the geometric
comparison of the actual collar reading to the signed sweep loop explicit, including the
framing normalization.


## Consecutive RIII moves

The first `n` external crossings are away from every RIII move (MWW lines 723–736), so the first
half of the state contains neither active crossing. `AlternatingState.lean` uses the crossings at
the positions `1, 3, ..., 2n - 1` instead, counted from `0` at the right. An RIII move acts on two
neighbouring positions and exactly one of them is counted. In equal external degree the sign of
this count changes by the local phase (`IsR3Move.sign_eq`). At a palindromic state the count is the
number of turnbacks in the first half (`alternatingCount_of_palindromic`). After the back matrices
are multiplied by these signs at both ends, the signs at the intermediate diagrams cancel
(`alternatingSign_comp`), and the signs at the palindromic ends are those of Lemma 3.11
(`signed_alternatingSign`). The states are functions on the matrix indices here. The placed sweep
diagrams that supply them are not constructed.

## Placed RIII moves

The front and back exteriors have the same resolutions and opposite signs at the external crossings.
`Diagram.Match` in `CrossingChange.lean` is a bijection of resolutions with an identification of the
webs, and `Diagram.Match.crossingChange` gives it for one crossing. `placed_entry_eq_phase_mul` in
`PlacedR3.lean` compares the front and back entries of an RIII move in any two matched exteriors. The
factor is the local phase of the two active crossings.
`placedComparison` writes the back matrix in the resolutions of the front diagram and gives the
`FilteredComparison` of the move. The state and the degrees of the exterior crossings are parameters.

## The RII maps

The front bigon has a positive crossing followed by a negative one, and the back bigon is its mirror
image. The sign of Lemma 3.11 (lines 586–601) is computed from `RII.Parallel.equiv` and its dual. The
insertion is the transposed removal, with the sign `-1` at the two turnbacks (`inclusion_val`), because
`edgeB` carries the Koszul sign and `edgeD` does not (`edgeD_gamma_val`). So the raw RII maps have
the signs of Lemma 3.11, and the raw RIII maps have the phases above. `back_insertion` and
`back_removal` in `R2Nested.lean` give the back maps as `signedEntrance` and `signedExit` of the
front maps.

For nested moves, `TransposeSign` records that an inverse is the transpose up to a sign at each
resolution. Changes of cuts have the sign `1`, and signs multiply under nested cancellation
(`TransposeSign.cancel`). `nested_removal` and `nested_insertion` in `NestedR2.lean` give the sign
`(-1) ^ k` of Lemma 3.11 for any number of pairs, and `nested_palindromic` gives Lemma 3.10.

## Matching presentations of the actual cube

`R3CoefficientMatching.lean` constructs the six subdivision cylinders
for each of the seven ordinary resolutions by following the actual
successor paths between cuts. The cylinders extend and recover the
boundary colours with coefficient one. Together with the existing
circle splitting they identify the entire nine-summand complex with
three-cut matching webs and transport any signed RIII candidate.

The relative permutation of the resulting matchings is the one used
in the finite check. Its cycles have the computed least-label
representatives. In degree-zero components permitted by the external
filtration, the grading excludes dotted generators. At the minimum
matching degree the actual entry is an undotted matching matrix times
a scalar of the coefficient ring, and at the other permitted degrees
it vanishes. `R3CoefficientUnits.lean` identifies the undotted basis
with the certified weight times the common unit in its quantum degree.
It evaluates both actual bare-circle cups and caps in their pigment
coordinates. In a local edge formula, the ordinary saddle has degree
one, the saddle with an undotted circle factor has degree zero, and
the saddle with a dotted circle factor has degree two. The sum of the
local formulas is the finite differential times the common unit in
its quantum degree. `R3TransportedDifferential.lean` composes the cube
entries with the subdivision cylinders and the split-circle cups and
caps, and shows that every entry of the differential in the matching
presentation is this sum. `R3ChainEquations.lean` cancels the common
unit in the equation for a filtered chain map and obtains the normalized
chain equations. The finite check then compares the entries of the two
passages in the matching presentation.

## Exposition notes

MWW lines 686–694 use corresponding oriented webs. In the raw shaded cube
coordinates the equality needs the endpoint turnback phase at both ends.
The two raw witnesses above rule out literal equality in those coordinates.
The oriented-to-shaded identification of the phase must use the placed
half-states and the RII signs of Lemma 3.11 (lines 586–601).

MWW line 713 cites Proposition 3.13 for nondecrease of external homological
degree. Lemma 3.12 (lines 675–683) establishes nondecrease. Proposition 3.13
compares the degree-preserving components, which Corollary 3.14 then composes.

The frame-only rotation at F lines 1756–1762 has the same parametrized
oriented product carrier and endpoint grading shift in the fixed and carried
readings. This identifies the signed product reading for that clip. The
moving-pole collar argument at F lines 590–598 also requires identifying the
actual general meridional movie with the K.7 front/reversed-back loop;
the frame-only comparison does not provide that geometric identification.
The GM.4 cut consumer composes the two signed readings through a common
middle chart, with the geometric identification of each reading as an
explicit input ([#682](https://github.com/kim-em/exotic-s4/pull/682)).
