# C7 cuffs through the real gaps

Worker p148-c7-gap-cuffs. Initial paper check completed 14 December 2026,
before starting the Lean construction and within the requested 45 minutes.
Base: #2235 (`46292b2c57`). Task: X 1489–1496 and 1512–1522.
This note distinguishes the proposed circles from their required disjoint
representatives. It does not assert that the geometric argument below has
already been formalized.

For genus g, put q_i = 3i + 3/2, for 0 ≤ i ≤ g. These points belong to the
g+1 real gaps, including the two outer gaps. For i < j take the Euclidean
circle with diameter [q_i,q_j]. Every hole centre c = 3k+3 is at distance
at least 3/2 from each endpoint. On the circle, squared distance from c is
affine in the real coordinate, so its minimum occurs at an endpoint and is
at least 9/4. Squared distance from zero is likewise affine, and is at most
q_j² < (3g+3)². The entire circle therefore lies strictly inside Region g.
This settles (a): no flattening or shrinking is necessary. The actual top
and bottom faces are curved cap graphs, not constant-height planes. Lift
using capInteriorGraph; its smoothness and injectivity were already proved.
Small endpoint changes of less than 1/4 within the same gaps retain strict
containment by the same argument.

There is an essential correction to the literal proposal. Two edges on
the same page incident to vertex i give circles containing the identical
point q_i on that cap. Noninterleaving endpoints do not make these circles
disjoint. This is a defect of the proposed representatives, not of X.
For an interval [q_i,q_j], replace its left endpoint by
q_i + 1/(8(j-i)) and its right endpoint by q_j - 1/(8(j-i)).
Distinct intervals with a shared left endpoint become strictly nested in
the required order; the same holds at a shared right endpoint. Intervals
whose right and left endpoints coincide become strictly separated.
Strictly nested and separated original intervals retain those relations.
Thus every noninterleaving page has disjoint complete circles after these
explicit changes. The endpoint changes stay within 1/8 of the midpoints.
The two caps are themselves disjoint. This is the version of the proposal
that can be used for a pants decomposition.

For (b), split the solid at Im z = 0. Each half is a ball: its planar
factor is a half disk with disjoint boundary indentations, hence a disk;
the height fibers are intervals, continuously trivialized by the existing
productHomeomorph. Their intersection has g+1 disk components, one over
each closed real gap. The part Q of either ball boundary outside the
interiors of these disks is a sphere with g+1 holes. An upper-page arc is
on the upper cap of Q; a lower-page arc is on its lower cap. The wall halves
connect these two parts of Q. The Hamiltonian book drawing gives the
triangulated sphere after filling Q's boundary disks. Separate the arc
endpoints on each boundary disk in its cyclic order as above. Truncating
each original triangle at its three vertices gives a hexagonal disk.
The whole boundary of the solid is the double of Q along its boundary
circles. A complementary component is consequently two copies of this
hexagon glued along the three vertex sides. It is connected and oriented,
its Euler characteristic is 2 - 3 = -1, and its other six sides join in
three circles, precisely the original triangle's three edge cuffs.
Thus it has genus zero and three boundary components. This argument does
not depend on the pages of those three edges: a mixed-page triangle uses
wall portions of Q, without changing the hexagon or the gluing. Counts
are 2g-2 pants and 3g-3 cuffs. Counts alone would not prove the assertion;
the double-hexagon identification supplies the components and their legs.

The actual half-ball contractions imply the common-basis word calculation.
Choose paths a_i from the upper ball to the lower ball through gap i, and
put y_i = [a_i a_0⁻¹]. The face-zero edge is a spanning tree in the graph
with two vertices and g+1 edges, so y_1,...,y_g is a free basis and y_0=1.
A complete cap circle crosses through its two endpoint gaps, so its class
is conjugate to y_i y_j⁻¹ or its inverse, simultaneously for both pages.
Changing a crossing point inside its gap does not change that class.
Cumulative products in any ordered hole basis also form a free basis;
the precise order/inversion comparison with cutDualLoop must be proved,
not inferred from homology or a count of crossings. This note does not
assert that comparison for the project's original basing convention.

Decision: continue with the gap construction with separated endpoints.
Its corrected topological pants assertion passes the paper check; the
literal unseparated circles fail disjointness. There is no need to replace
the solid by another two-ball model on this paper check. Formal construction
of its half-balls, gap disks, common based cuff homotopies, and smoothly
placed double-hexagon pants remains necessary. No new cited theorem or
source-existence hypothesis is introduced. The independent Heegaard
splitting construction (#2253) is excluded.

Paper check: no false assertion or newly established omission in
X 1489–1496 or 1512–1522. The endpoint separation is a correction to this
implementation proposal. Existing PI-040 records the unfinished smooth
source pants and their word equations.
