# C3 matching rounds (plan task 12)

The straight-ended arcs of #2300 represent the two matchings in opposite half-planes. Mark
both halves at their endpoints. An upper arc from an even endpoint continues at its odd endpoint
into a lower arc. The lower arc continues at its even endpoint into the next upper arc.
The quotient of the subdivided web by its successor cycles identifies the connected components
of this carrier, with each half-arc marking the component of its even endpoint
(F l.1203–1206, 1296–1300).

The finite subdivision cylinder inserts the second arc at every cut of the relative matching
web. Gluing these cuts and relabelling gives the flat complex with one label per half-arc.
The inverse cylinder removes the subdivisions. The selected reference uses this flat complex
from arity two onwards, the vacuum from #2287 at arity zero, and the marked equatorial circle
of #2304 at arity one. The resulting bend preserves the homological degree and subtracts the
number of matching arcs from the quantum degree (F l.1229–1231, 1296–1299).

`Gl2DiskTheory.roundedCupBasis` transports the algebraic matching cup basis to
the selected round at higher arities, indexed by subsets of the planar components. The quantum
degree of the cup with dots on `S` is `-c + 2 |S|` for `c` circles. Task 29 still has to
calculate the actual signed cup and cap movies on the two unknot labels and then on these subsets. The opposite bends require the signed
sweep-around comparison. The snake identities in F l.1297–1298 leave the simultaneous sign
choice of the unit and counit undetermined (PI-015).
