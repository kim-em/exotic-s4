# P125: relabelling the C7 triangulation for the fixed planar holes

Worker `p125-c7-labelled-drawing`, based on draft
[#2182](https://github.com/kim-em/exotic-s4/pull/2182) at `fa9959a8b`.
Keep draft and auto-merge disabled; target main after the prerequisites.

The first audit chooses an explicit Hamiltonian order together with a
relabelling of the holes. The seed cycle is

```text
0,2,21,19,22,3,5,7,25,12,14,16,26,20,18,27,17,15,13,10,23,8,24,11,9,6,4,1,0.
```

The refined cycle inserts the new vertices in reverse order between `20`
and `18`. Assign vertex zero to the outer wall and the remaining vertices
in this order to the unit holes centred at `3,6,...,3g`. Neither `planar g`
nor the approved decision-12 theorem changes. The theorem permits any
fundamental-group isomorphism, so the changed order can be included in that
isomorphism while keeping the original prescribed vertex words and pants
incidence.

A finite check gives two classes of seed edges with no alternating
endpoints within either class. New edges from `16` use one class; new
edges from `20` and the edges between successive new vertices use the
other. This is a concrete candidate for a drawing by arcs on opposite
sides of the line of hole centres. Here the two sides refer to the planar
upper and lower half-planes, not to the two caps: both caps need their own
copy of the whole arc system. The outer-wall edges require separate arcs.

Compared with retaining the original numerical labels, this choice avoids
arbitrary point-moving diffeomorphisms and avoids routing a nonouterplanar
graph entirely in one half-plane. A spanning-tree traversal alone would
not control the remaining edges or cyclic order. The Hamiltonian cycle
and the two noncrossing classes give that additional information. These
are combinatorial data, not yet a smooth cap drawing, junction theorem,
cuff class calculation or pants parametrization.

Status at the claim: baseline full local `lake build` and `lake lint` passed,
with generated lint imports refreshed immediately before each. The full
source geometry, simultaneous helix joins, complete cuff classes and
complementary pants remain open. No new admission is authorized.
