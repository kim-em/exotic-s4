# Topology of the actual C7 model boundary

Worker: p59-c7-pants-cuff-homotopies. [#2101](https://github.com/kim-em/exotic-s4/pull/2101) is stacked on [#2098](https://github.com/kim-em/exotic-s4/pull/2098) and remains draft, with auto-merge disabled.

## Surviving results

`PlanarHandlebodyBoundaryConnected.lean` proves that the chosen smooth solid, its planar region and its entire intrinsic boundary are path connected. The proof uses actual paths in the two endpoint faces and the full circular walls of the sharp product boundary. The product-boundary homeomorphism transfers this to the smooth boundary.

`PlanarHandlebodyEuler.lean` uses the actual contractible central region and g contractible open handles with 2g contractible overlaps to compute singular Euler characteristic 1-g for the solid and its planar region.

`PlanarHandlebodyBoundaryCover.lean` constructs the open cover s>1/3 and s<2/3 in the sharp boundary. The upper member deforms to the upper face by s ↦ 1-(1-t)(1-s), keeping its planar coordinate. Reflection treats the lower member.

`PlanarHandlebodyBoundaryEuler.lean` identifies their actual intersection with the circular walls at heights -1/3<h<1/3. The original coordinates identify each component with Circle times that open interval, and its Euler characteristic is zero. The whole intrinsic boundary consequently has singular Euler characteristic 2-2g.

`KnotBarModelBoundaryTopology.lean` specializes the boundary results to g=27+n. No oriented edge cuff or framed surgery ribbon is identified by these invariants.

## Direct boundary construction

[P60](P60-C7-pants-on-actual-boundary.md) supersedes the proposed comparison with a separately glued surface. `ModelSurface n` is now the actual boundary itself. The unused quotient construction and the classification proposal have been removed. There is no remaining smooth classification prerequisite and no classification admission.

The remaining task is explicit edge-indexed pants and annular coordinates on that actual boundary, their actual oriented homotopies to the ordered face-path loops, both framed surgery ribbons on a common initial splitting, and assembly with the stabilized basis and `Characters.independentKnotPantsWords` on both knot bars. The based-group isomorphism and relative-path-class equivalence of #2098 supply no map on boundary points. Decision 11 retains the exact interface in [P30](P30-C7-model-pants-ribbons.md).

No false assertion of X was established. PI-040 remains IMPLICIT for X 976–978, 1445–1455, 1489–1496 and 1512–1522. The external Heegaard and relative stabilization admissions and Detection's joint construction admission remain unchanged. Main.lean and PLAN.md are unchanged. No GitHub comments were posted.

At #2101, full local `lake build` and `lake lint` passed after regenerating `ExoticS4/CILint.lean` immediately before each. The five original modules' kernel audits used only `propext`, `Classical.choice` and `Quot.sound`. P60 repeats full validation after its changes.
