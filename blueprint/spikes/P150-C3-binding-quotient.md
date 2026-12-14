# C3 binding, cut facets and quotient consumers

Worker `p150-c3-binding-quotient`, continuing merged [#2240](https://github.com/kim-em/exotic-s4/pull/2240).
The target is upstream main. This records the initial consumer check, completed before construction.
`roundHomEquiv` and its named laws below are the proposed targets of
[#2122](https://github.com/kim-em/exotic-s4/pull/2122), not existing declarations.

| Remaining construction | Consumer | Sufficient weaker statement |
| --- | --- | --- |
| Smooth ordered binding and cut-facet identifications | Define the geometric zip/unzip generator and its image under the forward map in `roundHomEquiv`; calculate signed red detachment for `round_comp`, `round_place`, `round_reflect`. | Fix the actual ordered three-facet local model and marked ends. Identifying its computed prefoam up to relative isotopy or equality in the independently defined local-relation quotient suffices. An equality of raw dependent records is unnecessary. Disk topology alone does not prove smoothness or the binding order. |
| Full bicolored markings | Source and target of `HomQ`, the corner-rounding shift in `roundHomEquiv` (BHPW (2.18)–(2.19), l.608–620), and all three operation laws. | Fixed marked product collars with incidence-preserving boundary identifications suffice; changes of parametrization need only give the same quotient class. The red edge alone does not determine the marked web. |
| Movie quotient | Well-defined forward map and inverse in `roundHomEquiv`; well-defined stacking, planar insertion and reflection in the three operation laws. | Relations (2.6)–(2.10) and the required relative movie identifications on the disk-web Homs closed under these operations suffice. A category of all independently marked abstract prefoams is unnecessary. Presentation completeness is needed if identifying all embedded foam isotopy classes. |
| Cylinder expansion | Surjectivity from cup combinations to `HomQ`; the inverse identities in `roundHomEquiv`; unit/projector compatibility used by the quotient unit laws. | BHPW Lemma 3.8(3.4), l.1007–1038, as an equality in the local-relation quotient for the required rounded closed webs suffices. No equality of raw cylinders with a sum is possible or needed. Retain complementary dots and `sgn(ω)`. |
| Cup basis | Bijectivity of `roundHomEquiv` onto the same `FoamCat₀` coefficient Homs and its grading; reduction of the three operation laws to cup generators, then `MatchingModel.homEquiv_comp` on matchings. | Spanning modulo local relations plus the reflected-cap pairing (3.3), with its signs and complementary subsets, suffice. An arbitrary embedded-surface recognition theorem is unnecessary on the movie route. |
| Kernel equals radical | Faithfulness of `roundHomEquiv` when factoring the existing evaluation-state comparison through `HomQ`; transfer of equality from coefficients to quotient associativity, units and interchange. | Equality on precisely the required disk-web Homs suffices. It follows from local-relation cup spanning and nondegenerate cap tests. If a direct faithful cup-basis comparison is constructed, no separate global radical theorem is required. Zero against all closing tests alone proves only radical membership. |

The current `surfaceRelations` cannot replace the movie quotient:
`WebPrefoam.single_sub_expansion_not_mem_surfaceRelations` proves an obstruction from internal binding count.
`single_sub_expansion_mem_radicals` proves the corresponding equality only in evaluation states.
Neither theorem gives Lemma 3.8 in the local-relation quotient.

The operation laws must retain the same coefficient category and grading.
Their faithful comparison transfers matrix associativity, units and planar interchange to the quotient.
A module isomorphism from rounding alone does not establish composition.
No new geometric existence hypothesis, target-law hypothesis or cited statement is introduced.

BHPW l.1007–1067 was checked: (3.3) precedes independence, and (3.4) uses
`ω × [0,1] = sgn(ω) Iω Iω!` and neck cutting before spanning. The regular/dual-dot
sphere signs at l.1033–1035 must be retained. These steps are not yet proved here.
No new paper discrepancy has been established; PI-013/PI-015 remain unchanged.

## Zip and unzip

The restart reused the preserved worktree and the first run's
`FoamZipCutCoordinates.lean`. The existing saddle coordinates identify
the two complete blue cut facets with half diamonds. Sum and signed
difference identify each half diamond with a rectangle. The binding is
one edge of each rectangle and the other three edges are exactly the
corresponding part of the original saddle boundary.

On the diagonal plane, the rescaling
`x ↦ x / sqrt(cutoff (2*x²))` is strictly increasing, with positive
derivative, and maps the open interval `(-1/2, 1/2)` onto the real line.
Its inverse is smooth. The red region in the rescaled coordinates is
the parabolic segment `u² ≤ 2*t-1, t ≤ 1`. The binding is its parabolic
edge, with the smooth parametrization `t = (1+u²)/2` for
`-1 ≤ u ≤ 1`. A closed triangle covers the whole segment. The two
edges incident to its origin cover the binding and its opposite edge
covers the outgoing red interval. The disk identifications preserve
the full cut boundaries.

The rescaling along every radial ray gives an ambient chart on the
open disk `‖p‖² < 1/2` times the height line. The chart and its inverse
are smooth. The second coordinate has the sign of `x-y` and the third
has the sign of the saddle equation. In this chart the two blue
facets are opposite half planes, the red facet is perpendicular to
them, and the binding is their common axis (BHPW Figure 1, l.458–487).
The binding parameter increases from the negative diagonal branch to
the positive one. In the original `(x,y,t)` orientation the tangent
to that parameter, the inward red direction and the direction into
`x>y` form a positive frame, giving the paper's right-hand order.

Each blue facet retains a smooth full incoming arc and two outgoing
marked half arcs. The half arcs meet their original radial endpoints
and the red edge at the original blue-arc midpoints. The rounded
exterior edges meet precisely at those two theta-web vertices. Their
cut-boundary circles realize the two blue cycles and the red cycle in
`ThetaPrefoam.foam`. Chronological reflection exchanges the product
ends and realizes the reflected disk components on the actual unzip
carrier. The compact facet parametrizations give disk topology and
boundary attachments. A global smooth atlas through all the compact
corners and the relative isotopy to the pocket-and-saddle movie at
BHPW l.1555–1563 and l.1578–1581 remain separate.

## Cylinder expansion

`FoamBlueCylinderExpansion` proves the separating blue neck equation
in the existing abstract surface-relation quotient and specializes it
to one product annulus with its bottom and top circles marked.
The two terms are the dotted cup with undotted cap and the undotted
cup with negatively dual-dotted cap. The latter is the dotted cap
minus `h` times the undotted cap (BHPW (2.7), (2.12), l.494–498,
532–548, 987–988, and (3.4), l.1018–1038). The relation uses the
explicit neck-cutting generator of the quotient.

The embedded movie quotient, the bicolored comparison foams `Iω`
and their two signed composites, the expansion for a general
closed web, and the cup basis are still open. So are equality of
the local-relation kernel and radical, `roundHomEquiv`, its three
operation laws, and quotient associativity, units and interchange.

No new discrepancy was established at BHPW l.458–487, 494–498,
532–548, 597–627, 960–1067, or 1555–1581. PI-013 and PI-015 remain.
