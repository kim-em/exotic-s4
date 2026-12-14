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
