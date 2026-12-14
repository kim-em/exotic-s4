# Embedded blue tangles and product placements for C3

Worker `p114-c3-embedded-disk-foams`, continuing
[#2155](https://github.com/kim-em/exotic-s4/pull/2155), now merged.
[PR #2164](https://github.com/kim-em/exotic-s4/pull/2164) targets main.
The assigned target is steps 1–3 for #2033 in #2122. This PR proves a
geometric part of their prerequisites; **none of those three steps is
complete**.

## Proved geometry

[`EmbeddedBlueTangle.lean`](../../ExoticS4/Lib/Gl2/Blanchet/EmbeddedBlueTangle.lean)
defines actual blue tangles in the unit disk, with finitely many labelled
smooth interval and circle components. Whole components are disjoint,
arc interiors and circles lie in the open disk, and both ends of every
arc lie on the boundary circle. These are geometric object data, not a
basis or a quotient defined by evaluation. Smooth circle components reuse
`TauCeti.SmoothLinkEmbedding`, also used by the existing C3 movie work.
No spherical projection or crossing construction from #2161 is duplicated.

The combined parametrization of every component is a closed embedding
of a compact source. The complete tangle meets the disk boundary at
exactly its specified arc ends. The product trace is another closed
embedding; its individual arc and circle surfaces are smoothly embedded
rectangles and annuli with their actual source manifolds with corners.
Its image is exactly the tangle times `[0,1]`. Its side boundary is exactly
the specified endpoints times `[0,1]`, and its two height collars have
the original tangle as their spatial section. Thus interval seams have
not been replaced by closed-web components.

[`DiskPlacement.lean`](../../ExoticS4/Lib/Gl2/Blanchet/DiskPlacement.lean)
defines smooth planar embeddings, defined on the whole plane, carrying
the unit disk into itself. It constructs their smooth product extensions
and nested placements. Actual placement commutes with every height
change, reflection, product cylinders, height sections, stacking and
unions. It preserves specified product end collars with the same width.
Stacking a family of placed subsets agrees with placing the family of
stacked subsets. Disjoint closed input disks keep arbitrary fillings
supported in those disks disjoint, regardless of overlap in height.
The product trace of an actual blue tangle satisfies these placement
identities. These equalities concern complete geometric subsets.

## Exact remaining work

This is only the blue arc/circle subcase of the disk-web objects.
Neither simultaneous realization of every prescribed noncrossing matching
nor a radial collar at each arc endpoint is constructed. The supplied
arc data do not assert transversality to the disk boundary. The proved
product collars are in the height direction. The placement definition
uses embeddings extending to the whole plane; no theorem here extends
an arbitrary disk embedding or imposes its orientation. Accordingly this
is not yet the complete object presentation required by #2033.

There is no definition here of general embedded bicolored fillings,
relative isotopy of those fillings, their geometric local-relation
submodule, or a forgetful map from all such fillings to abstract prefoams.
In particular, the subset stacking and reflection identities do not
retain oriented facets, dots or ordered binding data and do not prove
the corresponding foam quotient equations.

The next paper-specific step remains BHPW Proposition 2.9 (584–591) and
Lemma 3.8's cylinder identity (1007–1038) in an actual relative bicolored
presentation. Theorem 2.10 (1040–1067) inserts that cylinder expansion
around an arbitrary filling. The existing abstract radical expansion
cannot replace this step: it proves an equality only after quotienting
by all closing tests. Adding that expansion as a structure field, or
defining the geometric quotient to be the radical, would assume the
comparison requested by the task. Neither is done here.

Consequently cup-basis spanning, its closed-pairing independence,
equality of the local-relation kernel with the radical,
`roundHomEquiv` with the same `FoamCat₀` Homs and
`MatchingModel.homEquiv_comp`, `round_comp`, `round_place`,
`round_reflect`, and transport of associativity, both units and
interchange all remain open. No new theorem about these is asserted
conditionally on a new paper-specific hypothesis. Main.lean and PLAN.md
are unchanged.

## Paper check

No false assertion or new omitted step was established at BHPW 584–591,
597–627, 1007–1038 or 1040–1067. The stopping point is a gap in the
formalization, not a counterexample to the paper. The existing PI-013
qualification remains; no new paper-issue row is warranted. No `sorry`,
axiom, `native_decide` or standard topology admission is added.

## Validation

After the final Lean change, regenerated `ExoticS4/CILint.lean` immediately
before full local `nice -n 10 lake build` (35,787 jobs), which passed,
and again immediately before full local `nice -n 10 lake lint`, which
passed. Both new modules occur in the generated imports. The two source
files have 209 and 245 lines. Kernel checks of sixteen principal
declarations use only `propext`, `Classical.choice` and `Quot.sound`,
without `sorryAx`. Protected-file comparisons, `git diff --check` and
the paper-issue duplicate-ID check passed after merging main. No GitHub
comments were posted. Only this worktree's own build output is removed
when the task ends.
