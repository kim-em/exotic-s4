# C7 exterior-first splitting continuation

Worker `p113-c7-exterior-first-resume`, based on
[#2148](https://github.com/kim-em/exotic-s4/pull/2148), `9d77b7e90f`.
Draft [#2163](https://github.com/kim-em/exotic-s4/pull/2163), auto-merge off.
**The requested complete exterior-first splitting remains unconstructed.**
The independent planar-pants work is excluded.

## Proved compact complement presentation

The compact bar is the actual annulus pushout in
[`MarkedAnnulusAttachment.lean`](../../ExoticS4/Paper/Manifold/MarkedAnnulusAttachment.lean),
with the atlas in
[`SatelliteBarAtlas.lean`](../../ExoticS4/Paper/Manifold/SatelliteBarAtlas.lean).
The new modules retain that definition, its topology and its atlas.

[`SatelliteRetainedPants.lean`](../../ExoticS4/Paper/Manifold/SatelliteRetainedPants.lean)
defines the closed planar region

`R = {z : Pants | not (|Im z| < 1/8 and 0 < Re z < 1)}`.

It proves compactness and an explicit homeomorphism from the retained
subset of `Pants × I` onto `R × I`. The outer cuff survives the cut. Its
annulus inclusion `retainedAnnulus` keeps the original circle and height
parameters. Each `retainedFoot i` keeps the arc and height parameters of
the original rectangular handle foot. The retained product embeds as a
closed constituent of the actual cut complement. Its union with the
original exterior is the entire complement, and their intersection
identifies precisely corresponding points of the original meridional
annulus.

[`SatelliteBoundaryHandleComplement.lean`](../../ExoticS4/Paper/Manifold/SatelliteBoundaryHandleComplement.lean)
uses that proved closed cover to establish `complementSquare` and the
homeomorphism

`complementAttachmentHomeomorph : ((R × I) ∪_(Circle × I) Exterior p hp)
  ≃ₜ cutComplement p hp`.

The displayed union denotes the topological pushout, using the original
outer and meridional annuli. The homeomorphism agrees with both original
inclusions. In both directions it identifies each parametrized foot with
the original `feetInComplement`. These are proved coordinate equations;
no comparison, existence or smoothness hypothesis is added. The target
has its actual subspace topology, rather than a new abstract topology.

This improves the previous set-theoretic description of the complement:
it isolates a fixed planar region and proves the full pushout topology,
with explicit foot coordinates. It does **not** identify the resulting
pushout with `Exterior p hp`.

## Exact stopping point

The first unresolved construction is a parametrization of this concrete
`R` by a closed annulus that identifies its outer boundary with the
original `outerCuff`, followed by absorption of the resulting retained
product into an exterior boundary collar. The two supplied collar
constructions do not give this parametrization: `exists_negativeCollar`
concerns the original exterior, and `uncutSurfaceProduct` concerns the
cut-open negative side of its splitting. Neither maps the retained planar
region into the exterior collar. The proved pushout presentation cannot
replace the required collar absorption by the original exterior inclusion.

After that absorption, one still has to transport the two actual feet to
#2148's selected lower disks, form the surface tube with smooth junctions
to the original splitting surface, and supply complete systems of `h+1`
positive and `h-1` negative disks. The complete-compression homeomorphisms
may be topological; the surface embedding and ambient co-core
neighborhoods must be smooth in the existing atlas.

No genus-`h+1` `BarHeegaardSplitting` is constructed. Preservation of the
actual exterior surface `Sigma_K` through stabilization and the two
Section 6.4 decompositions at X 3421–3425 and 3532–3541 remain unproved.
The same-splitting requirement from
[#2159](https://github.com/kim-em/exotic-s4/pull/2159) is retained. In
particular, no whole-bar existence shortcut or replacement for #2045's
consumer is supplied. The adapter to
`ReducedDetectionPin.nonempty_of_initialSplittings_and_planarPants` in
[#2149](https://github.com/kim-em/exotic-s4/pull/2149) remains open.

## Assumptions and paper check

No new `sorry`, axiom, `native_decide`, cited statement, structure field
or mathematical hypothesis is introduced. The new declarations do not
invoke Heegaard existence. The inherited relative Heegaard existence
admission and Detection's joint-existence admission remain.
`External/DiffTopKnotBar.lean`, including all of
`exists_relativeHeegaardSplitting`, is unchanged from
[#2130](https://github.com/kim-em/exotic-s4/pull/2130).
`Main.lean`, `PLAN.md` and all existing Lean modules are unchanged.

No false assertion or new paper gap is established at X 1445–1451,
1456–1461, 3421–3425 or 3532–3541. The missing constructions are
formalization obligations. The independent framed satellite-ribbon
qualification at X 976–978 and 1445–1455, already recorded in PI-040,
remains open; this PR does not alter the paper-issues ledger.

## Validation

The initial full local `lake build` (34,929 jobs) and `lake lint` passed,
regenerating CILint immediately before each. After the final Lean edit, CILint was regenerated immediately before the
full local `nice -n 10 lake build` (34,933 jobs), which passed, and again
immediately before full local `nice -n 10 lake lint`, which passed for
`ExoticS4.CILint`. Both modules occur in the generated imports. All 25 new
named public definitions, abbreviations and theorems have exactly
`propext`, `Classical.choice` and `Quot.sound` as kernel axioms, with no
`sorryAx`. Focused elaboration, protected-file comparisons against #2148
and #2130, unique paper-issue IDs, local note links and `git diff --check`
passed. The new modules have 148 and 87 lines.

Candidate filenames were checked against main and all fetched C7
references before creation. Shared packages only, one Lake process at a
time, within disk, available-memory and load limits. No dependency or
upstream Lean/Lake change. The Lean skill was read from
`/home/kim/.claude/skills/lean/SKILL.md`. No GitHub comments.

The worktree's own `.lake/build` is removed after the final push.
