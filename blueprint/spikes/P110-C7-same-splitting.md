# C7 and the Section 6.4 Heegaard surface

Worker `p110-c7-whole-bar-splitting`, based on
[#2149](https://github.com/kim-em/exotic-s4/pull/2149), commit `7bd4fbd1a`.
The initial audit was completed within twenty minutes. Construction stops
at the same-splitting condition in the task. No Lean declaration is changed.

## Answer

The proposed independence of the two splittings is not established. In the
paper's Section 6.4 argument, the marked whole-bar Heegaard surface must
be the surface obtained from the exterior splitting and the boundary
handle, or a comparison transporting the marked sewing to that surface
must be proved. Generic existence for the whole bar does not supply either.
The existing supplied-map interfaces do not remove this proof obligation.

This is not a claim that two arbitrary splittings can never be compared.
It is the absence of the required comparison in the proposed construction.
Consequently the whole-bar substitution is not made, following the task's
explicit stop condition. The exterior-first drafts are untouched.

## The dependence already retained by Lean

1. [Detection.lean](../../ExoticS4/Paper/Detection.lean),
   `ReducedDetectionPin.knotBarMarking`, sets `splitting` and `embeddedPants`
   to the actual splitting and pants of the C7 geometric marking.
   `ReducedDetectionPin.toDetectionPin` retains them in `pin.marking`.
2. [MatchedPin.lean](../../ExoticS4/Paper/MatchedPin.lean), `NarrowMarking`,
   includes `splitting` and pants on `splitting.surface`; these are geometric
   data, not just a list of group words.
3. [SewingWidth.lean](../../ExoticS4/Paper/SewingWidth.lean),
   `InitialPageMarking.chart`, parametrizes the actual C8 cut face by
   `Circle × (pin.marking i).splitting.surface.carrier`. Its `chart_eq`
   identifies this with the actual placed surface in the knot bar, and
   `cuffSlice_eq` identifies the sweep slices with C7's embedded cuffs.
4. [Sewing.lean](../../ExoticS4/Paper/Sewing.lean), `VacuumSewing.pageMarking`
   and `initialSewing`, use these marked cuts. In `Detection.lean`,
   `ReducedDetectionInputs.c8` is indexed by the `DetectionPin` obtained
   from that same `c7`.
5. `ReducedDetectionInputs.toDetectionInputs` preserves this dependence;
   `exists_detectionSetup` still assumes joint existence of those inputs.
   [Main.lean](../../ExoticS4/Main.lean) uses `exists_detectionSetup`.
   The joint-existence admission cannot establish compatibility of two
   independently chosen splittings.

## The dependence needed to construct Section 6.4

X 1445–1451 chooses the splitting by starting with `E(K)` and adding the
boundary handle away from the exterior compression feet. X 1456–1461
then gives the markings on a stabilized splitting. X 3421–3425 explicitly
chooses `Σ_K` before adding that handle and calls the resulting whole-bar
surface `Σ`. X 3431–3433 places the Heegaard denominators `a` on
`A = V(Σ)`.

X 3447–3466 inserts the `Q` cut in the positive cap and composes the
compressions through that same localized `A`. Its two orders have
intermediate surfaces `Σ` and `∂E(K)`. Lemma 6.6 removes the localization
at `a` in the first order. X 3534–3541 then interchanges those same
compressions using disjoint handle feet. This argument requires the
Heegaard cut used in the marked sewing to be the compatible cut. It does
not compare a second, independently chosen marked whole-bar splitting.

[VacuumSewing.vertFromMid](../../ExoticS4/Paper/Sewing.lean) accepts the
chain map that the interchange is intended to construct.
[ExteriorSpanModel](../../ExoticS4/Paper/Sewing/C8SupportAssembly.lean)
accepts the change-of-index functor and coefficient comparisons and defines
its map by bar pushforward.
[knotCapPairOfPlacement](../../ExoticS4/Paper/Sewing/KnotCapExcision.lean)
composes supplied placed kernels at a common splitting-surface evaluation.
None constructs a geometric comparison from C7's arbitrary whole-bar
splitting to a different exterior-compatible splitting. Their abstract
signatures therefore do not justify independence when those inputs are
eventually discharged by the paper's construction.

## Scope and remaining work

The whole-bar theorem approved in decision 09 and
`exists_initialKnotBarSplittings` already feed
`ReducedDetectionPin.nonempty_of_planarPants` in #2149. That conditional
marking theorem is unchanged and remains valid on its stated inputs.
It does not construct C8 for the resulting marking.

No new theorem, admission, cited statement, `sorry`, axiom, structure field
or geometric hypothesis is added. `Main.lean`, `PLAN.md`, `Detection.lean`,
the external admissions and all exterior-first drafts are unchanged.
The planar source-pants work of p108 on #2152 remains independent and is
not edited. It can continue to target the supplied-splitting assembly.
The complete exterior-compatible splitting and its preservation through
stabilization, or a proved comparison transporting the full marked sewing,
remain necessary for the Section 6.4 construction.

Paper check: no false claim or new omission in X is established. The paper
explicitly supplies the compatible choice at 1445–1451 and uses it at
3421–3425, 3431–3466 and 3534–3541. The obstruction is to the proposed
formalization shortcut, not an error in those passages. No paper-issue
entry is added and the existing PI-040 geometry obligation is unchanged.
