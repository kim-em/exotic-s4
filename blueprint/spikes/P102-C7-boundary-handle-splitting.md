# C7 boundary-handle splitting

Worker `p102-c7-boundary-handle-splitting`, based on
[#2145](https://github.com/kim-em/exotic-s4/pull/2145), `017968eb0`.

This work continues step 1 of the exterior-first construction at X
1445–1451, 3421–3425 and 3532–3541. The intended conclusions are the
exterior identification, attachment to selected surface disks, the complete
bar splitting and its disk systems, and the Section 6.4 decomposition.
**Step 1 remains incomplete.** The independent pants and step-5 work is excluded.

Only the surface embedding and ambient co-core neighborhoods need
smoothness. Complete-compression maps and the original rectangular feet
may remain topological. The relative Heegaard existence theorem from #2130
is retained unchanged. No new cited statement or admission is authorized.

The baseline full local `nice -n 10 lake build` and `nice -n 10 lake lint`
passed, regenerating CILint immediately before each. The PR stays draft
with auto-merge disabled; its base is #2145.


## Proved disk selection

[`RelativeHeegaardDisks.lean`](../../ExoticS4/Paper/Manifold/RelativeHeegaardDisks.lean)
proves that the exterior splitting surface has a point outside the union
of all closed negative co-core neighborhoods. This assertion was not
established in #2145. More generally it holds for either disk system in
any `RelativeHeegaardDiskSystem` in a Hausdorff ambient manifold.

If the neighborhoods covered the surface, their finite, closed, pairwise
disjoint intersections with the connected surface would force the whole
surface into a single neighborhood. Its intersection with the surface is
its full lateral annulus. The inverse ambient coordinates give a continuous
real normal coordinate on the whole surface, taking values `-1` and `1`.
Its zero set is precisely the central disk-boundary circle. The complement
of that circle is connected by the existing `nonseparating` field,
contradicting the intermediate value theorem. No classification of surfaces
or smoothing result is used.

[`RelativeHeegaardAttachmentDisks.lean`](../../ExoticS4/Paper/Manifold/RelativeHeegaardAttachmentDisks.lean)
chooses original smooth surface coordinates whose closed radius-four disk
avoids the old neighborhoods. Two translated unit disks at centers `-2`
and `2` give disjoint closed embedded surface disks. Their partial
diffeomorphisms extend beyond the entire closed disks and are smooth in
both directions. Composing with the original surface inclusion gives
smooth ambient maps with injective differential, proved by the chain rule.
No smooth atlas is changed.

Restricting #2145's `uncutSurfaceProduct` to these disks gives two disjoint
closed embedded `D² × I` products in the actual exterior. Their upper
faces are the selected smooth surface disks pointwise. Their lower faces
are disjoint closed embedded disks on the original exterior boundary.
The complete products avoid every old closed negative co-core neighborhood,
stay in the negative compression body, meet the positive handlebody exactly
at time one, and meet the original boundary exactly at time zero. The
products and the lower disks are topological, as permitted by the consumer
audit; no smoothness is asserted for them.

## Remaining construction

The selected lower disks are not identified with the original rectangular
feet or their round subdisks. Their existence does not give a map from the
actual additional handle to the selected surface disks. The unchanged
original exterior is a proper constituent of the actual cut complement:
the latter also contains the retained pants product. Neither the original
inclusion nor the new products supply a homeomorphism of that enlargement
with the chosen exterior. The next construction must absorb the retained
pants product into an exterior boundary collar, carry its two attaching
disks to the selected boundary disks, and retain smooth coordinates where
the tube joins the original surface.

Consequently no full genus-`h+1` `BarHeegaardSplitting`, complete positive
system of `h+1` disks, or complete negative system of `h-1` disks is
constructed. The Section 6.4 `∂H → Σ → Σ_K` decomposition and the
interchange with the cut at `∂E(K)` at X 3532–3541 remain unproved. The
#2045 consumer cannot yet be replaced by a full exterior-first constructor.
The two actual surgery ribbons, pants, and step 5 remain separate.

No new mathematical hypothesis, structure field, cited statement, `sorry`,
`axiom`, or `native_decide` is added. The new constructions do not invoke
Heegaard existence. The inherited relative Heegaard existence admission
and Detection's joint-existence `sorry` remain. `External/DiffTopKnotBar.lean`
has exactly the same SHA-256 as #2130, including the orientation argument
of `exists_relativeHeegaardSplitting`. `Main.lean` and `PLAN.md` are unchanged.

## Paper check

No false assertion or new paper gap has been established at X 1445–1451,
3421–3425 or 3532–3541. The nonempty uncut surface and disjoint disk
selection now check out. The remaining exterior identification and
attachment are unfinished formal constructions, not counterexamples to
those passages. PI-040 retains the separate framed surgery-ribbon issue
at X 976–978 and 1445–1455; this work does not resolve it.


## Validation

After the last Lean edit, `python3 scripts/generate-lint-imports.py` ran
immediately before the final full local `nice -n 10 lake build` (34,929
jobs), which passed without warnings, and again immediately before the
final full local `nice -n 10 lake lint`, which passed for `ExoticS4.CILint`.
Both new modules occur in the generated imports. A kernel axiom audit of
all 27 new public definitions and theorems reports only `propext`,
`Classical.choice`, and `Quot.sound`, with no `sorryAx`. Focused elaboration,
`git diff --check`, note links, unique paper-issue IDs, and the protected-file
comparisons passed. The two Lean files have 105 and 262 lines. Their names
were checked against main and the fetched open C7 branches before creation.

Shared packages only; one Lake process at a time within disk, available
memory, and load limits. The Lean skill was read from
`/home/kim/.claude/skills/lean/SKILL.md`. No dependency or upstream Lean/Lake
change. Worktree build output is removed after the final push. The draft
[#2148](https://github.com/kim-em/exotic-s4/pull/2148) has auto-merge disabled.
