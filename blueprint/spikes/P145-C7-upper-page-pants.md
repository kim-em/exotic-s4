# C7 upper-page access paths and smooth pants

Worker `p145-c7-upper-page-pants`, stacked on
[#2235](https://github.com/kim-em/exotic-s4/pull/2235) at
`46292b2c575dbc4a5bf33aca634af6be64413339`. Target upstream main;
keep draft and auto-merge disabled. The prerequisite C7 stack must merge
first. The Heegaard splitting in [#2242](https://github.com/kim-em/exotic-s4/pull/2242)
belongs to p144 and is excluded.

The task is the upper-page access calculation for X 1489–1496, then the
simultaneous smooth cuff annuli and complementary pants with the original
boundary parameters. These are the source inputs of
[#2149](https://github.com/kim-em/exotic-s4/pull/2149); its unconditional
items 6–7 depend on their completion.

**The requested extension in the original Hamiltonian basis is false
for the existing helical cuffs.** The new theorem
`drawingUpperSeedCuff_not_original_cuffWord` proves this for seed edge 16
at every refinement. Consequently this PR remains partial and draft:
it does not construct the source marking, smooth annuli, complementary
pants or unconditional items 6–7 of #2149. No missing conclusion is
assumed. Smoothing these same circles while preserving their free
homotopy classes cannot repair the proved word obstruction.

## Reflection and the entire upper cuffs

[PlanarHandlebodyPageReflection.lean](../../ExoticS4/Paper/Manifold/PlanarHandlebodyPageReflection.lean)
constructs the actual solid homeomorphism `(z,t) ↦ (conj z,t)` from
invariance of its defining function. It identifies the reflected
central region with the original contractible central region. Every
solid point over the upper half-plane lies in the reflected region.
The basepoint is reflected explicitly; it is not silently kept fixed.

[PlanarHandlebodyUpperJunctionWords.lean](../../ExoticS4/Paper/Manifold/PlanarHandlebodyUpperJunctionWords.lean)
constructs the full upper angular and vertical basing motion. Naturality
for the whole circle computes each complete clockwise junction turn.
The upper central tails are reflections of the actual original central
tails. Reflection sends each original positive disk-dual generator to
the inverse upper centrally based clockwise class. Both actual solid
basepoints are retained in this equation.

[PlanarHandlebodyUpperCuffWords.lean](../../ExoticS4/Paper/Manifold/PlanarHandlebodyUpperCuffWords.lean)
retains the entire actual upper-page cap arcs inside that reflected
contractible region. Choosing the left tail to include the reverse cap
arc gives compatible central tails. Their actual nonreference access
loop is nullhomotopic: `drawingUpperAccessLoop_class` proves `c=1` in
this reflected convention. The complete four-segment cuff and its
standard whole-circle traversal have the original ordered endpoint
difference in the explicitly constructed `upperHamiltonianFreeBasis`.
Original edge incidence gives `Pants.cuffWord` up to inversion. This
holds for every upper cuff, including face zero, whose outer-wall turn
is constant. No arc, helix, parametrized circle or embedding is changed.

The upper basis is proved to be a free basis: invert each abstract free
generator and apply the original Hamiltonian basis followed by the
reflection-induced group isomorphism. It differs from the original
Hamiltonian basis. The lower-page theorem in #2235 and this upper-page
theorem therefore do not give one common prescribed marking.

## The exact comparison and obstruction

[PlanarHandlebodyPageBasisComparison.lean](../../ExoticS4/Paper/Manifold/PlanarHandlebodyPageBasisComparison.lean)
retains the complete real gap between each adjacent pair of holes at
height zero. Every point of that gap lies in both central regions.
Original central tails use the reverse lower wall semicircle before
this gap; upper central tails use the upper wall semicircle. Closing
the difference of the two actual basepoint-comparison paths gives the
whole positive disk-dual generator. It is proved nontrivial using the
actual free basis, not a disk intersection count.

Write `M_i` for change of basepoint through the left point of wall `i`,
`x_i` for the original disk-dual class, and `y_i` for the upper centrally
based clockwise wall class. The proved equations are

```text
M_i(y_i) = x_i,
M_i(z) = x_i M_(i+1)(z) x_i⁻¹,
M_i(y_(i+2)) = x_i (x_(i+1) x_(i+2) x_(i+1)⁻¹) x_i⁻¹.
```

Seed edge 16 has its endpoints on the holes centred at nine and fifteen,
with the hole at twelve between them, at every refinement. Let `a,b,d`
denote their original disk-dual generators in that order. Its prescribed
original word is `a d⁻¹` up to inversion. Its actual whole helical cuff,
with the proved upper tail and then the basepoint comparison at the
left wall, has class

```text
a (a (b d b⁻¹) a⁻¹)⁻¹.
```

A homomorphism from the actual solid group to `S₃`, constructed using
its proved original free basis, sends `a,d` to `(0 1)` and `b` to `(1 2)`.
The prescribed word maps to the identity; the actual cuff maps to
`(1 2)(0 1)(1 2)(0 1)`, a nonidentity permutation. The finite permutation
calculation uses kernel-checked `decide`. An explicit change of actual
solid tail compares this calculation with P136's original whole-circle
basing. This proves that the original cuff class is not conjugate to
the prescribed word or its inverse, for every genus `27+n`.

The remaining construction must repair the full source marking and
prove all words in one common basis. This result does not rule out
some other common basis or a different cuff construction. A separate
basis for each page does not discharge #2149. Smooth simultaneous
annuli and complementary pants still require their exact parameters,
coverage and original triangle incidence; none is replaced by an
existence hypothesis. The Heegaard splitting remains p144's work.

## Validation and paper check

Baseline full local `nice -n 10 lake build` (35,527 jobs) and
`nice -n 10 lake lint` passed, with `ExoticS4/CILint.lean` regenerated
immediately before each command. The final four Lean modules have 87,
231, 346 and 284 lines. All focused elaborations pass. After the final Lean edit, the full local
`nice -n 10 lake build` passed (35,535 jobs) and full local
`nice -n 10 lake lint` passed for `ExoticS4.CILint`, with no warnings.
`python3 scripts/generate-lint-imports.py` ran immediately before each
command, and all four new modules occur in the generated imports.

All 69 new public named declarations were checked with `#print axioms`:
only `propext`, `Classical.choice` and `Quot.sound`, with no `sorryAx` or
custom axiom. `git diff --check`, local report links, unique paper-issue
IDs and protected-file byte comparisons passed. Filenames were checked
against main and available open-PR heads before creation, and again
against main `67d6e95f527f55821f9703b54b1c7e0378269abc`.
Shared prepared packages only; all Lake processes were sequential,
within the disk, available-memory and load limits. No dependency was
compiled from source. The worktree's own build output is removed after
the final push.

No new admission, sorry, axiom, `native_decide`, cited statement,
structure field, source-existence hypothesis or dependency change.
`Main.lean`, `PLAN.md` and the whole `External/DiffTopKnotBar.lean` are
unchanged from #2235. Existing project admissions remain.

No false assertion in X 1489–1496 or 1512–1522 is established. The paper
uses face crossings in the exterior of a planar trivalent graph. It does
not assert that the current two-page semicircles with the same helical
wall turns realize these words in the original planar disk-dual basis.
PI-040 is updated with this proved implementation obstruction and the
remaining full source marking; no new paper error is asserted.
