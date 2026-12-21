# C7 lower-page cuff words and the remaining access calculation

Worker `p141-c7-access-words`, draft
[#2235](https://github.com/kim-em/exotic-s4/pull/2235), stacked on
[#2220](https://github.com/kim-em/exotic-s4/pull/2220) at
`d0f937e3daff89c4697a3e87f1a426596f832319`.
Target main. Keep draft and auto-merge disabled; the prerequisite stack must
merge first. Bar splitting is p140's independent
[#2231](https://github.com/kim-em/exotic-s4/pull/2231).

**Incomplete.** Every entire lower-page continuous cuff now has its prescribed
original edge word in the checked Hamiltonian basis, up to conjugation and
inversion. Compatible central basing paths give a proved trivial access loop
for these edges. The upper-page access calculation, smooth annuli and
complementary pants remain open. No source input of #2149 is discharged and
items 6–7 remain conditional. No unconditional `ReducedDetectionPin` is claimed.

## What the identical cap projections prove

[PlanarHandlebodyCuffAccess.lean](../../ExoticS4/Paper/Manifold/PlanarHandlebodyCuffAccess.lean)
checks the first requested condition directly. Both #2188/#2204 caps already
carry the complete two-page drawing. For each edge their planar coordinates
agree at every path parameter, including both junctions. There is no
opposite-side discrepancy to repair and no arc or helix is changed.

The full vertical rectangle over that common planar arc is nullhomotopic in
the solid. Inserting the clockwise wall turns gives P136's proved groupoid
formula

```text
[cuff] = [T_i] [p] [T_j]⁻¹ [p]⁻¹,
```

where `p` is the whole lower cap arc. If `q_i`, `q_j` are the disk-dual tails,
the further comparison is the actual access loop `q_j p⁻¹ q_i⁻¹`. Equality of
the top and bottom projections proves the rectangle formula; it does not
compute that comparison with the fixed tails. The original junction tails
use an arbitrary path in `Circle`, whose trace need not stay in the central
region.

The new `drawingHelicalBasedLoop_eq_difference_iff` also records the precise
algebraic requirement with P136's original tail: its class is exactly
`x_i x_j⁻¹` if and only if the actual access class commutes with `x_i`.
Nullity of that access class is a sufficient, stronger statement. No nullity
of P136's original access loops is asserted here.

## Lower-page access loops and whole cuff classes

[PlanarHandlebodyLowerJunctionWords.lean](../../ExoticS4/Paper/Manifold/PlanarHandlebodyLowerJunctionWords.lean)
parametrizes the lower unit semicircle by its real coordinate. It constructs
an angular path from `-1` to any lower junction angle, entirely in the lower
half-plane. Combining this rotation with the actual height motion gives a
whole-circle homotopy from the original left-based clockwise wall circle to
the complete lower junction turn. Its entire trace lies in the original
compact core and hence in the proved contractible central region.

Naturality in the fundamental groupoid retains both copies of this trace
and both original basing tails. The resulting based junction turn is exactly
the positive original `cutDualLoop`. Contractibility proves the same equation
for every central tail to that lower junction. This is a complete loop
calculation, not an inference from a disk intersection count.

[PlanarHandlebodyLowerCuffWords.lean](../../ExoticS4/Paper/Manifold/PlanarHandlebodyLowerCuffWords.lean)
retains each entire lower-page cap arc as a path in that same actual central
region. Choose the right junction's central tail and take the left tail to
be it followed by the reverse lower cap arc. The access loop comparing the
left tail with its central junction tail is an actual loop in the central
region and is proved nullhomotopic: `drawingLowerAccessLoop_class` gives
`c=1` in the actual solid group.

Both complete turns therefore have compatible basings, and the complete
helical cuff has exactly `cutDualLoop i * (cutDualLoop j)⁻¹`. No generator or
connecting path is discarded. The standard circle traversal recovers the
same whole based loop. The Hamiltonian endpoint incidence identifies its
ordered difference with the original `Pants.cuffWord`, allowing inversion.
The inherited reference-edge theorem includes face zero. A further explicit
change-of-tail calculation proves
`drawingHelicalCircle_cuffWord_of_lower` for P136's original circle basing,
up to conjugation and inversion. These results hold at every genus `27+n`.

Only basing paths are newly chosen. The original closed embedded circles,
their simultaneous disjointness, cap parametrizations and helical wall
segments are retained. The new central access loop is not silently identified
with P136's original angularly based loop.

## The first remaining calculation

For every refinement, seed edge 16 has Hamiltonian ranks 3 and 5, so its
upper semicircle has diameter endpoints 9 and 15. The actual planar point
`12+3i` belongs to this full restricted arc but fails `PlanarCore` at the
intermediate hole centred at twelve. All of these claims are proved in
`PlanarHandlebodyCuffAccess`. Thus retaining all upper arcs in the existing
central region is unavailable as an extension of the lower-page proof.

This witness does **not** prove that the actual upper access loop is
nontrivial or that an upper cuff fails the required conjugacy. Its word in
the fixed disk-dual basis remains uncomputed. The next calculation must
retain the intermediate handle passages of the whole upper arc and both
endpoint tails, rather than infer their cancellation from the rectangle
homotopy. No replacement basis automorphism or new geometric existence
hypothesis is supplied.

The first unresolved source requirements therefore remain all upper-page
cuff classes and the simultaneous smooth annuli and complementary pants,
with full complement coverage, original triangle incidence, both annular
sides and exact peripheral parameters. The consumer's smooth embedding
requirements from P136 remain in force. The unchanged decision-12 theorem
transports supplied smooth pants and their classes; it does not construct
these source inputs. No additional cited statement is introduced.

## Landing and paper check

The [P106 landing note](P106-C7-planar-pants.md) now lists exactly 65 C7
source versions beyond main `265700e18088a99c58341645b91d0b277cafe262`:
P136's 62 plus these three modules. Ten roots visit 1,224 project modules.
All 24 bypassed exterior modules and optional `KnotBarSolidSphereComparison`
remain excluded. The inherited older `WebBoundary.lean` is the additional
non-C7 byte difference; retain main's version. This is an import audit,
not an independently built selective cherry-pick or a completed C7 landing.

After the final Lean edit, `python3 scripts/generate-lint-imports.py` ran
immediately before the full local `nice -n 10 lake build` (35,527 jobs),
which passed without warnings. It ran again immediately before the full
local `nice -n 10 lake lint`, which passed for `ExoticS4.CILint`. All three
new modules occur in the generated imports. The kernel audit of all 50 new
public named declarations finds only `propext`, `Classical.choice` and
`Quot.sound`, without `sorryAx` or a custom axiom. Baseline full build and
lint also passed.

The three Lean files have 105, 215 and 310 lines. Protected-file byte
comparisons, local note links, unique paper-issue IDs, the exact 65-file
landing table and excluded-import audit, and `git diff --check` passed.
Filenames were checked against main and available open-PR references before
creation, and again against main `b7782e52f39b1f8c0cd2a378f333f6cf3551ba19`.
Only shared prepared packages were used, within disk, memory and load limits;
no dependency was compiled from source. Resource exception: an exploratory
`#eval` and focused elaboration briefly overlapped; the exploratory process
was terminated. The full build, lint and axiom audit were sequential.
The worktree's own build output is removed after the final push.

Main.lean, PLAN.md, Detection.lean, DetectionPlanarPants.lean,
KnotBarStabilizedModelPants.lean, PlanarHandlebodyFunction.lean and the entire
External/DiffTopKnotBar.lean are unchanged from #2220. No new sorry, axiom,
native_decide, cited statement, admission, source-existence hypothesis,
dependency change or upstream Lean/Lake patch. The inherited standard
topology admissions and Detection's joint-existence admission remain.

No false assertion or newly established paper gap was found at X 1489–1496
or 1512–1522. The unresolved upper access comparison and smooth source pants
remain the existing PI-040 formalization obligation. The distinction between
the rectangle nullhomotopy and the fixed-basis access comparison concerns
this proposed implementation, not a new assertion attributed to X.
