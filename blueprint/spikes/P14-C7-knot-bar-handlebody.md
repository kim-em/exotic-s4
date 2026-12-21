# Initial knot-bar handlebodies and the stabilization obstruction

This is the first consumer of the unapproved relative Heegaard admission in
draft [#2043](https://github.com/kim-em/exotic-s4/pull/2043), pending decision 09.
The consumer [#2045](https://github.com/kim-em/exotic-s4/pull/2045) stays draft,
stacked on #2043, with no auto-merge. The word and basing prerequisite
[#2041](https://github.com/kim-em/exotic-s4/pull/2041) has merged and is included
through main.

## Constructed from the admitted statement

[KnotBarInitialSplitting.lean](../../ExoticS4/Paper/Manifold/KnotBarInitialSplitting.lean)
proves simultaneous initial relative splittings on the two actual marked knot
bars, at genera at least two. Each splitting carries both complete smooth
co-core systems, including their individually nonseparating boundary curves,
as specified by #2043. The positive handlebody is compact: its complete
compression is a compact ball, and reattaching the finitely many closed
co-core neighborhoods recovers the whole positive side. The union of those
neighborhoods is compact and disjoint from the entire original marked boundary.
These last assertions are proved directly from the disk charts, the complete
compression, and the existing boundary exclusion theorem. They do not use
the admission. Only choosing the initial splittings uses its statement.

No positive free basis, inclusion epimorphism, stabilization operation,
pants placement or surgery ribbon is constructed by these results.
In particular these initial splittings cannot yet be substituted for the
fixed-genus splitting in `KnotBarPantsRealization`.

## First missing standard construction

Let M be a compact connected oriented smooth three-manifold with connected
boundary, and M = V union_S W a smooth relative Heegaard splitting with V a
genus-g handlebody and negative boundary of W equal to the whole boundary
of M. Fix a point v in V, a free basis of pi_1(V,v), and finitely many disjoint
smooth annular ribbons already on S. For each n, construct n elementary
stabilizations supported in interior balls avoiding v and the ribbons. The
new splitting has genus g+n and complete disk systems. Its positive group
has a basis x_1,...,x_g,z_1,...,z_n in which the x_i have their original
images in pi_1(M,v) and each z_j maps to one. The positive inclusion is
surjective on fundamental groups. The original ribbons and their surface
framings are unchanged outside the stabilization balls.

The reference for the handle-decomposition and elementary stabilization
constructions is M. Scharlemann, *Heegaard splittings of compact 3-manifolds*,
[Sections 2.3 and 3.1, pp.5 and 8](https://arxiv.org/pdf/math/0007144#page=5).
Section 2.4, pp.6–7 explains the smooth handle description. The preceding
statement spells out the smooth relative specialization and the based
inclusion comparison needed by the caller; the source does not package all
these clauses as one numbered theorem. It is needed, not proved or admitted
here. Per the task instruction, construction stops at this additional
standard fact. Merely having a second splitting at a larger genus would
not supply its relative position or the generator comparison.

## The fixed model and surgery framings

The proved numerical equivalence is

    (exists n, g + n = 27 and 7 <= n) iff g <= 20.

Thus even the missing standard stabilization construction would not identify
the unspecified genus of #2043 with the genus-27 model of #2040/#2041.
One needs an initial genus bound for the actual compact factor, or must
extend the finite three-zone triangulation to larger genus as X 1500–1504
allows. This is a restriction of the present finite implementation, not a
contradiction to the paper's freely enlarged triangulation.

X 976–978 and 1445–1455 require the two actual disjoint framed surgery
ribbons to lie on the same surface with their prescribed surface framings.
The supplied relative splitting has no such ribbons or framing equations.
Compactness and boundary exclusion do not establish that compatibility.
The next paper-specific comparisons would be the planar graph exterior,
the actual positive inclusion, and smooth realization of the free-basis
changes by pants at X 1489–1496 and 1513–1522. Only after these comparisons
can the oriented cuff and basing theorems of #2041 be applied geometrically.

No contradiction to X is established. PI-040 remains open for these relative
geometric comparisons and the fixed-model restriction. PI-042 at X 1595–1618
remains open: none of these results changes a word choice, specialization
test or independence condition. The existing joint construction sorry in
Detection.lean and the unapproved external admission remain. No new sorry
or other admission is added. Main.lean and PLAN.md are unchanged.

## Validation

After the last Lean edit, `python3 scripts/generate-lint-imports.py` was run
immediately before full local `lake build` (34,915 jobs), and again immediately
before full local `lake lint`. Both passed. The kernel axiom check of
`exists_initialKnotBarSplittings` includes `sorryAx`, inherited from the
unapproved #2043 statement. The disk-neighborhood compactness, reattachment,
positive-handlebody compactness, boundary exclusion and genus-budget theorems
use only `propext`, `Classical.choice` and `Quot.sound`.
