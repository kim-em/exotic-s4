# Embedded C3 cup and cap generators

Worker `p135-c3-movie-generators`; [PR #2219](https://github.com/kim-em/exotic-s4/pull/2219).
This continues [#2207](https://github.com/kim-em/exotic-s4/pull/2207),
which merged while this branch was under construction. The target is main.
The scope remains the disk-web comparison in steps 1–3 of
[#2122](https://github.com/kim-em/exotic-s4/pull/2122), for #2033.

## Constructed surfaces and markings

`Lib/Movie/FoamCupModel.lean` constructs the whole cup disk. Put

```
D(s) = 1 + smoothTransition(4s - 1) * (4s - 1),
a(s) = 1 / sqrt(D(s)),
C(x) = (a(||x||²) * x, (1 + 3||x||²) / 4).
```

The source is the closed unit disk of the actual planar disk-web plane.
`D(s) >= 1` on the whole real axis. The extension `C` is smooth and has
the global smooth left inverse

```
R(y,t) = sqrt(D((4t - 1) / 3)) * y.
```

Consequently the closed source disk is embedded, including its entire
boundary. When `||x||² >= 1/2`, the spatial radius is exactly `1/2`.
Every section of the surface at heights in `[5/8,1]` is the entire circle
of that radius. Every section below `1/4` is empty. In particular the
empty source and circle target have exact product collars of common
width `1/8`. The height differential is `(3/2) inner(x,-)`, and it
vanishes precisely at the center. No additional critical point is
introduced by the spatial rescaling. The entire spatial image has norm
at most `3/4`, so its side annulus is empty.

`FoamCupReflection.lean` constructs the cap as the actual vertical
reflection of this disk. It proves smooth embedding, exchanged product
ends, compactness, the unique central critical point, and reflection
twice on actual subsets. Its general section/reflection/product-collar
lemmas also retain the endpoints of every collar interval.

`FoamCupBoundary.lean` parametrizes the boundary by the standard complex
circle through the standard oriented isometry to the disk plane. This
is a smooth embedded `EmbeddedBlueTangle 0 1`, and its carrier is
exactly the outgoing/incoming circle of the cup/cap. The source unit
circle maps pointwise to this marking at height one. The elementary
prefoams are the prescribed disk presentation and its abstract reverse;
their blue facet parametrizations cover the entire embedded disks.
Their Euler characteristics are one, their dot counts are zero, and
both degrees are minus one in BHPW (2.18). Additional dots use #2207's
existing operation. No assertion about signed movie functoriality or
local-relation descent is inferred from these boundary parametrizations.

`FoamCupPlacement.lean` applies each actual `DiskPlacement.product` to
the smooth cup extension and reflects it for the cap. Both closed disks
remain embedded, with exactly the placed boundary circle and unchanged
positive product-collar width. Disjoint placed input disks give disjoint
whole cups and caps. The original input-annulus side condition is
preserved on the placed annulus.

`FoamCupOutputCollar.lean` additionally constructs the output-disk side
collar. A planar placement is open and sends interior disk points to
interior points. Compactness of the whole placed disk supplies a radius
`0 <= c < 1`. The positive width `(1-c)/2` therefore gives an empty
output radial annulus at every height. The actual placed circle is
another `EmbeddedBlueTangle 0 1`, and both placed generators satisfy its
`HasRadialSide` condition at the same width. This is a separate argument
from preserving the input-annulus condition; those annuli need not be
the same.

## Remaining route

This is partial progress on the first requested construction. The
existing `MorseModel` saddle traces and port-matching results in
`Lib/Movie/SaddleSeam.lean` have moving lateral ports. They do not yet
supply a complete embedded disk-web saddle with fixed radial endpoints
and the compatible planar sewing. That construction, and the ordered
interval-binding zip/unzip with their source/target markings, remain.
An abstract pair of pants or theta prefoam is not substituted for them.
The present cup/cap are the vertex-free blue-circle generators; no
completion of all bicolored generators is claimed.

Next, construct chronological movies from all generators and their
specified geometric sewings, impose the full BHPW (2.6)–(2.10) local
relations, prove the local cylinder expansion (Lemma 3.8, l.1007–1038),
and use it for cup spanning (Prop 2.9, l.584–591; Thm 2.10,
l.1040–1067). Independence by the closed pairing, kernel equals radical,
`roundHomEquiv` with the same `FoamCat0` coefficient Homs and
`MatchingModel.homEquiv_comp`, and transport of composition, placement,
reflection, associativity, units and interchange remain unproved.
The existing radical expansion cannot replace this local-relation
spanning proof. Comparison with all arbitrary embedded relative foams
would additionally require movie-presentation completeness.

## Validation and paper check

All five new Lean modules elaborate without errors or warnings. Full local
`lake build` passed (36,017 jobs), and full local `lake lint` passed after
regenerating `ExoticS4/CILint.lean` immediately before each command. All
120 named new declarations were checked using `#print axioms`: only
`propext`, `Classical.choice` and `Quot.sound` occur; there is no `sorryAx`. Main.lean, PLAN.md and dependency pins are unchanged. No new
`sorry`, axiom, cited statement, admission, structure field or geometric
existence hypothesis is introduced. Existing C3/C9/Detection sorries and
standard topology admissions remain.

No new discrepancy was found in BHPW l.458–487, 597–627 or 1007–1067.
The missing collared saddle and ordered zip/unzip are formalization
obligations; no new paper-issue row is warranted. Existing PI-013/PI-015
qualifications are unchanged. No GitHub comments were posted.
