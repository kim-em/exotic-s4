# C3 local relations and cup-basis comparison

Worker `p105-c3-full-relations-basis`, based on main `7d3b8c402`, after
[#2147](https://github.com/kim-em/exotic-s4/pull/2147).
[PR #2151](https://github.com/kim-em/exotic-s4/pull/2151).
This continues steps 1–3 in the
[#2122 route audit](https://github.com/kim-em/exotic-s4/pull/2122).
The independent arc-movie construction of p104 is excluded.
**The requested embedded basis and rounding comparison remain incomplete.**

## Proved

[`WholeWebSymmetry.lean`](../../ExoticS4/Lib/Gl2/Blanchet/WholeWebSymmetry.lean)
constructs the exchange of the two inputs of actual whole-web closure.
The binding bijection retains every original circular and interval binding,
including circles formed only upon closing, and all three ordered facet
attachments. The cut-boundary bijection preserves boundary counts.
The original-facet Euler sum retains its regular-interval correction,
so the genera agree component by component. Original dots are additive.
`closedWebComposite_eval_swap` therefore proves symmetry of the actual
closed evaluation for arbitrary compatible web prefoams, including webs
with vertices. Its linear extension proves `webClosurePairing_flip`,
`webClosurePairing_symmetric` and `webClosingRadical_eq_webRadical`.
No symmetry assumption is introduced.

[`WebLocalRelationInsertion.lean`](../../ExoticS4/Lib/Gl2/Blanchet/WebLocalRelationInsertion.lean)
constructs actual partial sewing on the original free prefoam modules.
`insertLinear_pairing` identifies closure after insertion with the linear
functional of the constructed complementary test. Its independence from
the varied filling is definitional; no extra hypothesis is supplied.
`insertLinear_mem_webRadical` and `insertLinear_mem_radicals` prove
preservation of the evaluation radical and vanishing in both output
arguments. `insertState` descends this insertion to universal states.
The common seam is a full-incidence **closed web**, possibly with vertices;
it is not a selection of proper marked intervals. Only the first filling
is varied; the exterior is fixed.

[`WebSaddleRelations.lean`](../../ExoticS4/Lib/Gl2/Blanchet/WebSaddleRelations.lean)
uses this symmetry to prove both signs of BHPW (2.10) in both evaluation
radicals, and explicitly proves the scalar equations with the arbitrary
test in the first argument. The generated `saddleSurfaceRelations`
submodule contains the old sphere, dot-reduction and neck-cutting
relations and the indicated actual saddle difference. Every element
vanishes in both radicals, including after closed-common-web insertion.
The general insertion theorem also applies to both tube differences and
the `tubeSurfaceRelations` submodule proved in #2147.

[`WebDotMovement.lean`](../../ExoticS4/Lib/Gl2/Blanchet/WebDotMovement.lean)
constructs two blue annuli meeting a red disk along one ordered circular
binding, with two external blue circles. Dots on both annuli are arbitrary.
The red disk state is computed as one, and the four actual blue boundary
indices are enumerated before contraction. Reconstructing the two annular
states in the trace-dual basis gives the actual ordered seam. Its
conjugation identity proves dot movement with its equivariant correction:
adding a dot on either side sums to `h` times the original prefoam.
The literal three-prefoam difference has zero formal disk expansion and
belongs to both radicals, against arbitrary original tests. This remains
true after actual insertion into any exterior along closed common webs.
This is a circular red-membrane instance of (2.8), rather than a proof of
all embedded interval-binding dot-moving insertions.

All results hold over `Coeff R` for every commutative ring `R`, without
division or characteristic assumptions.

## Relations and their consequences

| BHPW relation | Verified scope after this PR |
| --- | --- |
| (2.6), l.489–492: blue spheres with zero/one dot and red sphere | Existing actual abstract sphere-removal families, both radicals. |
| (2.7), l.494–497: blue/red neck cutting | Existing separating and nonseparating facet families, both radicals; genus/dot spanning remains #2139. |
| (2.8), l.500–502: dot reduction and dot movement | Existing arbitrary-facet dot reduction; new circular red-membrane dot movement with arbitrary additional dots, both radicals. The full embedded interval-binding relation is still missing. |
| (2.9), l.504–507: both tube-detachment signs | #2147's actual local circle-boundary relations; the general insertion theorem now puts their closed-common-web insertions in both output radicals. |
| (2.10), l.514: both saddle-detachment signs | Actual local saddle differences in both radicals, plus both-radical closed-common-web insertions. |

Remark 2.7, l.518–523, redraws (2.9) with the same two signs; it does not
introduce an additional generator. Relations (2.13)–(2.14), l.551–559,
are redrawings of (2.9)–(2.10). Relation (2.15), l.563–566, is stated as a
consequence of (2.9) and red sphere removal (2.6). Relations (2.16)–(2.17),
l.568–575, redraw (2.10) and (2.15). These geometric redrawings and their
embedded isotopies have not been formalized here. The dual-dot identities
in Exercise 2.8 use the definition of the dual dot `h-x`; they are not
additional defining generators.

## Exact remaining construction

The available `WebPrefoam` type records cut-surface incidence, genera,
dots and ordered bindings. It has no embedding in the thickened disk,
relative ambient-isotopy classes or embedded compressing disks. None of
the relation submodules above is identified with the full embedded
local-relation kernel. In particular, the interval-binding dot relation
and arbitrary insertions along proper marked intervals are still missing.

To continue step 1 one must construct the embedded quotient or a proved
presentation of it, and compare every embedded local insertion with the
abstract calculation. Then construct the red-over-blue cups and reflected
caps, the web comparison foam `Iω` and its sign, and prove (3.3)–(3.4)
at BHPW l.1007–1038. The spanning argument at l.1040–1067 applies the
identity resolution (3.4) to every filling. Genus/dot reduction alone
leaves multiply bounded facets and arbitrary internal binding incidence.
The existing formal disk expansion in an evaluation-radical quotient is
not an equality modulo embedded local relations or the cup-basis theorem.

Cup-basis spanning and independence, full local kernel = radical,
`HomQ` freeness, the shift `#Σb/2` in (2.19), and `roundHomEquiv` with the
same `FoamCat₀` coefficient Homs remain unproved. Consequently
`round_comp`, `round_place`, `round_reflect`, quotient associativity,
both units and interchange are not claimed. No missing construction
has been replaced by a structure field or an additional hypothesis.

## Paper check and validation

No false paper assertion or new paper gap was found at BHPW l.489–523,
594–595, 616–627 or 1007–1067. The circular dot-moving calculation agrees
with (2.8), including its full equivariant correction. The limitations
above concern an incomplete formal presentation, not a defect in the
paper; no new paper-issue row is warranted.

Main.lean, PLAN.md, dependency pins, the existing C3/C9/Detection sorries
and inherited standard topology admissions are unchanged. No new sorry,
axiom, native_decide, admission or unused mathematical hypothesis is added.
Final full local `nice -n 10 lake build` passed (35,715 jobs), and full
local `nice -n 10 lake lint` passed for `ExoticS4.CILint`, regenerating
CILint immediately before each after the final Lean edit. All four new
modules are included. A kernel audit of all 50 new named definitions and
theorems reports only `propext`, `Classical.choice` and `Quot.sound`, with
no `sorryAx`. The four Lean files have 161, 98, 77 and 305 lines.
`git diff --check` passes; shared packages only, one Lake process at a time
within the disk, available-memory and load limits. The initial full lint
found one simp-normal-form issue, corrected before the final checks.
