# C3 rounded Hom comparison: disk-facet expansion

Worker `p82-c3-round-hom-equiv`, branched from main `63ca549ef` and
updated to include main `c9fe06c96` (#2121);
[PR #2125](https://github.com/kim-em/exotic-s4/pull/2125).
This is partial progress on step 1 of the coefficient-comparison route in
[#2122](https://github.com/kim-em/exotic-s4/pull/2122), for
[#2033](https://github.com/kim-em/exotic-s4/pull/2033).
It does not continue the raw open-prefoam associator construction.

## Proved

[`WebStateExpansion.lean`](../../ExoticS4/Lib/Gl2/Blanchet/WebStateExpansion.lean)
constructs the formal disk expansion of each compatible abstract prefoam.
The disk replacement retains its oriented interval matching and ordered
blue corners, has no internal circular bindings, and has a separate disk
for each cut-boundary circle, with zero or one dot on each blue disk.
Its coefficients are the existing independent `boundaryState`: they
retain all original facet genera, dots and ordered binding contractions.
There is no genus-zero restriction on the original filling or closing test.

`webClosurePairing_boundaryDiskMap` and its right-argument counterpart
identify closure of a formal disk combination with the independent
boundary pairing. Consequently the disk expansion preserves the actual
closed evaluation in either argument. This uses
`closedWebComposite_eval_boundaryStatePairing` from main, without symmetry
of the pairing, any partial-composition descent or an open associator.

`webState_boundaryDiskExpansion`, `webState_eq_sum_boundaryDisks` and
`mkQ_comp_diskExpansion` identify the original universal state with its
explicit disk expansion. `span_boundaryDisks` proves that these disk states
span the entire existing universal state space. Finally,
`webStateSpace_mk_eq_zero_iff_boundaryDisks` and
`webStateSpace_mk_eq_iff_boundaryDisks` reduce vanishing and equality to
closures with the disk replacements only. The tested combinations still
contain arbitrary original prefoams. The disk replacements vary with the
interval matching and ordered corner incidence; a single independent cup
basis indexed by the blue loops is not asserted.

## Exact remaining construction

No `roundHomEquiv`, `round_comp`, `round_place`, `round_reflect`,
`quotient_assoc`, `quotient_unit` or `quotient_interchange` is declared.
The geometric local-relation quotient `HomQ` in the audit is proposed
notation, not an existing Lean definition. The existing `WebPrefoam`
records abstract incidence and surface types, and its `WebStateSpace`
is defined using the left evaluation radical. It neither records an
embedding in the thickened disk nor imposes the embedded local relations.
The current disk expansion does not change these definitions.

The next construction in step 1 is an embedded disk-web foam presentation,
with local relation insertions and relative isotopies, together with the
rounding map (BHPW (2.19), 616–620). One must then construct the actual
red-over-blue cups and reflected dual caps, prove their pairing and
resolution of the identity, and show that the resulting kernel is exactly
the local-relation submodule. In particular, independence in the universal
quotient would not prove that kernel equality. This PR does not define
local relations to be all combinations with zero evaluation.

BHPW 962–988 constructs `Iω` and uses Proposition 2.9 to compare it with
blue cylinders; 1007–1038 proves the cup/cap equations (3.3)–(3.4), and
1040–1067 proves the basis theorem and grading. The new abstract cut-facet
disks are not these embedded cups. The missing embedded reduction is a
paper-specific construction, so no external differential-topology
admission is introduced in its place.

After that construction, the basis must be identified with the same
`FoamCat₀` coefficient Homs, with the `#Σb/2` grading shift. The existing
`MatchingModel.homEquiv_comp` compares coefficient matching models, and
does not supply the geometric comparison. Composition, the required
planar placements and reflection must then be compared under that map
before using its injectivity for the quotient laws in steps 2–3. Arbitrary
marked open-prefoam associativity remains unnecessary for this route.

## Paper check

BHPW Theorem 2.10 (594–595) concerns the embedded quotient, not the abstract
universal state space. Its proof uses the cup/cap equations above.
The rounding statement (616–620) is an isomorphism of graded modules;
composition compatibility is an additional obligation. Reflection is
contravariant at 621–627. Theorem 2.13 (757–779) first proves that local
relations lie in the evaluation kernel and then proves the converse by
Proposition 2.9 and neck cutting. Both inclusions are required; the
universal construction alone supplies neither embedded reduction.
At 774 the paper explicitly leaves (2.10) as an exercise; the closed
signed evaluation results #2082/#2090 are compatible with that calculation.

No false paper statement or new unjustified paper step was found in
these passages. Missing Lean constructions are not a new paper issue.
The existing qualifications PI-013 and PI-015 are unchanged. No new
sorry, axiom, native_decide, structure obligation or unused hypothesis
is added. C3, C9 and Detection's existing admissions are unchanged;
Main.lean and PLAN.md are unchanged.

## Validation

Final full local `nice -n 10 lake build` passed (35,617 jobs), without
warnings. Final full local `nice -n 10 lake lint` passed for the complete
`ExoticS4.CILint` environment. `scripts/generate-lint-imports.py` ran
immediately before each command and includes the new module. Kernel
checks of all 16 new named declarations report only `propext`,
`Classical.choice` and `Quot.sound`, with no `sorryAx`. `git diff --check`,
relative note links and uniqueness of active paper-issue IDs passed.
The Lean module has 219 lines. Prepared shared packages only, one Lake
process at a time, prescribed disk, memory and load limits.
