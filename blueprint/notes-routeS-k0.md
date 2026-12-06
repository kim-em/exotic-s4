# Route S K.0: delivered comparisons and remaining coherence

The bar convention is the unnormalized direct sum with homological shift `-s`
in string length `s` (F lines 214–216; X lines 253–258). The coefficient ring is
an arbitrary commutative ring; arrows may have arbitrary homological and quantum
degrees. K.9 remains owned by codex-k9-* and is outside this work.

## Delivered

- [#185: natural left unit](https://github.com/kim-em/exotic-s4/pull/185).
- [#193: natural right unit](https://github.com/kim-em/exotic-s4/pull/193):
  `BarRightUnit.lean` constructs evaluation, its identity section, and the explicit
  contraction `D K + K D = 1 - unit ∘ augmentation`. `rightUnitHom` is natural
  for both exterior actions in every bidegree, natural in strict bimodule maps,
  and objectwise a quasi-isomorphism. Positive bar lengths evaluate to zero.
- [#209: linear Fubini equivalence](https://github.com/kim-em/exotic-s4/pull/209):
  `BarReassociateLinear.lean` constructs `barAssocLinear`, an explicit recursive
  unnesting map, and ordered-string formulas. Both independent bar lengths are
  retained. Injectivity uses the explicit left inverse; surjectivity uses a
  spanning criterion on the exterior strings.
- [#231: dg bar reassociation](https://github.com/kim-em/exotic-s4/pull/231):
  `BarReassociate.lean` proves the full differential law (including both inner
  faces) and both grading laws. `associatorHom` has direction
  `((P.tensor Q).tensor R) → P.tensor (Q.tensor R)`. `associatorInvHom` is its
  inverse as a strict bimodule map. Both exterior naturality laws hold on all
  arrows. `barAssoc` and `barAssocInv` expose the objectwise chain maps.
  `GComplexInverse.lean` supplies graded chain inverses of bijective chain maps.

- [#408: naturality and the pentagon](https://github.com/kim-em/exotic-s4/pull/408):
  both directions are natural strict bimodule maps and satisfy the pentagon.
- [#443: the localized unit triangle](https://github.com/kim-em/exotic-s4/pull/443):
  on four ordered factors with two middle diagonal bimodules, three strict
  comparisons relate the adjacent augmentations. Reassociation preserves the
  exterior augmentations. Cancelling two objectwise quasi-isomorphisms gives
  the triangle with both choices of associator direction, over any commutative
  ring. The unit cone contractions and the right-variable bar cone comparison
  supply the needed quasi-isomorphisms without flatness assumptions.

These deliveries add no sorry, axiom declaration, or native_decide. Existing
scaffolding elsewhere in the project is unchanged.

## Remaining K.0 work

The general transformation tower and its comparison with the localization
remain open. The existing `NatTrans.lean` factory assumes a linear source
(`DGCat.IsLinear`). General dg arrows contribute source-differential terms
and Koszul signs, so its current `Coeff.d_l` and `Coeff.d_r` hypotheses need a
different graded-string cochain construction. `TowerCohomology.lean` supplies
completed-tower cohomology. The model uses products over strings
(blueprint-F Section 5.8). The localized triangle establishes equality of the
two derived maps, and leaves a specific graded bimodule homotopy in the
transformation tower to this remaining construction.

The unit proof found no discrepancy in F lines 214–216, 299–311, or 662–690.
