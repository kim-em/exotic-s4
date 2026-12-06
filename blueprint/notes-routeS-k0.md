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

These deliveries add no sorry, axiom declaration, or native_decide. The checked
axiom dependencies are only propext, Classical.choice, and Quot.sound. Existing
scaffolding elsewhere in the project is unchanged; no gluing theory or full Bim
bicategory is claimed.

## Remaining K.0 work

1. Naturality of the associator in strict maps of its three input bimodules.
   The useful computation API is `BarReassociate.assocV_gen`, `assocV_incl`,
   `assocPair`, and `assocInsert`. The explicit inverse-direction comparison
   acts by insertion and is preferable to unfolding the chosen linear inverse.
2. Pentagon and triangle coherence in the intended homotopy/derived 2-morphism
   model. The unit augmentations kill positive string lengths, so the triangle
   must not simply be asserted as equality of the two raw chain maps: the two
   paths collapse different bar directions. A homotopy or derived comparison
   is needed. F explicitly works homotopy-coherently (lines 299–311); this is
   a model-construction obligation, not a paper discrepancy.
3. Transformation towers for arbitrary dg functors/bimodules, including the
   appropriate composition operations. `NatTrans.lean` still assumes a linear
   source (`DGCat.IsLinear`); the general dg case has not been implemented.
   The existing `Coeff.d_l` and `Coeff.d_r` fields require the differential to
   commute with the actions. General dg arrows contribute source-differential
   terms and Koszul signs, so removing the IsLinear hypothesis from the current
   factory is not a valid extension. The requested general tower needs a new
   graded-string mapping-cochain model; the triangle law remains to be proved
   in the intended homotopy/derived 2-morphism model.
   `TowerCohomology.lean` already supplies completed-tower cohomology. Products
   over strings must be retained; replacing the tower by a direct-sum GComplex
   would change the construction (blueprint-F Section 5.8).

No new discrepancy was found in F lines 214–216, 299–311, or 606–690. K.0 is
incomplete. Route S is continuing associator naturality and coherence.
