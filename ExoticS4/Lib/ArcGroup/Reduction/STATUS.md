# Step A of X Lemma 7.9: acyclic coefficients

This directory is arcA's step-A work for ledger III.10 (X lines 4830–4913).
It does not prove step A or Lemma 7.9. Step B remains in `../Unipotent/` (arcB,
PR #95); step C is already proved in `../RelativeVanishing.lean`.

## Proved

* `Hochschild.lean`: `hochschildIso` identifies the actual
  `Comodule.Cohomology.cochainComplex` used by `rationalCohomology` with
  Tau Ceti's cosimplicial `Comodule.hochschildComplex`. It is an isomorphism
  of complexes, obtained by recursive tensor equivalences commuting with every
  coface and with the differential (including the `R` versus `ℤ` sign convention).
* `cofreeHomotopyEquiv` transfers the existing explicit cofree contraction:
  the actual Hochschild complex of `N ⊗ H` is homotopy equivalent to `N[0]`.
  Neither flatness nor finite dimension is required.
* `isZero_cohomology_of_retract`: vanishing in any degree passes to retracts
  of coefficient comodules, through the actual induced maps on cohomology.
* `Injective.lean`: `isZero_cohomology_of_injective` proves vanishing in all
  positive degrees for injective coefficients over any commutative ring. The
  coaction embeds an injective comodule into a cofree comodule and splits.
* `Induced.lean`: over a field, corestriction preserves monomorphisms, so
  cotensor induction preserves injective objects.
  `isZero_cohomology_induced_of_injective` gives positive-degree acyclicity
  of the induction of an injective coefficient.

All definitions and proofs are free of sorrys, new axioms and native_decide.
These results concern rational comodule cochains, not abstract group cochains.

## Still required

1. Connect the actual Hochschild cohomology functors (including the existing
   long exact sequence) to derived fixed points by effacement / acyclic-resolution
   comparison. Injective and cofree acyclicity are now available for this complex;
   neither a comparison theorem nor an acyclic-resolution structure is assumed here.
2. Supply the fixed-point identification for cotensor induction and prove Shapiro
   when induction is exact. For general coalgebra maps induction is only known
   to be left exact; its adjunction alone does not prove Shapiro.
3. For a linearly reductive subgroup, prove every coefficient comodule injective,
   or otherwise establish acyclicity of all induced coefficients. The present
   theorem has an explicit `[Injective M]` hypothesis and does not discharge it
   using reductivity.
4. Construct the semidirect-product homogeneous resolution
   `O(K₁)^{⊗(n+1)}` in arc-group comodules, its augmentation and exactness,
   identify its fixed complex with `(O(K₁)^{⊗•})^G`, and apply comparison.
   No `K₁` Hopf algebra, conjugation coaction or comparison map is defined here.

The next target is the resolution comparison in item 1, not another definition
of rational cohomology. Characteristic zero is sufficient for the intended
arc-group application; the library results in this increment hold more generally.
No error in the paper was established. In particular X lines 4892–4901 require
weightwise stabilization, which these coefficient-acyclicity results do not replace.
