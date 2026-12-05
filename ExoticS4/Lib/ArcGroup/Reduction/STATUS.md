# Step A of X Lemma 7.9: acyclic coefficients

This directory is arcA's step-A work for ledger III.10 (X lines 4830–4913).
It does not prove step A or Lemma 7.9. Step B remains in `../Unipotent/` (arcB,
PRs #95 and #147); step C is already proved in `../RelativeVanishing.lean`.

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

* `LinearlyReductive.lean`: every embedding into a completely reducible comodule
  has an equivariant retraction; every coefficient comodule over a linearly
  reductive coalgebra is injective. Therefore
  `isZero_cohomology_induced_of_linearlyReductive` proves acyclicity for **all**
  induced coefficients from a linearly reductive coalgebra, without an explicit
  injectivity or finite-dimensionality hypothesis on the coefficient.

* `Homogeneous.lean`: constructs the actual equivariant homogeneous complex
  `A^{⊗(n+1)}` (right-associated, with a final scalar tensor factor), with diagonal
  coaction, alternating unit-insertion differential, and equivariant augmentation
  from the trivial comodule. The input is a comodule algebra's invariant unit;
  multiplicativity is not needed for the construction. For faithfully flat `A`,
  exactness at the augmentation and all positive degrees, monicity of the
  augmentation, and its quasi-isomorphism are proved in `ComoduleCat`, by comparison
  with the existing Amitsur differential. No equivariant contracting homotopy is
  assumed. `injectiveResolution` packages this as a genuine injective resolution
  **if its terms are injective**. `term_injective_of_induced` supplies this once
  an explicit isomorphism to induction from a linearly reductive stabilizer is given.
* `Fixed.lean`: `fixedFunctor` is the additive functor on the actual fixed
  submodules. `fixedResolutionHomotopyEquiv` compares fixed complexes of genuine
  injective resolutions. `Homogeneous.fixedComparison` applies it to the constructed
  homogeneous resolution, conditional only on termwise injectivity.
* `Shapiro.lean`: `inducedFixedEquiv` proves degree-zero Shapiro for the cotensor
  equalizer, by counit evaluation and constant tensors, assuming the coalgebra map
  preserves `1`. Naturality gives `inducedFixedIso` and `inducedFixedComplexIso`.
  If induction preserves homology (the explicit exactness hypothesis),
  `inducedInjectiveResolution` constructs the induced injective resolution and
  `shapiroResolutionHomotopyEquiv` proves Shapiro for fixed complexes of injective
  resolutions. This is **not yet Shapiro for the actual Hochschild complex**.

* `ArcKernel.lean`: Yoneda recovers evaluation at zero and the constant section
  as actual coordinate Hopf morphisms, and proves their splitting identity.
  `arcKernelHopfAlgebra` is the quotient by the scheme-kernel Hopf ideal.
* `SplitKernel.lean`: for any split affine-group map, constructs the algebraic
  right action on its actual kernel, `x · g = s(p(g))⁻¹ x g`, proves its action
  laws and naturality, and packages its universal algebra map as a comodule
  algebra. Restriction to the kernel is ordinary translation (including equality
  of algebra coactions with the Hopf comultiplication); restriction to the section
  is inverse conjugation. No quotient-space representability theorem is assumed.
* `KernelResolution.lean`: instantiates this with the actual arc Hopf algebra.
  The represented points are proved isomorphic to the ordinary first congruence
  subgroup over every test algebra. It defines both the arc-group coaction and
  the constant-group conjugation coaction, including its algebra map.
  `arcKernelComplex` and `arcKernelAugmentation` instantiate the existing
  homogeneous resolution; `arcKernelAugmentation_quasiIso` proves exactness in
  rational arc-group comodules over a field, before taking invariants. This
  result does **not** assert that its terms are injective.

All definitions and proofs are free of sorrys, new axioms and native_decide.
These results concern rational comodules, not abstract group cochains.

## Still required

1. Construct the standard cofree resolution in `ComoduleCat` and identify its
   fixed complex with the **actual** `Comodule.Cohomology.cochainComplex` used by
   `ArcGroup.rationalCohomology`. The comparison of fixed complexes of injective
   resolutions is now available; the missing input is this concrete resolution
   and identification, not another definition of rational cohomology. The two
   Hochschild complexes are already compared by `hochschildIso`.
2. Identify the concrete terms of `arcKernelComplex` as inductions from the
   constant group, then use `term_injective_of_induced` and `fixedComparison`.
   The kernel Hopf algebra, both coactions, invariant unit, and exact augmented
   homogeneous complex are now constructed; termwise injectivity remains open.
3. Identify its actual fixed homogeneous complex with the kernel-invariant
   inhomogeneous cochains `(O(K₁)^{⊗•})^G`, including the differential, to obtain
   step A. The translation/conjugation restrictions above supply the concrete
   action conventions; they do not yet supply the all-degree tensor-coordinate
   change or the resulting isomorphism of complexes.
4. For arbitrary-coefficient Hochschild Shapiro, use item 1 together with
   `shapiroResolutionHomotopyEquiv`, after proving exact induction in the intended
   setting. General cotensor induction is only left exact. For the homogeneous
   route in item 3, injectivity of the induced terms suffices and arbitrary-
   coefficient Shapiro need not be invoked.

The paper itself uses the lattice/loop-group argument at X lines 4833–4909;
this directory implements the alternative characteristic-zero algebraic route
explained in `../STATUS.md`. No error in the paper was established. The weightwise
stabilization at X lines 4892–4901 remains necessary and is not replaced by these
resolution results. No fixed-complex step-A quasi-isomorphism, full Lemma 7.9, or
positive-characteristic cohomology vanishing is claimed. The concrete coactions
work over arbitrary commutative base rings; the augmented exactness is over a field.
