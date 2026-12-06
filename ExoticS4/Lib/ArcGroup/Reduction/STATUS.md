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
  an explicit isomorphism to induction from a linearly reductive stabilizer is given,
  and `fixedHochschildComparison` compares its fixed complex with the actual
  trivial-coefficient Hochschild complex.
* `Fixed.lean`: `fixedFunctor` is the additive functor on the actual fixed
  submodules. `fixedResolutionHomotopyEquiv` compares fixed complexes of genuine
  injective resolutions. `Homogeneous.fixedComparison` applies it to the constructed
  homogeneous resolution, conditional only on termwise injectivity.
* `Standard.lean`: constructs the standard cofree injective resolution in
  `ComoduleCat` over a field for an arbitrary rational comodule, proves exactness
  via the counit contracting homotopy, and identifies its fixed complex (including
  the differential) with the actual `Comodule.Cohomology.cochainComplex` via
  `fixedComplexIso`.
* `Shapiro.lean`: `inducedFixedEquiv` proves degree-zero Shapiro for the cotensor
  equalizer, by counit evaluation and constant tensors, assuming the coalgebra map
  preserves `1`. Naturality gives `inducedFixedIso` and `inducedFixedComplexIso`.
  Under exact induction (`PreservesHomology`), `shapiroCochainHomotopyEquiv` and
  `shapiroCohomologyIso` prove Shapiro's lemma for the actual Hochschild complex
  and comodule cohomology. When inducing from a linearly reductive bialgebra,
  `preservesHomology_of_linearlyReductive` proves exactness automatically, giving
  unconditional `shapiroCochainHomotopyEquivOfLinearlyReductive` and
  `shapiroCohomologyIsoOfLinearlyReductive`.

* `ArcKernel.lean`: Yoneda recovers evaluation at zero and the constant section
  as actual coordinate Hopf morphisms, and proves their splitting identity.
  `arcKernelHopfAlgebra` is the quotient by the scheme-kernel Hopf ideal.
* `SplitKernel.lean`: for any split affine-group map, constructs the algebraic
  right action on its actual kernel, `x · g = s(p(g))⁻¹ x g`, proves its action
  laws and naturality, and packages its universal algebra map as a comodule
  algebra. Restriction to the kernel is ordinary translation (including equality
  of algebra coactions with the Hopf comultiplication); restriction to the section
  is inverse conjugation. No quotient-space representability theorem is assumed.
* `CoordinateShear.lean`: constructs the 2-factor right tensor shear
  `rightShearEquiv` (`a ⊗ b ↦ Δ(a) * (1 ⊗ b)`) on any commutative Hopf algebra,
  the signed tensor reversal `revEquiv` from right-associated `Amitsur.cochain`
  to left-associated `Cohomology.cochains`, and the all-degree consecutive-ratio
  shear `shearEquiv` (`termShearEquiv`), together with their equivariance theorems.
* `SplitInduced.lean`: for any split coordinate Hopf morphism `f : D ⟶ B`,
  `s : B ⟶ D` (`f ≫ s = 𝟙 D`), constructs the normalized kernel projection
  `kernelProj`, proves the semidirect factorization `mul_section_kernelProj_comul`,
  and establishes `splitInducedIso : (Corestrict f M) ⊗ A ≅ Ind_s M` via Frobenius
  reciprocity. Combining with equivariance of `rightShearEquiv` yields
  `termShearIso`, `termInducedIso` (identifying every homogeneous term as
  `Ind_s (kernelCochainTerm n)`), and `term_injective_of_linearlyReductive`.
* `KernelResolution.lean`: instantiates this with the actual arc Hopf algebra.
  The represented points are proved isomorphic to the ordinary first congruence
  subgroup over every test algebra. It defines both the arc-group coaction and
  the constant-group conjugation coaction, including its algebra map.
  `arcKernelComplex` and `arcKernelAugmentation` instantiate the homogeneous
  resolution with exactness `arcKernelAugmentation_quasiIso` in rational
  arc-group comodules over a field. `arcKernelTermInducedIso` identifies every
  term as cotensor induction from the constant group; when `H` is linearly
  reductive, `arcKernelTerm_injective` proves termwise injectivity,
  `arcKernelInjectiveResolution` packages `arcKernelComplex` as a genuine
  `InjectiveResolution`, and `arcFixedHochschildComparison` gives a homotopy
  equivalence between the fixed homogeneous arc-kernel complex and the actual
  trivial-coefficient Hochschild complex of the arc group.

All definitions and proofs are free of sorrys, new axioms and native_decide.
These results concern rational comodules, not abstract group cochains.

## Still required

1. Identify the actual fixed homogeneous complex (including the differential)
   under `termInducedIso` and `inducedFixedIso` with the constant-group-invariant
   inhomogeneous Hochschild cochains `(O(K₁)^{⊗•})^G`, and compose with
   `arcFixedHochschildComparison` to obtain the full step-A homotopy equivalence
   and cohomology isomorphism.

The paper itself uses the lattice/loop-group argument at X lines 4833–4909;
this directory implements the alternative characteristic-zero algebraic route
explained in `../STATUS.md`. No error in the paper was established. The weightwise
stabilization at X lines 4892–4901 remains necessary and is not replaced by these
resolution results. No fixed-complex step-A quasi-isomorphism, full Lemma 7.9, or
positive-characteristic cohomology vanishing is claimed. The concrete coactions
work over arbitrary commutative base rings; the augmented exactness is over a field.
