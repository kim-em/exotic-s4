# Invariant kernel cochains and jet stabilization for X Lemma 7.9

This directory proves the characteristic-zero part of X Lemma 7.9
(lines 4830–4913, ledger III.10). Weightwise stabilization connects the
finite tangent comparison to Step C in `../RelativeVanishing.lean`.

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

* `KernelCochains.lean`: proves `termShearEquiv_comp_differential`, showing
  that `CoordinateShear.termShearEquiv` intertwines `Amitsur.differential A k n`
  with `Standard.augLinear k A k (n + 1)` on the nose. Deduces `D`-equivariance
  of `Comodule.Cohomology.d k (SplitKernel.kernel f) k n` under conjugation,
  assembling `kernelCochainComplex` (`arcKernelCochainComplex`, whose underlying
  `ModuleCat k` complex is isomorphic to `Comodule.Cohomology.cochainComplex` of
  `arcKernelHopfAlgebra k H` via `forgetArcKernelCochainComplexIso`), and proves
  the cochain-complex isomorphism `fixedHomogeneousIso` (`arcFixedHomogeneousIso`)
  identifying the arc-group-fixed homogeneous complex (including its differential)
  with the constant-group-fixed subcomplex `(O(K₁)^{⊗•})^G`. Composing with
  `arcFixedHochschildComparison` yields Step A: `arcStepAHomotopyEquiv`,
  `arcStepA_quasiIso`, and `arcStepACohomologyIso` for any linearly reductive
  constant group `Spec H`, plus `[CharZero k]` specializations
  `sl2ArcStepAHomotopyEquiv` / `sl2ArcStepACohomologyIso` and
  `pgl2ArcStepAHomotopyEquiv` / `pgl2ArcStepACohomologyIso`.

All definitions and proofs are free of sorrys, new axioms and native_decide.
These results concern rational comodules, not abstract group cochains.

## Fixed-weight passage

`JetPullback.lean` constructs injective, compatible coordinate pullbacks from
`K₁/K_{N+1}` for a formally smooth group. `KernelRotation.lean` realizes the
weights using the pullback by `u ↦ 2u`. `JetWeights.lean` proves that weight
`w` in each Hochschild term is in the image of every cutoff `N ≥ w`, and that
the finite stages exhaust the terms. Rotation preserves the Step A conjugation
invariants by `RotationInvariants.lean`. The Reynolds retraction then gives
finite weight support on invariants.

`JetWeightComparison.lean` identifies the finite and arc weight complexes
by `fixedJetWeightIso`, and proves that successive truncation pullbacks are
isomorphisms past the same bound. `jetWeightRelativeIso` supplies the analogous
relative CE identification. The conditional theorem
`cohomologyOfRankTwoArcs_of_finiteJetWeightComparison` applies the Step A
isomorphisms and the Step C vanishing in each weight, and then takes the
direct sum. Its Step B hypothesis compares the two specified finite weight
complexes for each rank-two group. The finite Hopf-to-tangent comparisons
in #334 and #384, the positive-current identification in #397, and the
equivariance and weight calculations below establish those hypotheses.

## Relative cochains of finite current jets

`SplitRelativeCochains.lean` identifies relative cochains of a split Lie
quotient with invariant CE cochains of the complementary ideal. Restriction
and extension along the projection are mutually inverse chain maps.
`CurrentRelativeCochains.lean` gives the constant splitting of
`CurrentJet k (N + 1)`, so the invariant ideal in the generic result is the
`PositiveCurrentJet k N` of the tangent comparison. It proves that testing
relativity after pullback to polynomial currents, as in
`jetWeightRelativeCochains`, is exactly finite relative invariance plus
the designated weight.

## Natural finite comparison

`AmitsurToDeRham.lean` constructs the explicit cochain map
`a₀ ⊗ ⋯ ⊗ aₙ ↦ a₀ da₁ ⋯ daₙ` from the homogeneous resolution to the de Rham
resolution. It lifts the scalar augmentation and commutes with the diagonal
coaction whenever that coaction extends to forms and commutes with the exterior
differential. `RegularShear.lean` computes the regular homogeneous resolution
in cofree coordinates.

`FiniteDeRhamComparison.lean` proves that the resulting map
`hochschildToTangentCE` to the genuine tangent complex is a quasi-isomorphism
for finite polynomial coordinate Hopf algebras in characteristic zero.
`ComparisonNaturality.lean` proves strict naturality for arbitrary Hopf
pullbacks in all degrees. In particular it intertwines loop rotation and
conjugation by field-valued constant points when those are expressed as Hopf
endomorphisms.

## Finite rotation

`FiniteRotation.lean` constructs the genuine Hopf rotation of the finite
congruence kernels for an arbitrary constant group. It commutes with arc
truncation. For a formally smooth group, the finite Hochschild cochain of a
fixed-weight jet cochain has the stated eigenvalue for this rotation.
`FiniteRotationTangent.lean` identifies the induced tangent map with parameter
substitution in the coefficient-valued Lie model. It also computes the weight of
the basis modes in the truncated current matrix model.
`RotationComparison.lean` sends this eigenvalue across the actual all-degree
comparison to the tangent CE complex.

## Retraction to a finite invariant weight

`JetWeightRetraction.lean` pulls finite cochains back to the arc kernel, applies
the Reynolds projection, selects the rotation weight, and descends through
`fixedJetWeightIso`. The resulting map retracts the inclusion of finite
invariant weight cochains whenever `w ≤ N`. Once the finite absolute comparison
restricts to the relative weight complex, its quasi-isomorphism and Step C
give positive-degree vanishing through this retraction. The degree-zero
comparison is a separate input to `quasiIso_finiteJetWeight_of_comparison`.

## Finite relative comparison and assembly

`CurrentRotation.lean` and `PGLCurrentRotation.lean` compute rotation on the
actual positive-current modes. `EtaleRotation.lean` proves compatibility with
the finite central isogeny. `RelativeCurrentWeight.lean` extends invariant
positive cochains into the finite relative weight complex.
`FiniteRelativeComparison.lean` gives the restricted cochain map and its
commutative square with the absolute comparison.
`ArcComparisonDegreeZero.lean` compares the scalar cohomology in weight zero
and proves the other weights have zero degree-zero cohomology.

`RankTwoRelativeComparison.lean` applies the finite retraction in positive
degrees. `RankTwoArcCohomology.lean` uses the constant Lie invariance of the
comparison for both groups and proves the characteristic-zero case of
Lemma 7.9.

## Scope

The paper uses the lattice and loop-group argument at X lines 4833–4909.
The algebraic route above checks the fixed-weight cutoff and direct sum
at X lines 4898–4909. No error in those lines was established. Positive
characteristic is outside the scope of this route.
