/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ExoticS4.Lib.ArcGroup.Reduction.Fixed
public import TauCeti.Algebra.Coalgebra.Comodule.Cofree.Fixed

/-!
# Fixed vectors of cotensor induction

The degree-zero identification needed for Shapiro in the alternative algebraic
route to X Lemma 7.9 (lines 4830–4913). Evaluation identifies fixed vectors of
induction with fixed vectors of the original comodule. The coalgebra map must
preserve the distinguished unit. Higher-degree Shapiro still requires exact
induction and a comparison with the actual Hochschild complex.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti
open scoped TensorProduct

namespace ExoticS4.ArcGroup.Reduction

universe u

variable {k : Type u} [Field k] {C D : Type u}
  [Ring C] [Bialgebra k C] [Ring D] [Bialgebra k D]
  (f : C →ₗc[k] D) (hf : f 1 = 1)
  (M : Type u) [AddCommGroup M] [Module k M] [Comodule k D M]

attribute [local instance] Comodule.cofree

include hf

/-- A fixed vector remains fixed on corestriction along a unit-preserving map. -/
theorem fixed_corestrict {N : Type u} [AddCommGroup N] [Module k N] [Comodule k C N]
    {x : N} (hx : x ∈ Comodule.fixedSubcomodule k C N) :
    let _ := Comodule.Corestrict (M := N) f
    x ∈ Comodule.fixedSubcomodule k D N := by
  let _ := Comodule.Corestrict (M := N) f
  rw [Comodule.mem_fixedSubcomodule, Comodule.corestrict_coact_apply,
    Comodule.mem_fixedSubcomodule.mp hx, TensorProduct.map_tmul, LinearMap.id_apply]
  exact congrArg (fun y => x ⊗ₜ[k] y) hf

/-- Evaluation on induced fixed vectors takes values in the original fixed vectors. -/
def inducedFixedEval : Comodule.fixedSubcomodule k C (Comodule.induced f M) →ₗ[k]
    Comodule.fixedSubcomodule k D M where
  toFun x := ⟨Comodule.cofreeCounit k C M x.val, by
    let _ := Comodule.Corestrict (M := Comodule.induced f M) f
    simpa only [Comodule.inducedEval_apply] using
      (Comodule.inducedEval f).mem_fixedSubcomodule (fixed_corestrict f hf x.property)⟩
  map_add' x y := Subtype.ext
    (map_add (Comodule.cofreeCounit k C M) (x.val : M ⊗[k] C) (y.val : M ⊗[k] C))
  map_smul' r x := Subtype.ext (map_smul (Comodule.cofreeCounit k C M) r (x.val : M ⊗[k] C))

/-- The constant tensor of an invariant coefficient satisfies the cotensor equation. -/
theorem fixed_tmul_one_mem_induced (x : Comodule.fixedSubcomodule k D M) :
    x.val ⊗ₜ[k] (1 : C) ∈ Comodule.induced f M := by
  rw [Comodule.mem_induced_iff]
  simp only [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, LinearMap.comp_apply,
    Comodule.mem_fixedSubcomodule.mp x.property, Bialgebra.comul_one,
    Algebra.TensorProduct.one_def, CoalgHom.coe_linearMapOfClass, hf,
    TensorProduct.assoc_symm_tmul]

/-- An invariant coefficient defines a constant invariant induced function. -/
def inducedFixedLift : Comodule.fixedSubcomodule k D M →ₗ[k]
    Comodule.fixedSubcomodule k C (Comodule.induced f M) where
  toFun x := ⟨⟨x.val ⊗ₜ[k] (1 : C), fixed_tmul_one_mem_induced f hf M x⟩, by
    apply ((Comodule.induced f M).subtype.mem_fixedSubcomodule_iff_of_injective
      (Subcomodule.subtype_injective _) _).mp
    simpa only [Subcomodule.subtype_apply, Comodule.cofreeFixedEquiv_apply] using
      (Comodule.cofreeFixedEquiv k C M x.val).property⟩
  map_add' x y := Subtype.ext (Subtype.ext (TensorProduct.add_tmul x.val y.val 1))
  map_smul' r x := Subtype.ext (Subtype.ext (TensorProduct.smul_tmul' r x.val 1))

/-- Degree-zero Shapiro: fixed vectors of cotensor induction are the original
fixed vectors. No exactness of induction is needed for this identification. -/
def inducedFixedEquiv : Comodule.fixedSubcomodule k C (Comodule.induced f M) ≃ₗ[k]
    Comodule.fixedSubcomodule k D M :=
  LinearEquiv.ofLinearMap (inducedFixedEval f hf M) (inducedFixedLift f hf M)
    (by
      ext x
      simp [inducedFixedEval, inducedFixedLift])
    (by
      ext x
      change Comodule.cofreeCounit k C M (x.val : M ⊗[k] C) ⊗ₜ[k] (1 : C) =
        (x.val : M ⊗[k] C)
      have hx := (Comodule.induced f M).subtype.mem_fixedSubcomodule x.property
      have he := (Comodule.mem_fixedSubcomodule_cofree_iff
        ((Comodule.induced f M).subtype x.val)).mp hx
      simpa only [Comodule.cofreeCounit_def, LinearMap.comp_apply,
        Subcomodule.subtype_apply, LinearEquiv.coe_toLinearMap] using he)

/-- The fixed-vector equivalence is induced by counit evaluation. -/
@[simp]
theorem inducedFixedEquiv_apply (x : Comodule.fixedSubcomodule k C (Comodule.induced f M)) :
    inducedFixedEquiv f hf M x = inducedFixedEval f hf M x := rfl

/-- Degree-zero Shapiro is natural in coefficient morphisms. -/
theorem inducedFixedEquiv_naturality {N : Type u} [AddCommGroup N] [Module k N]
    [Comodule k D N] (g : Comodule.Hom k D M N) :
    (inducedFixedEquiv f hf N).toLinearMap ∘ₗ (Comodule.inducedMap f g).fixedMap =
      g.fixedMap ∘ₗ (inducedFixedEquiv f hf M).toLinearMap := by
  ext x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, inducedFixedEquiv_apply,
    inducedFixedEval, LinearMap.coe_mk, AddHom.coe_mk, Comodule.Hom.fixedMap_apply]
  change Comodule.cofreeCounit k C N (Comodule.inducedMap f g x.val : N ⊗[k] C) =
    g (Comodule.cofreeCounit k C M (x.val : M ⊗[k] C))
  simpa only [Comodule.inducedEval_apply] using Comodule.inducedEval_inducedMap f g x.val

set_option backward.isDefEq.respectTransparency false in
/-- The fixed-point identification of induction, as a natural isomorphism. -/
def inducedFixedIso : ComoduleCat.inducedFunctor f ⋙ fixedFunctor k C ≅ fixedFunctor k D :=
  NatIso.ofComponents (fun N => (inducedFixedEquiv f hf N).toModuleIso) (by
    intro X Y g
    apply ModuleCat.hom_ext
    exact inducedFixedEquiv_naturality f hf X g)

/-- Applying fixed points to an induced complex gives the original fixed complex.
This is an isomorphism of complexes, independent of any exactness assumption. -/
def inducedFixedComplexIso (L : CochainComplex (ComoduleCat.{u, u, u} k D) ℕ) :
    fixedComplex k C (((ComoduleCat.inducedFunctor f).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj L) ≅ fixedComplex k D L :=
  (Functor.mapHomologicalComplexCompIso (inducedFixedIso f hf) (ComplexShape.up ℕ)).app L

section ExactInduction

variable [(ComoduleCat.inducedFunctor f).PreservesHomology]

/-- Exact cotensor induction carries an injective resolution to an injective
resolution. Preservation of homology is the explicit exactness hypothesis; the
adjunction supplies preservation of injectives, not this hypothesis. -/
def inducedInjectiveResolution (N : ComoduleCat.{u, u, u} k D)
    (I : InjectiveResolution N) :
    InjectiveResolution ((ComoduleCat.inducedFunctor f).obj N) where
  cocomplex := ((ComoduleCat.inducedFunctor f).mapHomologicalComplex
    (ComplexShape.up ℕ)).obj I.cocomplex
  injective n := injective_induced f (I.cocomplex.X n)
  ι := ((HomologicalComplex.singleMapHomologicalComplex (ComoduleCat.inducedFunctor f)
    (ComplexShape.up ℕ) 0).app N).inv ≫
      ((ComoduleCat.inducedFunctor f).mapHomologicalComplex (ComplexShape.up ℕ)).map I.ι
  quasiIso := by
    have : QuasiIso (((ComoduleCat.inducedFunctor f).mapHomologicalComplex
        (ComplexShape.up ℕ)).map I.ι) :=
      HomologicalComplex.quasiIso_map_of_preservesHomology I.ι (ComoduleCat.inducedFunctor f)
    apply quasiIso_comp

/-- Shapiro for fixed complexes of injective resolutions, assuming exact induction.
The comparison with `Comodule.Cohomology.cochainComplex` remains a separate task. -/
def shapiroResolutionHomotopyEquiv (N : ComoduleCat.{u, u, u} k D)
    (I : InjectiveResolution N)
    (J : InjectiveResolution ((ComoduleCat.inducedFunctor f).obj N)) :
    HomotopyEquiv (fixedComplex k C J.cocomplex) (fixedComplex k D I.cocomplex) :=
  (fixedResolutionHomotopyEquiv k C J (inducedInjectiveResolution f N I)).trans
    (HomotopyEquiv.ofIso (inducedFixedComplexIso f hf I.cocomplex))

end ExactInduction

end ExoticS4.ArcGroup.Reduction
