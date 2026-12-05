/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Kernel
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Basic

/-!
# The homogeneous-space action on a split kernel

For step A of X Lemma 7.9 (lines 4830–4913), a split affine group morphism
`E → G` identifies its kernel with the homogeneous space `G \\ E`.
The right action is `x · e = s(p(e))⁻¹ x e`. In particular restriction to
`G` is conjugation. This file keeps the action scheme-theoretic.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti WithConv
open scoped TensorProduct

namespace ExoticS4.ArcGroup.Reduction.SplitKernel

universe u

variable {k : Type u} [CommRing k]
variable {D B : _root_.CommHopfAlgCat.{u} k} (f : D ⟶ B) (s : B ⟶ D)
  (hs : f ≫ s = 𝟙 D)

/-- The actual coordinate Hopf quotient of the split kernel. -/
abbrev kernel := CommHopfAlgCat.quotient B (CommHopfAlgCat.kernelHopfIdeal f)

/-- Inclusion of points of the scheme kernel into ambient points. -/
def inclusion (R : CommAlgCat.{u} k) :
    WithConv (kernel f →ₐ[k] R) →* WithConv (B →ₐ[k] R) :=
  (CommHopfAlgCat.quotientPointsHom B (CommHopfAlgCat.kernelHopfIdeal f) R).hom

/-- The inclusion of kernel points is injective over every test algebra. -/
theorem inclusion_injective (R : CommAlgCat.{u} k) : Function.Injective (inclusion f R) :=
  CommHopfAlgCat.quotientPointsHom_injective B (CommHopfAlgCat.kernelHopfIdeal f) R

/-- Scheme-kernel points are killed by the represented evaluation map. -/
theorem evaluation_inclusion (R : CommAlgCat.{u} k)
    (x : WithConv (kernel f →ₐ[k] R)) :
    BialgHom.mapDomain f.hom (inclusion f R x) = 1 :=
  CommHopfAlgCat.mapDomain_quotientPointsHom_eq_one f le_rfl R x

/-- Scheme-kernel points are exactly the kernel of the represented point map. -/
def pointsEquiv (R : CommAlgCat.{u} k) :
    WithConv (kernel f →ₐ[k] R) ≃* (BialgHom.mapDomain (A := R) f.hom).ker :=
  (MulEquiv.ofBijective (inclusion f R).rangeRestrict
    ⟨(MonoidHom.rangeRestrict_injective_iff).mpr (inclusion_injective f R),
      MonoidHom.rangeRestrict_surjective _⟩).trans
    (MulEquiv.subgroupCongr
      (CommHopfAlgCat.quotientPointsSubgroup_kernelHopfIdeal_eq_ker_mapPointsFunctor f R))

include hs

/-- The section identity holds on points. -/
theorem evaluation_section (R : CommAlgCat.{u} k)
    (g : WithConv (D →ₐ[k] R)) :
    BialgHom.mapDomain f.hom (BialgHom.mapDomain s.hom g) = g := by
  rw [← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp, ← _root_.CommHopfAlgCat.hom_comp, hs]
  change BialgHom.mapDomain (BialgHom.id k D) g = g
  simp only [BialgHom.mapDomain_id, MonoidHom.id_apply]

/-- On ambient points, normalize a right translate back into the kernel. -/
def normalized (R : CommAlgCat.{u} k) (x : WithConv (kernel f →ₐ[k] R))
    (g : WithConv (B →ₐ[k] R)) : WithConv (B →ₐ[k] R) :=
  (BialgHom.mapDomain s.hom (BialgHom.mapDomain f.hom g))⁻¹ * inclusion f R x * g

/-- Normalization really lands in the scheme-theoretic kernel. -/
theorem evaluation_normalized (R : CommAlgCat.{u} k)
    (x : WithConv (kernel f →ₐ[k] R)) (g : WithConv (B →ₐ[k] R)) :
    BialgHom.mapDomain f.hom (normalized f s R x g) = 1 := by
  simp only [normalized, map_mul, map_inv, evaluation_section f s hs,
    evaluation_inclusion f R x, mul_one, inv_mul_cancel]

/-- Right translation on the homogeneous space, expressed on kernel points. -/
def act (R : CommAlgCat.{u} k) (x : WithConv (kernel f →ₐ[k] R))
    (g : WithConv (B →ₐ[k] R)) : WithConv (kernel f →ₐ[k] R) :=
  CommHopfAlgCat.liftQuotientPoint B (CommHopfAlgCat.kernelHopfIdeal f) R
    (normalized f s R x g)
    ((CommHopfAlgCat.mem_quotientPointsSubgroup_iff B _ R _).mp
      ((CommHopfAlgCat.mapPointsFunctor_app_eq_one_iff f R _).mp
        (by simpa only [BialgHom.mapDomain_apply] using
          evaluation_normalized f s hs R x g)))

/-- The homogeneous-space action has the expected ambient formula. -/
@[simp] theorem inclusion_act (R : CommAlgCat.{u} k)
    (x : WithConv (kernel f →ₐ[k] R)) (g : WithConv (B →ₐ[k] R)) :
    inclusion f R (act f s hs R x g) = normalized f s R x g :=
  CommHopfAlgCat.quotientPointsHom_liftQuotientPoint B _ R _ _

/-- The identity acts trivially. -/
@[simp] theorem act_one (R : CommAlgCat.{u} k) (x : WithConv (kernel f →ₐ[k] R)) :
    act f s hs R x 1 = x := by
  apply inclusion_injective f R
  rw [inclusion_act f s hs R x 1]
  simp only [normalized, map_one, inv_one, one_mul, mul_one]

/-- Successive right translations give the right action law. -/
theorem act_mul (R : CommAlgCat.{u} k) (x : WithConv (kernel f →ₐ[k] R))
    (g h : WithConv (B →ₐ[k] R)) :
    act f s hs R (act f s hs R x g) h = act f s hs R x (g * h) := by
  apply inclusion_injective f R
  rw [inclusion_act f s hs R (act f s hs R x g) h,
    inclusion_act f s hs R x (g * h)]
  simp only [normalized, map_mul]
  rw [inclusion_act f s hs R x g]
  simp only [normalized, mul_inv_rev, mul_assoc]

omit hs in
/-- Kernel inclusion is natural in the value algebra. -/
theorem inclusion_mapValue {R S : CommAlgCat.{u} k} (φ : R ⟶ S)
    (x : WithConv (kernel f →ₐ[k] R)) :
    inclusion f S (AlgHom.mapValue φ.hom x) = AlgHom.mapValue φ.hom (inclusion f R x) := by
  change BialgHom.mapDomain (CommHopfAlgCat.mkQuotient B _).hom
    (AlgHom.mapValue φ.hom x) =
      AlgHom.mapValue φ.hom (BialgHom.mapDomain (CommHopfAlgCat.mkQuotient B _).hom x)
  simpa only [MonoidHom.comp_apply] using
    DFunLike.congr_fun (BialgHom.mapValue_mapDomain (CommHopfAlgCat.mkQuotient B
      (CommHopfAlgCat.kernelHopfIdeal f)).hom φ.hom) x

/-- The kernel action is natural in arbitrary algebra-valued points. -/
theorem act_mapValue {R S : CommAlgCat.{u} k} (φ : R ⟶ S)
    (x : WithConv (kernel f →ₐ[k] R)) (g : WithConv (B →ₐ[k] R)) :
    AlgHom.mapValue φ.hom (act f s hs R x g) =
      act f s hs S (AlgHom.mapValue φ.hom x) (AlgHom.mapValue φ.hom g) := by
  apply inclusion_injective f S
  rw [inclusion_mapValue f φ, inclusion_act f s hs R x g,
    inclusion_act f s hs S (AlgHom.mapValue φ.hom x) (AlgHom.mapValue φ.hom g)]
  simp only [normalized, map_mul, map_inv, BialgHom.mapDomain_mapValue_apply,
    inclusion_mapValue f φ x]

/-- Restriction to the normal kernel is ordinary right translation. -/
theorem act_inclusion (R : CommAlgCat.{u} k)
    (x y : WithConv (kernel f →ₐ[k] R)) :
    act f s hs R x (inclusion f R y) = x * y := by
  apply inclusion_injective f R
  simp only [inclusion_act f s hs R x (inclusion f R y), normalized,
    evaluation_inclusion f R y, map_one, inv_one, one_mul, map_mul]

/-- Restriction to the section is inverse conjugation, as required by the
right-comodule convention. -/
theorem act_section (R : CommAlgCat.{u} k) (x : WithConv (kernel f →ₐ[k] R))
    (g : WithConv (D →ₐ[k] R)) :
    inclusion f R (act f s hs R x (BialgHom.mapDomain s.hom g)) =
      (BialgHom.mapDomain s.hom g)⁻¹ * inclusion f R x * BialgHom.mapDomain s.hom g := by
  rw [inclusion_act f s hs, normalized, evaluation_section f s hs]

/-- Algebraic coaction of the whole group on its split kernel, obtained at the
universal pair of points. This is an actual algebra map on the kernel quotient. -/
def coactAlgHom : kernel f →ₐ[k] kernel f ⊗[k] B :=
  (act f s hs (CommAlgCat.of k (kernel f ⊗[k] B))
    (toConv Algebra.TensorProduct.includeLeft)
    (toConv Algebra.TensorProduct.includeRight)).ofConv

/-- Evaluation of the algebra coaction against any algebra map is the point action. -/
theorem comp_coactAlgHom (R : CommAlgCat.{u} k)
    (ψ : kernel f ⊗[k] B →ₐ[k] R) :
    toConv (ψ.comp (coactAlgHom f s hs)) = act f s hs R
      (toConv (ψ.comp Algebra.TensorProduct.includeLeft))
      (toConv (ψ.comp Algebra.TensorProduct.includeRight)) := by
  simpa only [coactAlgHom, AlgHom.mapValue_apply, ofConv_toConv,
    ConcreteCategory.hom_ofHom] using
    act_mapValue f s hs (ConcreteCategory.ofHom (C := CommAlgCat k)
      (X := CommAlgCat.of k (kernel f ⊗[k] B)) (Y := R) ψ)
      (toConv Algebra.TensorProduct.includeLeft) (toConv Algebra.TensorProduct.includeRight)

/-- Evaluating the coaction at two ordinary points gives exactly the kernel action. -/
theorem productMap_comp_coactAlgHom (R : CommAlgCat.{u} k)
    (x : WithConv (kernel f →ₐ[k] R)) (g : WithConv (B →ₐ[k] R)) :
    (Algebra.TensorProduct.productMap x.ofConv g.ofConv).comp (coactAlgHom f s hs) =
      (act f s hs R x g).ofConv := by
  simpa only [ofConv_toConv, Algebra.TensorProduct.productMap_left,
    Algebra.TensorProduct.productMap_right, toConv_ofConv] using
      congrArg ofConv (comp_coactAlgHom f s hs R
        (Algebra.TensorProduct.productMap x.ofConv g.ofConv))

/-- The kernel coaction restricts to its regular Hopf coaction. -/
theorem coactAlgHom_kernel :
    (Algebra.TensorProduct.map (AlgHom.id k (kernel f))
      (CommHopfAlgCat.mkQuotient B (CommHopfAlgCat.kernelHopfIdeal f)).hom.toAlgHom).comp
        (coactAlgHom f s hs) = Bialgebra.comulAlgHom k (kernel f) := by
  let R := CommAlgCat.of k (kernel f ⊗[k] kernel f)
  have hi : inclusion f R (toConv Algebra.TensorProduct.includeRight) =
      toConv (Algebra.TensorProduct.includeRight.comp
        (CommHopfAlgCat.mkQuotient B (CommHopfAlgCat.kernelHopfIdeal f)).hom.toAlgHom) := by
    simpa only [inclusion, ofConv_toConv] using
      CommHopfAlgCat.quotientPointsHom_apply B (CommHopfAlgCat.kernelHopfIdeal f) R
        (toConv Algebra.TensorProduct.includeRight)
  have hcomul : toConv (Bialgebra.comulAlgHom k (kernel f)) =
      toConv (Algebra.TensorProduct.includeLeft : kernel f →ₐ[k] R) *
        toConv Algebra.TensorProduct.includeRight := by
    simpa only [AlgHom.id_comp] using
      AlgHom.toConv_comp_comulAlgHom (AlgHom.id k (kernel f ⊗[k] kernel f))
  apply toConv_injective
  rw [comp_coactAlgHom f s hs R, Algebra.TensorProduct.map_comp_includeLeft,
    AlgHom.comp_id, Algebra.TensorProduct.map_comp_includeRight, ← hi,
    act_inclusion f s hs, hcomul]

/-- Coassociativity of the actual kernel coaction. -/
theorem coactAlgHom_coassoc :
    (Algebra.TensorProduct.assoc k k k (kernel f) B B).toAlgHom.comp
        ((Algebra.TensorProduct.map (coactAlgHom f s hs) (AlgHom.id k B)).comp
          (coactAlgHom f s hs)) =
      (Algebra.TensorProduct.map (AlgHom.id k (kernel f)) (Bialgebra.comulAlgHom k B)).comp
        (coactAlgHom f s hs) := by
  let a := (Algebra.TensorProduct.assoc k k k (kernel f) B B).toAlgHom
  let R := CommAlgCat.of k (kernel f ⊗[k] (B ⊗[k] B))
  have hx : (a.comp Algebra.TensorProduct.includeLeft).comp
      Algebra.TensorProduct.includeLeft =
        (Algebra.TensorProduct.includeLeft : kernel f →ₐ[k] R) :=
    AlgHom.ext fun x => by simp [a, Algebra.TensorProduct.one_def]
  have hg₁ : (a.comp Algebra.TensorProduct.includeLeft).comp
      Algebra.TensorProduct.includeRight =
        (Algebra.TensorProduct.includeRight.comp Algebra.TensorProduct.includeLeft : B →ₐ[k] R) :=
    AlgHom.ext fun x => by simp [a]
  have hg₂ : (a.comp (Algebra.TensorProduct.map (coactAlgHom f s hs)
      (AlgHom.id k B))).comp Algebra.TensorProduct.includeRight =
        (Algebra.TensorProduct.includeRight.comp Algebra.TensorProduct.includeRight : B →ₐ[k] R) :=
    AlgHom.ext fun x => by simp [a, Algebra.TensorProduct.one_def]
  have hleft : (a.comp (Algebra.TensorProduct.map (coactAlgHom f s hs)
      (AlgHom.id k B))).comp Algebra.TensorProduct.includeLeft =
      (a.comp Algebra.TensorProduct.includeLeft).comp (coactAlgHom f s hs) := by
    rw [AlgHom.comp_assoc, Algebra.TensorProduct.map_comp_includeLeft, AlgHom.comp_assoc]
  have hcomul : toConv ((Algebra.TensorProduct.map (AlgHom.id k (kernel f))
      (Bialgebra.comulAlgHom k B)).comp Algebra.TensorProduct.includeRight) =
      toConv (Algebra.TensorProduct.includeRight.comp
        Algebra.TensorProduct.includeLeft : B →ₐ[k] R) *
        toConv (Algebra.TensorProduct.includeRight.comp Algebra.TensorProduct.includeRight) := by
    rw [Algebra.TensorProduct.map_comp_includeRight, AlgHom.toConv_comp_comulAlgHom]
  have hmapLeft : (Algebra.TensorProduct.map (AlgHom.id k (kernel f))
      (Bialgebra.comulAlgHom k B)).comp Algebra.TensorProduct.includeLeft =
        (Algebra.TensorProduct.includeLeft : kernel f →ₐ[k] R) := by
    rw [Algebra.TensorProduct.map_comp_includeLeft, AlgHom.comp_id]
  apply toConv_injective
  rw [← AlgHom.comp_assoc, comp_coactAlgHom f s hs R,
    comp_coactAlgHom f s hs R]
  rw [hleft, hg₂, hmapLeft, hcomul, comp_coactAlgHom f s hs R, hx, hg₁]
  exact act_mul f s hs R _ _ _

/-- The identity point acts trivially: the counit law of the algebra coaction. -/
theorem coactAlgHom_counit :
    (Algebra.TensorProduct.map (AlgHom.id k (kernel f)) (Bialgebra.counitAlgHom k B)).comp
        (coactAlgHom f s hs) = Algebra.TensorProduct.includeLeft := by
  have hone : toConv ((Algebra.TensorProduct.map (AlgHom.id k (kernel f))
      (Bialgebra.counitAlgHom k B)).comp Algebra.TensorProduct.includeRight) =
      (1 : WithConv (B →ₐ[k] kernel f ⊗[k] k)) := by
    apply ofConv_injective
    refine AlgHom.ext fun p => ?_
    simp only [AlgHom.comp_apply, Algebra.TensorProduct.includeRight_apply,
      Algebra.TensorProduct.map_tmul, map_one, AlgHom.convOne_apply,
      Algebra.TensorProduct.algebraMap_apply, Bialgebra.counitAlgHom_apply]
    rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, smul_eq_mul, mul_one]
  apply toConv_injective
  rw [comp_coactAlgHom f s hs (CommAlgCat.of k (kernel f ⊗[k] k)), hone,
    act_one f s hs, Algebra.TensorProduct.map_comp_includeLeft, AlgHom.comp_id]

/-- The homogeneous-space action on a split kernel as a rational comodule algebra.
The underlying coordinate ring remains the actual Hopf quotient. -/
@[implicit_reducible] def comoduleAlgebra : ComoduleAlgebra k B (kernel f) where
  coact := (coactAlgHom f s hs).toLinearMap
  coassoc := by
    simpa only [AlgHom.comp_toLinearMap, AlgEquiv.toAlgHom_toLinearMap,
      Algebra.TensorProduct.toLinearMap_map, TensorProduct.AlgebraTensorModule.map_eq,
      Algebra.TensorProduct.assoc_toLinearEquiv, TensorProduct.AlgebraTensorModule.assoc_eq,
      Bialgebra.toLinearMap_comulAlgHom, AlgHom.toLinearMap_id,
      ← LinearMap.rTensor_def, ← LinearMap.lTensor_def] using
        congrArg AlgHom.toLinearMap (coactAlgHom_coassoc f s hs)
  lTensor_counit_comp_coact := by
    simpa only [AlgHom.comp_toLinearMap, Algebra.TensorProduct.toLinearMap_map,
      TensorProduct.AlgebraTensorModule.map_eq, Bialgebra.toLinearMap_counitAlgHom,
      AlgHom.toLinearMap_id, ← LinearMap.lTensor_def,
      Algebra.TensorProduct.toLinearMap_includeLeft, TensorProduct.AlgebraTensorModule.mk_eq] using
        congrArg AlgHom.toLinearMap (coactAlgHom_counit f s hs)
  coact_one := map_one (coactAlgHom f s hs)
  coact_mul := map_mul (coactAlgHom f s hs)

end ExoticS4.ArcGroup.Reduction.SplitKernel
