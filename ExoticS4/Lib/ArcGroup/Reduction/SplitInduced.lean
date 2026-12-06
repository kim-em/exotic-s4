/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ExoticS4.Lib.ArcGroup.Reduction.SplitKernel
public import ExoticS4.Lib.ArcGroup.Reduction.CoordinateShear
import Mathlib.Tactic.Group

/-!
# Induced-term isomorphisms for split-kernel homogeneous resolutions

For step A of the characteristic-zero algebraic route to X Lemma 7.9
(lines 4830–4913), let `f : D ⟶ B` and `s : B ⟶ D` (`f ≫ s = 𝟙 D`) be a split
morphism of commutative coordinate Hopf algebras over `k` with kernel quotient
`A = SplitKernel.kernel f`. Geometrically `Spec B ≅ Spec A ⋊ Spec D`, and `Spec B`
acts diagonally on `Spec(A^{⊗(n+1)})`.

This file constructs:
1. For any `D`-comodule `M`, the `B`-comodule isomorphism `splitInducedIso`
   identifying `(Corestrict f M) ⊗ A` with the cotensor induction `Ind_s M`.
2. Equivariance of `CoordinateShear.rightShearEquiv` between diagonal homogeneous
   coactions and `(inflated conjugation, homogeneous)` coactions, yielding
   `termShearIso` and `termInducedIso`: every homogeneous term is canonically
   induced from the `D`-comodule of degree-`n` Hochschild cochains of `A` under
   conjugation.
3. Consequently, when `D` is linearly reductive over a field `k`, every term of
   `Homogeneous.complex k B A` is injective in `ComoduleCat k B`.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti WithConv
open scoped TensorProduct
open ExoticS4.ArcGroup.Reduction.CoordinateShear

namespace ExoticS4.ArcGroup.Reduction.SplitInduced

universe u

/-! ### Split-kernel coordinate projections and equivariance of the 2-factor shear -/

section CommRing

variable {k : Type u} [CommRing k]
variable {D B : _root_.CommHopfAlgCat.{u} k} (f : D ⟶ B) (s : B ⟶ D)
  (hs : f ≫ s = 𝟙 D)

/-- Shorthand for the coordinate quotient `B ⟶ SplitKernel.kernel f`. -/
abbrev quotientMap : B ⟶ SplitKernel.kernel f :=
  CommHopfAlgCat.mkQuotient B (CommHopfAlgCat.kernelHopfIdeal f)

/-- Right conjugation coaction of `D` on `SplitKernel.kernel f`, obtained by
corestricting `SplitKernel.comoduleAlgebra` along the section `s : B ⟶ D`. -/
@[implicit_reducible] def conjCoaction : Comodule k D (SplitKernel.kernel f) :=
  letI := SplitKernel.comoduleAlgebra f s hs
  Comodule.Corestrict s.hom.toCoalgHom

/-- Explicit linear coaction of the conjugation `D`-action inflated along `f : D ⟶ B`. -/
def inflatedConjCoactLinear :
    SplitKernel.kernel f →ₗ[k] SplitKernel.kernel f ⊗[k] B :=
  TensorProduct.map LinearMap.id (f.hom.toLinearMap ∘ₗ s.hom.toLinearMap) ∘ₗ
    (SplitKernel.coactAlgHom f s hs).toLinearMap

include hs in
/-- Coordinate algebra morphism `A →ₐ[k] B` representing the normalized projection
`g ↦ s(p(g))⁻¹ g` onto the split kernel. -/
def kernelProj : SplitKernel.kernel f →ₐ[k] B :=
  (Algebra.TensorProduct.lid k B).toAlgHom.comp
    ((Algebra.TensorProduct.map (Bialgebra.counitAlgHom k (SplitKernel.kernel f))
      (AlgHom.id k B)).comp (SplitKernel.coactAlgHom f s hs))

include hs in
/-- Linear formula for `kernelProj`: apply `coactAlgHom`, evaluate the kernel factor
against the counit, and apply the left unitor. -/
theorem kernelProj_toLinearMap :
    (kernelProj f s hs).toLinearMap =
      (TensorProduct.lid k B).toLinearMap ∘ₗ
        (Coalgebra.counit (R := k) (A := SplitKernel.kernel f)).rTensor B ∘ₗ
          (SplitKernel.coactAlgHom f s hs).toLinearMap := by
  ext a
  simp only [kernelProj, AlgHom.comp_toLinearMap, AlgEquiv.toAlgHom_toLinearMap,
    Algebra.TensorProduct.toLinearMap_map, TensorProduct.AlgebraTensorModule.map_eq,
    Bialgebra.toLinearMap_counitAlgHom, AlgHom.toLinearMap_id, ← LinearMap.rTensor_def,
    LinearMap.comp_apply]
  rfl

include hs in
/-- On algebra-valued points, `kernelProj` represents `act 1 g`. -/
theorem toConv_comp_kernelProj (R : CommAlgCat.{u} k) (g : WithConv (B →ₐ[k] R)) :
    toConv (g.ofConv.comp (kernelProj f s hs)) =
      SplitKernel.act f s hs R 1 g := by
  have h1 : (1 : WithConv (SplitKernel.kernel f →ₐ[k] R)).ofConv =
      (Algebra.ofId k R).comp (Bialgebra.counitAlgHom k (SplitKernel.kernel f)) := by
    ext x
    simp [AlgHom.convOne_apply]
  have hprod :
      Algebra.TensorProduct.productMap (1 : WithConv (SplitKernel.kernel f →ₐ[k] R)).ofConv
          g.ofConv =
        (g.ofConv.comp (Algebra.TensorProduct.lid k B).toAlgHom).comp
          (Algebra.TensorProduct.map (Bialgebra.counitAlgHom k (SplitKernel.kernel f))
            (AlgHom.id k B)) := by
    apply Algebra.TensorProduct.ext
    · ext x
      simp [h1, Algebra.algebraMap_eq_smul_one]
    · ext b
      simp
  apply ofConv_injective
  rw [ofConv_toConv, kernelProj, ← AlgHom.comp_assoc, ← AlgHom.comp_assoc, ← hprod]
  exact SplitKernel.productMap_comp_coactAlgHom f s hs R 1 g

include hs in
/-- Restricting `kernelProj` to the kernel recovers the identity on `A`. -/
theorem quotientMap_comp_kernelProj :
    (quotientMap f).hom.toAlgHom.comp (kernelProj f s hs) =
      AlgHom.id k (SplitKernel.kernel f) := by
  let R := CommAlgCat.of k (SplitKernel.kernel f)
  apply toConv_injective
  have hi : SplitKernel.inclusion f R
      (toConv (AlgHom.id k (SplitKernel.kernel f))) =
      toConv (quotientMap f).hom.toAlgHom := by
    simpa only [R, SplitKernel.inclusion, ofConv_toConv, AlgHom.id_comp] using
      CommHopfAlgCat.quotientPointsHom_apply B (CommHopfAlgCat.kernelHopfIdeal f)
        R (toConv (AlgHom.id k (SplitKernel.kernel f)))
  have hkp := toConv_comp_kernelProj f s hs R (toConv (quotientMap f).hom.toAlgHom)
  rw [ofConv_toConv] at hkp
  rw [hkp, ← hi, SplitKernel.act_inclusion f s hs, one_mul]

/-- Composing `f : D ⟶ B` with the kernel quotient factors through the counit of `D`. -/
theorem quotientMap_comp_eval :
    (quotientMap f).hom.toAlgHom.comp f.hom.toAlgHom =
      (Algebra.ofId k (SplitKernel.kernel f)).comp (Bialgebra.counitAlgHom k D) := by
  have hev := SplitKernel.evaluation_inclusion f (CommAlgCat.of k (SplitKernel.kernel f))
    (toConv (AlgHom.id k (SplitKernel.kernel f)))
  have hi : SplitKernel.inclusion f (CommAlgCat.of k (SplitKernel.kernel f))
      (toConv (AlgHom.id k (SplitKernel.kernel f))) =
      toConv (quotientMap f).hom.toAlgHom := by
    simpa only [SplitKernel.inclusion, ofConv_toConv, AlgHom.id_comp] using
      CommHopfAlgCat.quotientPointsHom_apply B (CommHopfAlgCat.kernelHopfIdeal f)
        (CommAlgCat.of k (SplitKernel.kernel f)) (toConv (AlgHom.id k (SplitKernel.kernel f)))
  rw [hi, BialgHom.mapDomain_apply, ofConv_toConv] at hev
  have hconv := congrArg ofConv hev
  rw [ofConv_toConv] at hconv
  refine hconv.trans ?_
  ext d
  simp [AlgHom.convOne_apply]

include hs in
/-- Restricting `kernelProj` along the section `s : B ⟶ D` gives the counit of `A`. -/
theorem section_comp_kernelProj :
    s.hom.toAlgHom.comp (kernelProj f s hs) =
      (Algebra.ofId k D).comp (Bialgebra.counitAlgHom k (SplitKernel.kernel f)) := by
  have hact : SplitKernel.act f s hs (CommAlgCat.of k D) 1
      (BialgHom.mapDomain s.hom (toConv (AlgHom.id k D))) = 1 := by
    apply SplitKernel.inclusion_injective f (CommAlgCat.of k D)
    rw [SplitKernel.act_section f s hs, map_one, mul_one, inv_mul_cancel]
  have hs_id : BialgHom.mapDomain s.hom (toConv (AlgHom.id k D)) = toConv s.hom.toAlgHom := by
    rw [BialgHom.mapDomain_apply, ofConv_toConv, AlgHom.id_comp]
  rw [hs_id, ← toConv_comp_kernelProj f s hs, ofConv_toConv] at hact
  have hconv := congrArg ofConv hact
  rw [ofConv_toConv] at hconv
  refine hconv.trans ?_
  ext a
  simp [AlgHom.convOne_apply]

include hs in
/-- Counit of `SplitKernel.kernel f` is equivariant for the conjugation `D`-coaction. -/
theorem isEquivariant_counit_conjCoaction :
    letI := conjCoaction f s hs
    IsEquivariantLinearMap
      (Comodule.coact (R := k) (C := D) (M := SplitKernel.kernel f))
      ((TensorProduct.mk k k D).flip 1)
      (Coalgebra.counit (R := k) (A := SplitKernel.kernel f)) := by
  ext a
  have ha := LinearMap.congr_fun
    (congrArg AlgHom.toLinearMap (section_comp_kernelProj f s hs)) a
  rw [AlgHom.comp_toLinearMap, kernelProj_toLinearMap] at ha
  simp only [LinearMap.comp_apply, AlgHom.comp_toLinearMap, Algebra.ofId_apply,
    AlgHom.toLinearMap_apply, Bialgebra.counitAlgHom_apply, LinearMap.flip_apply,
    TensorProduct.mk_apply] at ha ⊢
  change TensorProduct.map (Coalgebra.counit (R := k) (A := SplitKernel.kernel f)) LinearMap.id
      (TensorProduct.map LinearMap.id s.hom.toAlgHom.toLinearMap
        (SplitKernel.coactAlgHom f s hs a)) =
    Coalgebra.counit a ⊗ₜ[k] (1 : D)
  have hrewrite (z : SplitKernel.kernel f ⊗[k] B) :
      TensorProduct.map (Coalgebra.counit (R := k) (A := SplitKernel.kernel f)) LinearMap.id
        (TensorProduct.map LinearMap.id s.hom.toAlgHom.toLinearMap z) =
      (1 : k) ⊗ₜ[k] s.hom.toAlgHom.toLinearMap ((TensorProduct.lid k B).toLinearMap
        ((Coalgebra.counit (R := k) (A := SplitKernel.kernel f)).rTensor B z)) := by
    induction z with
    | tmul x b =>
      simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.rTensor_tmul,
        LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul, map_smul,
        TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    | add u v hu hv =>
      simp only [map_add, TensorProduct.tmul_add, hu, hv]
  rw [hrewrite, AlgHom.toLinearMap_apply, ha, Algebra.algebraMap_eq_smul_one,
    TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

include hs in
/-- Semidirect factorization of every element `b : B` from `f ∘ s` and `kernelProj ∘ quotientMap`
applied across comultiplication: `∑ f(s(b₁)) * kernelProj(q(b₂)) = b`. -/
theorem mul_section_kernelProj_comul (b : B) :
    LinearMap.mul' k B
      (TensorProduct.map (f.hom.toAlgHom.comp s.hom.toAlgHom).toLinearMap
        ((kernelProj f s hs).comp (quotientMap f).hom.toAlgHom).toLinearMap
        (Coalgebra.comul (R := k) b)) = b := by
  let idB : WithConv (B →ₐ[k] B) := toConv (AlgHom.id k B)
  have hnorm := SplitKernel.inclusion_act f s hs (CommAlgCat.of k B) 1 idB
  rw [← toConv_comp_kernelProj f s hs, ofConv_toConv, AlgHom.id_comp] at hnorm
  have hmul :
      BialgHom.mapDomain s.hom (BialgHom.mapDomain f.hom idB) *
        SplitKernel.inclusion f (CommAlgCat.of k B) (toConv (kernelProj f s hs)) = idB := by
    rw [hnorm, SplitKernel.normalized, map_one, mul_one, mul_inv_cancel_left]
  have hleft : (BialgHom.mapDomain s.hom (BialgHom.mapDomain f.hom idB)).ofConv =
      f.hom.toAlgHom.comp s.hom.toAlgHom := by
    simp [idB, BialgHom.mapDomain_apply, ofConv_toConv, AlgHom.id_comp]
  have hright : (SplitKernel.inclusion f (CommAlgCat.of k B)
      (toConv (kernelProj f s hs))).ofConv =
      (kernelProj f s hs).comp (quotientMap f).hom.toAlgHom := by
    simpa only [SplitKernel.inclusion, ofConv_toConv] using
      congrArg ofConv (CommHopfAlgCat.quotientPointsHom_apply B
        (CommHopfAlgCat.kernelHopfIdeal f) (CommAlgCat.of k B) (toConv (kernelProj f s hs)))
  have hpt := AlgHom.congr_fun (congrArg ofConv hmul) b
  rw [AlgHom.convMul_apply, hleft, hright, ofConv_toConv, AlgHom.id_apply] at hpt
  have hlift (z : B ⊗[k] B) :
      LinearMap.mul' k B
        (TensorProduct.map (f.hom.toAlgHom.comp s.hom.toAlgHom).toLinearMap
          ((kernelProj f s hs).comp (quotientMap f).hom.toAlgHom).toLinearMap z) =
        Algebra.TensorProduct.lift (f.hom.toAlgHom.comp s.hom.toAlgHom)
          ((kernelProj f s hs).comp (quotientMap f).hom.toAlgHom) (fun _ _ => .all _ _) z := by
    induction z with
    | tmul u v => simp
    | add u v hu hv => simp only [map_add, hu, hv]
  exact (hlift (Coalgebra.comul (R := k) b)).trans hpt

include hs in
/-- Equivariance of `rightShearEquiv` from diagonal homogeneous coactions to
`(inflatedConjCoactLinear, homogeneous coaction)`. -/
theorem isEquivariant_rightShearEquiv :
    IsEquivariantLinearMap
      (tensorCoactOf (SplitKernel.coactAlgHom f s hs).toLinearMap
        (SplitKernel.coactAlgHom f s hs).toLinearMap)
      (tensorCoactOf (inflatedConjCoactLinear f s hs)
        (SplitKernel.coactAlgHom f s hs).toLinearMap)
      (rightShearEquiv k (SplitKernel.kernel f)).toLinearMap := by
  let infAlg : SplitKernel.kernel f →ₐ[k] SplitKernel.kernel f ⊗[k] B :=
    (Algebra.TensorProduct.map (AlgHom.id k (SplitKernel.kernel f))
      (f.hom.toAlgHom.comp s.hom.toAlgHom)).comp (SplitKernel.coactAlgHom f s hs)
  let combineAlg :
      (SplitKernel.kernel f ⊗[k] B) ⊗[k] (SplitKernel.kernel f ⊗[k] B) →ₐ[k]
        (SplitKernel.kernel f ⊗[k] SplitKernel.kernel f) ⊗[k] B :=
    (Algebra.TensorProduct.map
      (AlgHom.id k (SplitKernel.kernel f ⊗[k] SplitKernel.kernel f))
      (Algebra.TensorProduct.lift (AlgHom.id k B) (AlgHom.id k B) (fun _ _ => .all _ _))).comp
      (Algebra.TensorProduct.tensorTensorTensorComm k k k k
        (SplitKernel.kernel f) B (SplitKernel.kernel f) B).toAlgHom
  let srcAlg := combineAlg.comp (Algebra.TensorProduct.map
    (SplitKernel.coactAlgHom f s hs) (SplitKernel.coactAlgHom f s hs))
  let tgtAlg := combineAlg.comp (Algebra.TensorProduct.map
    infAlg (SplitKernel.coactAlgHom f s hs))
  have hcomb (u v : SplitKernel.kernel f ⊗[k] B) :
      combineAlg (u ⊗ₜ[k] v) = Comodule.tensorCombine (u ⊗ₜ[k] v) := by
    induction u with
    | tmul a₁ b₁ =>
      induction v with
      | tmul a₂ b₂ => simp [combineAlg]
      | add v₁ v₂ hv₁ hv₂ => simp only [TensorProduct.tmul_add, map_add, hv₁, hv₂]
    | add u₁ u₂ hu₁ hu₂ => simp only [TensorProduct.add_tmul, map_add, hu₁, hu₂]
  have hsrc : srcAlg.toLinearMap =
      tensorCoactOf (SplitKernel.coactAlgHom f s hs).toLinearMap
        (SplitKernel.coactAlgHom f s hs).toLinearMap := by
    refine TensorProduct.ext' fun x y => ?_
    exact hcomb _ _
  have htgt : tgtAlg.toLinearMap =
      tensorCoactOf (inflatedConjCoactLinear f s hs)
        (SplitKernel.coactAlgHom f s hs).toLinearMap := by
    refine TensorProduct.ext' fun x y => ?_
    change combineAlg (infAlg x ⊗ₜ[k] SplitKernel.coactAlgHom f s hs y) =
      Comodule.tensorCombine (inflatedConjCoactLinear f s hs x ⊗ₜ[k]
        SplitKernel.coactAlgHom f s hs y)
    exact hcomb (infAlg x) (SplitKernel.coactAlgHom f s hs y)
  have halg :
      (Algebra.TensorProduct.map (rightShearEquiv k (SplitKernel.kernel f)).toAlgHom
        (AlgHom.id k B)).comp srcAlg =
      tgtAlg.comp (rightShearEquiv k (SplitKernel.kernel f)).toAlgHom := by
    let T := (SplitKernel.kernel f ⊗[k] SplitKernel.kernel f) ⊗[k] B
    let iL : SplitKernel.kernel f ⊗[k] SplitKernel.kernel f →ₐ[k] T :=
      Algebra.TensorProduct.includeLeft
    let iR : B →ₐ[k] T := Algebra.TensorProduct.includeRight
    let x₁ : WithConv (SplitKernel.kernel f →ₐ[k] T) :=
      toConv (iL.comp Algebra.TensorProduct.includeLeft)
    let x₂ : WithConv (SplitKernel.kernel f →ₐ[k] T) :=
      toConv (iL.comp Algebra.TensorProduct.includeRight)
    let g : WithConv (B →ₐ[k] T) := toConv iR
    have hsrcL (a : SplitKernel.kernel f) :
        ((Algebra.TensorProduct.map (rightShearEquiv k (SplitKernel.kernel f)).toAlgHom
          (AlgHom.id k B)).comp srcAlg) (a ⊗ₜ[k] 1) =
          Algebra.TensorProduct.productMap
            (iL.comp (Bialgebra.comulAlgHom k (SplitKernel.kernel f))) iR
              (SplitKernel.coactAlgHom f s hs a) := by
      simp only [srcAlg, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, map_one,
        Algebra.TensorProduct.one_def]
      generalize SplitKernel.coactAlgHom f s hs a = u
      induction u with
      | tmul u₁ u₂ =>
        rw [hcomb, Comodule.tensorCombine_tmul_tmul, mul_one, Algebra.TensorProduct.map_tmul,
          AlgHom.id_apply]
        change rightShearEquiv k (SplitKernel.kernel f) (u₁ ⊗ₜ[k] 1) ⊗ₜ[k] u₂ = _
        rw [rightShearEquiv_tmul, ← Algebra.TensorProduct.one_def, mul_one]
        simp [T, iL, iR, Algebra.TensorProduct.productMap_apply_tmul, Bialgebra.comulAlgHom_apply]
      | add u₁ u₂ hu₁ hu₂ => simp only [TensorProduct.add_tmul, map_add, hu₁, hu₂]
    have htgtProd : tgtAlg =
        Algebra.TensorProduct.productMap
          ((Algebra.TensorProduct.productMap x₁.ofConv
            (iR.comp (f.hom.toAlgHom.comp s.hom.toAlgHom))).comp
              (SplitKernel.coactAlgHom f s hs))
          ((Algebra.TensorProduct.productMap x₂.ofConv iR).comp
            (SplitKernel.coactAlgHom f s hs)) := by
      apply Algebra.TensorProduct.ext
      · ext a
        simp only [AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply,
          Algebra.TensorProduct.productMap_left, tgtAlg, infAlg,
          Algebra.TensorProduct.map_tmul, map_one, Algebra.TensorProduct.one_def]
        generalize SplitKernel.coactAlgHom f s hs a = u
        induction u with
        | tmul u₁ u₂ =>
          simp [combineAlg, T, x₁, iL, iR, Algebra.TensorProduct.productMap_apply_tmul]
        | add u₁ u₂ hu₁ hu₂ => simp only [TensorProduct.add_tmul, map_add, hu₁, hu₂]
      · ext b
        simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply,
          Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.productMap_apply_tmul,
          tgtAlg, infAlg, Algebra.TensorProduct.map_tmul, map_one, one_mul,
          Algebra.TensorProduct.one_def]
        generalize SplitKernel.coactAlgHom f s hs b = v
        induction v with
        | tmul v₁ v₂ =>
          simp [combineAlg, T, x₂, iL, iR, Algebra.TensorProduct.productMap_apply_tmul]
        | add v₁ v₂ hv₁ hv₂ => simp only [TensorProduct.tmul_add, map_add, hv₁, hv₂]
    apply Algebra.TensorProduct.ext
    · change ((Algebra.TensorProduct.map (rightShearEquiv k (SplitKernel.kernel f)).toAlgHom
          (AlgHom.id k B)).comp srcAlg).comp Algebra.TensorProduct.includeLeft =
        (tgtAlg.comp (rightShearEquiv k (SplitKernel.kernel f)).toAlgHom).comp
          Algebra.TensorProduct.includeLeft
      have hL : toConv (((Algebra.TensorProduct.map
          (rightShearEquiv k (SplitKernel.kernel f)).toAlgHom
          (AlgHom.id k B)).comp srcAlg).comp Algebra.TensorProduct.includeLeft :
            SplitKernel.kernel f →ₐ[k] T) =
          SplitKernel.act f s hs (CommAlgCat.of k T) (x₁ * x₂) g := by
        have h1 : (((Algebra.TensorProduct.map
            (rightShearEquiv k (SplitKernel.kernel f)).toAlgHom
            (AlgHom.id k B)).comp srcAlg).comp Algebra.TensorProduct.includeLeft :
              SplitKernel.kernel f →ₐ[k] T) =
            (Algebra.TensorProduct.productMap
              (toConv (iL.comp (Bialgebra.comulAlgHom k (SplitKernel.kernel f)))).ofConv
              g.ofConv).comp (SplitKernel.coactAlgHom f s hs) :=
          AlgHom.ext hsrcL
        have hcomul : toConv (iL.comp (Bialgebra.comulAlgHom k (SplitKernel.kernel f)) :
            SplitKernel.kernel f →ₐ[k] T) = x₁ * x₂ := by
          simpa only [x₁, x₂, AlgHom.comp_assoc] using AlgHom.toConv_comp_comulAlgHom iL
        rw [h1, SplitKernel.productMap_comp_coactAlgHom f s hs (CommAlgCat.of k T),
          toConv_ofConv, hcomul]
      have hR : toConv ((tgtAlg.comp (rightShearEquiv k (SplitKernel.kernel f)).toAlgHom).comp
          Algebra.TensorProduct.includeLeft : SplitKernel.kernel f →ₐ[k] T) =
          SplitKernel.act f s hs (CommAlgCat.of k T) x₁
              (BialgHom.mapDomain s.hom (BialgHom.mapDomain f.hom g)) *
            SplitKernel.act f s hs (CommAlgCat.of k T) x₂ g := by
        have hstep : ((tgtAlg.comp (rightShearEquiv k (SplitKernel.kernel f)).toAlgHom).comp
            Algebra.TensorProduct.includeLeft : SplitKernel.kernel f →ₐ[k] T) =
            tgtAlg.comp (Bialgebra.comulAlgHom k (SplitKernel.kernel f)) := by
          ext a
          simp [rightShearEquiv, rightShearHom, map_one]
        have hg_sec : BialgHom.mapDomain s.hom (BialgHom.mapDomain f.hom g) =
            toConv (iR.comp (f.hom.toAlgHom.comp s.hom.toAlgHom)) := by
          simp [g, BialgHom.mapDomain_apply, AlgHom.comp_assoc]
        rw [hstep, htgtProd, AlgHom.toConv_comp_comulAlgHom,
          Algebra.TensorProduct.productMap_left, Algebra.TensorProduct.productMap_right, hg_sec]
        congr 1
        · rw [← ofConv_toConv (iR.comp (f.hom.toAlgHom.comp s.hom.toAlgHom)),
            SplitKernel.productMap_comp_coactAlgHom f s hs (CommAlgCat.of k T), toConv_ofConv]
        · rw [show iR = g.ofConv from rfl,
            SplitKernel.productMap_comp_coactAlgHom f s hs (CommAlgCat.of k T), toConv_ofConv]
      apply toConv_injective
      rw [hL, hR]
      apply SplitKernel.inclusion_injective f (CommAlgCat.of k T)
      rw [SplitKernel.inclusion_act f s hs, map_mul,
        SplitKernel.act_section f s hs, SplitKernel.inclusion_act f s hs]
      dsimp only [SplitKernel.normalized]
      rw [map_mul]
      group
    · ext b
      change (Algebra.TensorProduct.map (rightShearEquiv k (SplitKernel.kernel f)).toAlgHom
          (AlgHom.id k B)) (srcAlg (1 ⊗ₜ[k] b)) =
        tgtAlg (rightShearEquiv k (SplitKernel.kernel f) (1 ⊗ₜ[k] b))
      rw [rightShearEquiv_tmul, Bialgebra.comul_one, one_mul]
      simp only [srcAlg, tgtAlg, infAlg, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul,
        map_one, Algebra.TensorProduct.one_def]
      generalize SplitKernel.coactAlgHom f s hs b = v
      induction v with
      | tmul v₁ v₂ => simp [combineAlg]
      | add v₁ v₂ hv₁ hv₂ => simp only [TensorProduct.tmul_add, map_add, hv₁, hv₂]
  unfold IsEquivariantLinearMap
  rw [← hsrc, ← htgt]
  simpa only [AlgHom.comp_toLinearMap, Algebra.TensorProduct.toLinearMap_map,
    TensorProduct.AlgebraTensorModule.map_eq, AlgEquiv.toAlgHom_toLinearMap,
    AlgHom.toLinearMap_id] using congrArg AlgHom.toLinearMap halg

end CommRing

/-! ### Induced-comodule and homogeneous-term isomorphisms over a field -/

section Field

variable {k : Type u} [Field k]
variable {D B : _root_.CommHopfAlgCat.{u} k} (f : D ⟶ B) (s : B ⟶ D)
  (hs : f ≫ s = 𝟙 D)

attribute [local instance] Comodule.cofree

section SplitInducedIso

variable (M : Type u) [AddCommGroup M] [Module k M] [Comodule k D M]

include hs

/-- Tensor product of an inflated `D`-comodule `Corestrict f M` with `SplitKernel.kernel f`
under the homogeneous-space `B`-coaction. -/
@[implicit_reducible] def inflatedKernelTensor :
    Comodule k B (M ⊗[k] SplitKernel.kernel f) :=
  letI : Comodule k B M := Comodule.Corestrict f.hom.toCoalgHom
  letI := SplitKernel.comoduleAlgebra f s hs
  Comodule.tensor k B M (SplitKernel.kernel f)

/-- Evaluation `m ⊗ a ↦ ε(a) • m` is a `D`-comodule morphism after corestricting
`(Corestrict f M) ⊗ A` along `s : B ⟶ D`. -/
def evalKernelHom :
    letI := inflatedKernelTensor f s hs M
    letI : Comodule k D (M ⊗[k] SplitKernel.kernel f) := Comodule.Corestrict s.hom.toCoalgHom
    Comodule.Hom k D (M ⊗[k] SplitKernel.kernel f) M := by
  let _ := inflatedKernelTensor f s hs M
  let _ : Comodule k D (M ⊗[k] SplitKernel.kernel f) := Comodule.Corestrict s.hom.toCoalgHom
  refine
    { toLinearMap := Comodule.cofreeCounit k (SplitKernel.kernel f) M
      map_coact := ?_ }
  refine TensorProduct.ext' fun m a => ?_
  have hsf : s.hom.toAlgHom.toLinearMap ∘ₗ f.hom.toCoalgHom.toLinearMap = LinearMap.id := by
    ext d
    exact AlgHom.congr_fun (congrArg (fun g : D ⟶ D => g.hom.toAlgHom) hs) d
  have hpush := LinearMap.congr_fun
    (Comodule.lTensor_comp_tensorCombine (R := k) (M := M) (N := SplitKernel.kernel f)
      s.hom.toAlgHom)
    (TensorProduct.map LinearMap.id f.hom.toCoalgHom.toLinearMap
      (Comodule.coact (R := k) (C := D) m) ⊗ₜ[k] SplitKernel.coactAlgHom f s hs a)
  simp only [LinearMap.lTensor_def, LinearMap.comp_apply, TensorProduct.map_tmul,
    TensorProduct.map_map, LinearMap.id_comp, hsf, TensorProduct.map_id, LinearMap.id_apply]
    at hpush
  have hcorest :
      Comodule.corestrictCoact s.hom.toCoalgHom (m ⊗ₜ[k] a) =
        Comodule.tensorCombine (R := k) (C := D) (M := M) (N := SplitKernel.kernel f)
          (Comodule.coact (R := k) (C := D) m ⊗ₜ[k]
            TensorProduct.map LinearMap.id s.hom.toCoalgHom.toLinearMap
              (SplitKernel.coactAlgHom f s hs a)) := by
    have htmul : Comodule.coact (R := k) (C := B) (m ⊗ₜ[k] a) =
        Comodule.tensorCombine (R := k) (C := B) (M := M) (N := SplitKernel.kernel f)
          (TensorProduct.map LinearMap.id f.hom.toCoalgHom.toLinearMap
            (Comodule.coact (R := k) (C := D) m) ⊗ₜ[k] SplitKernel.coactAlgHom f s hs a) :=
      let _ : Comodule k B M := Comodule.Corestrict f.hom.toCoalgHom
      let _ := SplitKernel.comoduleAlgebra f s hs
      Comodule.tensorCoact_tmul (R := k) (C := B) m a
    rw [Comodule.corestrictCoact_apply, htmul]
    exact hpush
  simp only [LinearMap.comp_apply, Comodule.corestrict_coact_apply]
  change TensorProduct.map (Comodule.cofreeCounit k (SplitKernel.kernel f) M) LinearMap.id
      (Comodule.corestrictCoact s.hom.toCoalgHom (m ⊗ₜ[k] a)) =
    Comodule.coact (R := k) (C := D)
      (Comodule.cofreeCounit k (SplitKernel.kernel f) M (m ⊗ₜ[k] a))
  rw [hcorest, Comodule.cofreeCounit_tmul, map_smul]
  have hn := LinearMap.congr_fun
    (Comodule.tensorCombine_natural (R := k) (C := D)
      (LinearMap.id : M →ₗ[k] M) (Coalgebra.counit (R := k) (A := SplitKernel.kernel f)))
    (Comodule.coact (R := k) (C := D) m ⊗ₜ[k]
      TensorProduct.map LinearMap.id s.hom.toCoalgHom.toLinearMap
        (SplitKernel.coactAlgHom f s hs a))
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul, TensorProduct.map_id,
    LinearMap.id_apply] at hn
  have hfmap :
      TensorProduct.map (Comodule.cofreeCounit k (SplitKernel.kernel f) M)
        (LinearMap.id : D →ₗ[k] D) =
      TensorProduct.map (TensorProduct.rid k M).toLinearMap LinearMap.id ∘ₗ
        TensorProduct.map
          (TensorProduct.map (LinearMap.id : M →ₗ[k] M)
            (Coalgebra.counit (R := k) (A := SplitKernel.kernel f)))
          LinearMap.id := by
    rw [Comodule.cofreeCounit_def, ← LinearMap.lTensor_def, ← TensorProduct.map_comp,
      LinearMap.id_comp]
  rw [hfmap, LinearMap.comp_apply, hn]
  have hcounit := LinearMap.congr_fun (isEquivariant_counit_conjCoaction f s hs) a
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply] at hcounit
  change TensorProduct.map (TensorProduct.rid k M).toLinearMap LinearMap.id
      (Comodule.tensorCombine (R := k) (C := D) (M := M) (N := k)
        (Comodule.coact (R := k) (C := D) m ⊗ₜ[k]
          TensorProduct.map (Coalgebra.counit (R := k) (A := SplitKernel.kernel f)) LinearMap.id
            (Comodule.coact (R := k) (C := D) (M := SplitKernel.kernel f)
              (self := conjCoaction f s hs) a))) = _
  rw [hcounit]
  generalize Comodule.coact (R := k) (C := D) m = u
  induction u with
  | tmul m₀ d₀ => simp [TensorProduct.smul_tmul']
  | add u₁ u₂ hu₁ hu₂ => simp only [TensorProduct.add_tmul, map_add, smul_add, hu₁, hu₂]

/-- Equivariant morphism `(Corestrict f M) ⊗ A ⟶ Ind_s M` induced by Frobenius reciprocity
from `evalKernelHom`. -/
def toInducedHom :
    letI := inflatedKernelTensor f s hs M
    Comodule.Hom k B (M ⊗[k] SplitKernel.kernel f)
      (Comodule.induced s.hom.toCoalgHom M) :=
  letI := inflatedKernelTensor f s hs M
  Comodule.inducedLift s.hom.toCoalgHom (evalKernelHom f s hs M)

/-- Explicit formula for `toInducedHom` in `M ⊗ B`: `m ⊗ a ↦ ∑ m₀ ⊗ (f(m₁) * kernelProj a)`. -/
theorem coe_toInducedHom_tmul (m : M) (a : SplitKernel.kernel f) :
    letI := inflatedKernelTensor f s hs M
    (toInducedHom f s hs M (m ⊗ₜ[k] a) : M ⊗[k] B) =
      LinearMap.lTensor M
        (LinearMap.mulRight k (kernelProj f s hs a) ∘ₗ f.hom.toLinearMap)
        (Comodule.coact (R := k) (C := D) m) := by
  let _ := inflatedKernelTensor f s hs M
  let _ : Comodule k D (M ⊗[k] SplitKernel.kernel f) := Comodule.Corestrict s.hom.toCoalgHom
  rw [toInducedHom, Comodule.coe_inducedLift_apply]
  have hev : (evalKernelHom f s hs M).toLinearMap =
      Comodule.cofreeCounit k (SplitKernel.kernel f) M := rfl
  rw [hev]
  have hcoact : Comodule.coact (R := k) (C := B) (m ⊗ₜ[k] a) =
      Comodule.tensorCombine (R := k) (C := B) (M := M) (N := SplitKernel.kernel f)
        (TensorProduct.map LinearMap.id f.hom.toCoalgHom.toLinearMap
          (Comodule.coact (R := k) (C := D) m) ⊗ₜ[k] SplitKernel.coactAlgHom f s hs a) :=
    let _ : Comodule k B M := Comodule.Corestrict f.hom.toCoalgHom
    let _ := SplitKernel.comoduleAlgebra f s hs
    Comodule.tensorCoact_tmul (R := k) (C := B) m a
  rw [hcoact]
  have hkp := LinearMap.congr_fun (kernelProj_toLinearMap f s hs) a
  generalize Comodule.coact (R := k) (C := D) m = u
  induction u with
  | tmul m₀ d₀ =>
    rw [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.lTensor_tmul, LinearMap.comp_apply,
      LinearMap.mulRight_apply, ← AlgHom.toLinearMap_apply (kernelProj f s hs) a, hkp]
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
    generalize SplitKernel.coactAlgHom f s hs a = v
    induction v with
    | tmul a₀ b₀ =>
      simp [Comodule.cofreeCounit_tmul, TensorProduct.smul_tmul, TensorProduct.tmul_smul]
    | add v₁ v₂ hv₁ hv₂ =>
      simp only [TensorProduct.tmul_add, map_add, mul_add, hv₁, hv₂]
  | add u₁ u₂ hu₁ hu₂ =>
    simp only [TensorProduct.add_tmul, map_add, hu₁, hu₂]

omit hs in
/-- Inverse linear map `Ind_s M →ₗ[k] M ⊗ A` obtained by restricting the `B` factor to `A`. -/
def fromInducedLinear :
    Comodule.induced s.hom.toCoalgHom M →ₗ[k] M ⊗[k] SplitKernel.kernel f :=
  (quotientMap f).hom.toLinearMap.lTensor M ∘ₗ (Comodule.induced s.hom.toCoalgHom M).subtype

omit hs in
/-- Evaluation of `fromInducedLinear` on an induced tensor. -/
@[simp]
theorem fromInducedLinear_apply (t : Comodule.induced s.hom.toCoalgHom M) :
    fromInducedLinear f s M t = (quotientMap f).hom.toLinearMap.lTensor M t.val := by
  simp [fromInducedLinear]

/-- Right inverse identity `(toInducedHom) ∘ (fromInducedLinear) = id`. -/
theorem toInducedHom_comp_fromInducedLinear :
    letI := inflatedKernelTensor f s hs M
    (toInducedHom f s hs M).toLinearMap ∘ₗ fromInducedLinear f s M = LinearMap.id := by
  let _ := inflatedKernelTensor f s hs M
  ext t
  simp only [LinearMap.comp_apply, LinearMap.id_apply, Comodule.Hom.coe_toLinearMap]
  rw [fromInducedLinear_apply]
  change (toInducedHom f s hs M ((quotientMap f).hom.toLinearMap.lTensor M t.val) : M ⊗[k] B) =
    t.val
  let Φ : (M ⊗[k] D) ⊗[k] B →ₗ[k] M ⊗[k] B :=
    (LinearMap.mul' k B ∘ₗ
      TensorProduct.map f.hom.toLinearMap
        ((kernelProj f s hs).toLinearMap ∘ₗ (quotientMap f).hom.toLinearMap)).lTensor M ∘ₗ
      (TensorProduct.assoc k M D B).toLinearMap
  have hLHS (z : M ⊗[k] B) :
      Φ ((Comodule.coact (R := k) (C := D) (M := M)).rTensor B z) =
        (toInducedHom f s hs M ((quotientMap f).hom.toLinearMap.lTensor M z) : M ⊗[k] B) := by
    induction z with
    | tmul m b =>
      rw [LinearMap.lTensor_tmul, coe_toInducedHom_tmul, LinearMap.rTensor_tmul]
      generalize Comodule.coact (R := k) (C := D) m = u
      induction u with
      | tmul m₀ d₀ => rfl
      | add u₁ u₂ hu₁ hu₂ => simp only [TensorProduct.add_tmul, map_add, hu₁, hu₂]
    | add z₁ z₂ hz₁ hz₂ =>
      simp only [map_add, AddMemClass.coe_add, hz₁, hz₂]
  have hRHS (z : M ⊗[k] B) :
      Φ ((TensorProduct.assoc k M D B).symm
        (((s.hom.toCoalgHom : B →ₗ[k] D).rTensor B ∘ₗ Coalgebra.comul).lTensor M z)) = z := by
    induction z with
    | tmul m b =>
      have hfac := mul_section_kernelProj_comul f s hs b
      conv_rhs => rw [← hfac]
      simp only [Φ, LinearMap.lTensor_tmul, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.apply_symm_apply]
      generalize Coalgebra.comul (R := k) b = w
      induction w with
      | tmul b₁ b₂ => rfl
      | add w₁ w₂ hw₁ hw₂ => simp only [TensorProduct.tmul_add, map_add, hw₁, hw₂]
    | add z₁ z₂ hz₁ hz₂ => simp only [map_add, hz₁, hz₂]
  have heq := congrArg Φ ((Comodule.mem_induced_iff s.hom.toCoalgHom).mp t.property)
  exact (hLHS t.val).symm.trans (heq.trans (hRHS t.val))

/-- Left inverse identity `(fromInducedLinear) ∘ (toInducedHom) = id`. -/
theorem fromInducedLinear_comp_toInducedHom :
    letI := inflatedKernelTensor f s hs M
    fromInducedLinear f s M ∘ₗ (toInducedHom f s hs M).toLinearMap = LinearMap.id := by
  let _ := inflatedKernelTensor f s hs M
  refine TensorProduct.ext' fun m a => ?_
  simp only [LinearMap.comp_apply, LinearMap.id_apply, Comodule.Hom.coe_toLinearMap]
  rw [fromInducedLinear_apply, coe_toInducedHom_tmul, ← LinearMap.lTensor_comp_apply]
  have hcomp : (quotientMap f).hom.toLinearMap ∘ₗ
      (LinearMap.mulRight k (kernelProj f s hs a) ∘ₗ f.hom.toLinearMap) =
      LinearMap.smulRight (Coalgebra.counit (R := k) (A := D)) a := by
    ext d
    have hqf := AlgHom.congr_fun (quotientMap_comp_eval f) d
    have hqkp := AlgHom.congr_fun (quotientMap_comp_kernelProj f s hs) a
    simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.smulRight_apply]
    change ((quotientMap f).hom.toAlgHom.comp f.hom.toAlgHom) d *
      ((quotientMap f).hom.toAlgHom.comp (kernelProj f s hs)) a = Coalgebra.counit d • a
    rw [hqf, hqkp, AlgHom.comp_apply, Algebra.ofId_apply, Bialgebra.counitAlgHom_apply,
      AlgHom.id_apply, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  rw [hcomp]
  have hcounit := LinearMap.congr_fun
    (Comodule.lTensor_counit_comp_coact (R := k) (C := D) (M := M)) m
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply] at hcounit
  have hsmul : (LinearMap.smulRight (Coalgebra.counit (R := k) (A := D)) a).lTensor M =
      (TensorProduct.mk k M (SplitKernel.kernel f)).flip a ∘ₗ
        (TensorProduct.rid k M).toLinearMap ∘ₗ
          (Coalgebra.counit (R := k) (A := D)).lTensor M := by
    refine TensorProduct.ext' fun m₀ d₀ => ?_
    simp [TensorProduct.tmul_smul]
  rw [hsmul, LinearMap.comp_apply, LinearMap.comp_apply, hcounit, LinearEquiv.coe_toLinearMap,
    TensorProduct.rid_tmul, one_smul, LinearMap.flip_apply, TensorProduct.mk_apply]

/-- Linear equivalence `(Corestrict f M) ⊗ A ≃ₗ[k] Ind_s M`. -/
def splitInducedLinearEquiv :
    M ⊗[k] SplitKernel.kernel f ≃ₗ[k] Comodule.induced s.hom.toCoalgHom M := by
  letI := inflatedKernelTensor f s hs M
  exact LinearEquiv.ofLinearMap (toInducedHom f s hs M).toLinearMap (fromInducedLinear f s M)
    (toInducedHom_comp_fromInducedLinear f s hs M)
    (fromInducedLinear_comp_toInducedHom f s hs M)

/-- Evaluation of `(splitInducedLinearEquiv).symm` via `fromInducedLinear`. -/
@[simp]
theorem splitInducedLinearEquiv_symm_apply (t : Comodule.induced s.hom.toCoalgHom M) :
    (splitInducedLinearEquiv f s hs M).symm t =
      (quotientMap f).hom.toLinearMap.lTensor M t.val :=
  fromInducedLinear_apply f s M t

/-- Bundled `B`-comodule isomorphism `(Corestrict f M) ⊗ A ≅ Ind_s M`. -/
def splitInducedIso :
    (letI := inflatedKernelTensor f s hs M
     ComoduleCat.of k B (M ⊗[k] SplitKernel.kernel f)) ≅
      (ComoduleCat.inducedFunctor.{u, u, u, u} s.hom.toCoalgHom).obj (ComoduleCat.of k D M) :=
  letI := inflatedKernelTensor f s hs M
  isoOfEquivariantLinearEquiv (splitInducedLinearEquiv f s hs M)
    (toInducedHom f s hs M).map_coact

end SplitInducedIso

/-! ### Homogeneous-term isomorphisms and termwise injectivity -/

include hs

/-- Diagonal conjugation `D`-coaction on degree-`n` Hochschild cochains of `A = O(K₁)`. -/
@[implicit_reducible] def kernelCochainCoaction :
    (n : ℕ) → Comodule k D (Comodule.Cohomology.cochains k (SplitKernel.kernel f) k n)
  | 0 => Comodule.trivial (R := k) (C := D) (M := k)
  | n + 1 =>
    letI := kernelCochainCoaction n
    letI := conjCoaction f s hs
    Comodule.tensor k D (Comodule.Cohomology.cochains k (SplitKernel.kernel f) k n)
      (SplitKernel.kernel f)

/-- Degree-`n` Hochschild cochains of `SplitKernel.kernel f` bundled as a `D`-comodule
under conjugation. -/
@[implicit_reducible] def kernelCochainTerm (n : ℕ) : ComoduleCat.{u, u, u} k D :=
  letI := kernelCochainCoaction f s hs n
  ComoduleCat.of k D (Comodule.Cohomology.cochains k (SplitKernel.kernel f) k n)

/-- Inflating `kernelCochainCoaction n` along `f : D ⟶ B` matches `cochainCoactLinear`
with `inflatedConjCoactLinear`. -/
theorem cochainCoactLinear_eq_corestrict (n : ℕ) :
    cochainCoactLinear (inflatedConjCoactLinear f s hs) n =
      (letI := kernelCochainCoaction f s hs n
       letI : Comodule k B
         (Comodule.Cohomology.cochains k (SplitKernel.kernel f) k n) :=
         Comodule.Corestrict f.hom.toCoalgHom
       Comodule.coact (R := k) (C := B)
         (M := Comodule.Cohomology.cochains k (SplitKernel.kernel f) k n)) := by
  induction n with
  | zero =>
    apply LinearMap.ext
    intro r
    simp only [cochainCoactLinear, LinearMap.flip_apply, TensorProduct.mk_apply]
    change r ⊗ₜ[k] (1 : B) =
      TensorProduct.map LinearMap.id f.hom.toCoalgHom.toLinearMap (r ⊗ₜ[k] (1 : D))
    simp
  | succ n ih =>
    refine TensorProduct.ext' fun x a => ?_
    let cN := kernelCochainCoaction f s hs n
    have hpush := LinearMap.congr_fun
      (Comodule.lTensor_comp_tensorCombine (R := k)
        (M := Comodule.Cohomology.cochains k (SplitKernel.kernel f) k n)
        (N := SplitKernel.kernel f) f.hom.toAlgHom)
      (Comodule.coact (R := k) (C := D) (self := cN) x ⊗ₜ[k]
        Comodule.coact (R := k) (C := D) (self := conjCoaction f s hs) a)
    simp only [LinearMap.lTensor_def, LinearMap.comp_apply, TensorProduct.map_tmul] at hpush
    have hinf : TensorProduct.map LinearMap.id f.hom.toAlgHom.toLinearMap
        (Comodule.coact (R := k) (C := D) (self := conjCoaction f s hs) a) =
        inflatedConjCoactLinear f s hs a := by
      simp only [inflatedConjCoactLinear, Comodule.corestrict_coact_apply,
        TensorProduct.map_map, LinearMap.comp_id, LinearMap.comp_apply]
      rfl
    have hx : TensorProduct.map LinearMap.id f.hom.toAlgHom.toLinearMap
        (Comodule.coact (R := k) (C := D) (self := cN) x) =
        cochainCoactLinear (inflatedConjCoactLinear f s hs) n x := by
      rw [ih]
      rfl
    rw [hinf, hx] at hpush
    have hcoact :
        (let _ := kernelCochainCoaction f s hs (n + 1)
         let _ : Comodule k B
           (Comodule.Cohomology.cochains k (SplitKernel.kernel f) k (n + 1)) :=
           Comodule.Corestrict f.hom.toCoalgHom
         Comodule.coact (R := k) (C := B) (x ⊗ₜ[k] a)) =
        TensorProduct.map LinearMap.id f.hom.toAlgHom.toLinearMap
          (Comodule.tensorCombine
            (Comodule.coact (R := k) (C := D) (self := cN) x ⊗ₜ[k]
              Comodule.coact (R := k) (C := D) (self := conjCoaction f s hs) a)) := by
      let _ := cN
      let _ := conjCoaction f s hs
      let _ := kernelCochainCoaction f s hs (n + 1)
      let _ : Comodule k B
        (Comodule.Cohomology.cochains k (SplitKernel.kernel f) k (n + 1)) :=
        Comodule.Corestrict f.hom.toCoalgHom
      rw [Comodule.corestrict_coact_apply, Comodule.tensor_coact, Comodule.tensorCoact_tmul]
      rfl
    exact hpush.symm.trans hcoact.symm

/-- Complete `B`-equivariant coordinate shear from `Homogeneous.term k B A n` to
`(Corestrict f (kernelCochainTerm n)) ⊗ A`. -/
def termShearIso (n : ℕ) :
    (letI := SplitKernel.comoduleAlgebra f s hs
     Homogeneous.term k B (SplitKernel.kernel f) n) ≅
      (letI := kernelCochainCoaction f s hs n
       letI := inflatedKernelTensor f s hs
         (Comodule.Cohomology.cochains k (SplitKernel.kernel f) k n)
       ComoduleCat.of k B
         (Comodule.Cohomology.cochains k (SplitKernel.kernel f) k n ⊗[k]
           SplitKernel.kernel f)) := by
  letI := SplitKernel.comoduleAlgebra f s hs
  letI := Homogeneous.termCoaction k B (SplitKernel.kernel f) n
  letI := kernelCochainCoaction f s hs n
  letI := inflatedKernelTensor f s hs
    (Comodule.Cohomology.cochains k (SplitKernel.kernel f) k n)
  refine isoOfEquivariantLinearEquiv (termShearEquiv k (SplitKernel.kernel f) n) ?_
  have hrev := isEquivariant_revEquiv k B (SplitKernel.kernel f) n
  have hshear := isEquivariant_shearEquiv k (SplitKernel.kernel f)
    (isEquivariant_rightShearEquiv f s hs) n
  have hcoactA : Comodule.coact (R := k) (C := B) (M := SplitKernel.kernel f) =
      (SplitKernel.coactAlgHom f s hs).toLinearMap := rfl
  rw [hcoactA] at hrev
  have htgt : tensorCoactOf (cochainCoactLinear (inflatedConjCoactLinear f s hs) n)
      (SplitKernel.coactAlgHom f s hs).toLinearMap =
      Comodule.coact (R := k) (C := B)
        (M := Comodule.Cohomology.cochains k (SplitKernel.kernel f) k n ⊗[k]
          SplitKernel.kernel f) := by
    rw [cochainCoactLinear_eq_corestrict f s hs n, ← hcoactA]
    let _ : Comodule k B (Comodule.Cohomology.cochains k (SplitKernel.kernel f) k n) :=
      Comodule.Corestrict f.hom.toCoalgHom
    exact tensorCoactOf_eq_coact
  rw [htgt] at hshear
  exact hrev.comp hshear

/-- Every term of the split-kernel homogeneous resolution is canonically isomorphic in
`ComoduleCat k B` to cotensor induction from `D` of the degree-`n` Hochschild cochains
of `A = SplitKernel.kernel f` under conjugation. -/
def termInducedIso (n : ℕ) :
    (letI := SplitKernel.comoduleAlgebra f s hs
     Homogeneous.term k B (SplitKernel.kernel f) n) ≅
      (ComoduleCat.inducedFunctor.{u, u, u, u} s.hom.toCoalgHom).obj
        (kernelCochainTerm f s hs n) :=
  letI := kernelCochainCoaction f s hs n
  termShearIso f s hs n ≪≫
    splitInducedIso f s hs (Comodule.Cohomology.cochains k (SplitKernel.kernel f) k n)

/-- When `D` is linearly reductive over `k`, every term of the split-kernel homogeneous
resolution is injective in `ComoduleCat k B`. -/
theorem term_injective_of_linearlyReductive
    (hD : Coalgebra.IsLinearlyReductive.{u, u, u} k D) (n : ℕ) :
    letI := SplitKernel.comoduleAlgebra f s hs
    Injective (Homogeneous.term k B (SplitKernel.kernel f) n) :=
  letI := SplitKernel.comoduleAlgebra f s hs
  Homogeneous.term_injective_of_induced k B (SplitKernel.kernel f) s.hom.toCoalgHom hD
    (kernelCochainTerm f s hs n) n (termInducedIso f s hs n)

end Field

end ExoticS4.ArcGroup.Reduction.SplitInduced
