/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ExoticS4.Lib.ArcGroup.ProjectiveQuotientJets
public import ExoticS4.Lib.ArcGroup.Reduction.RankTwoArcCohomology
public import ExoticS4.Lib.ArcGroup.Unipotent.LowDegree
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.InnerConjugation
public import TauCeti.Algebra.AlgebraicGroup.Hopf.Conjugation.Coaction
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Exact
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Tensor
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Comodule
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.Tactic.Group
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import TauCeti.Algebra.Coalgebra.Subcomodule.Quotient
import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Primitive
import TauCeti.LinearAlgebra.TensorProduct.Intersection
import TauCeti.LinearAlgebra.TensorProduct.Quotient

/-!
# Kernel triviality for the projective arc quotient

In X §7, lines 4796–4826, once the coordinate morphism `f : O(L⁺PGL₂) ⟶ P` of
`ν : Spec P → L⁺PGL₂` is faithfully flat, its scheme-theoretic kernel `N = Spec O(N)`
is a normal closed subgroup of `Spec P`. This file establishes the three algebraic steps
that kill `N` and turn `f` into an isomorphism of commutative Hopf algebras:

1. **Adjoint coaction on kernel primitives:** the right conjugation coaction of `P`
   preserves `kernelHopfIdeal f`, descends to `O(N) → O(N) ⊗ P`, restricts to
   `PrimitiveFunctions k O(N)`, and is trivial on `O(N)` so by
   `IsShortExact.coinvariants_eq_range` it lands in `PrimitiveFunctions k O(N) ⊗ range f`,
   making `PrimitiveFunctions k O(N)` a rational `H`-comodule.
2. **Explicit 5-term inflation–restriction sequence on Hochschild cochains:**
   `0 → Prim(H) → Prim(P) → Prim(O(N))^H → H²(H, k)` is exact, proved directly on
   Hochschild cochains via `kernelPairTensorEquiv` and faithful flatness (no spectral
   sequence needed). When `H²(H, k) = 0` and `Prim(P) = 0`, we deduce `Prim(O(N))^H = 0`.
3. **Kernel triviality and Hopf-algebra isomorphism `PGL2Arc k ≅ P`:** when the constant
   torus acts trivially on `Prim(O(N))`, `projectiveLoop_coact_eq_tmul_one_of_constant_torus`
   gives `Prim(O(N)) = Prim(O(N))^{PGL2Arc k} = 0`. For a unipotent (including pro-unipotent)
   kernel `O(N)`, vanishing of `Prim(O(N))` forces `HopfIdeal.augmentation k O(N) = ⊥`,
   hence `kernelHopfIdeal f = HopfIdeal.augmentation k P`, `range f = ⊤`, and
   `CommHopfAlgCat.of k (PGL2Arc k) ≅ P`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Matrix TauCeti WithConv
open _root_.CommHopfAlgCat TauCeti.CommHopfAlgCat TauCeti.HopfAlgebra
open ExoticS4.ArcGroup.Unipotent
open scoped MatrixGroups PowerSeries TensorProduct

namespace ExoticS4.ArcGroup

universe u

/-! ### Laws of the right conjugation coaction -/

section ConjugationCoaction

variable {R : Type*} {H : Type*} [CommSemiring R] [CommSemiring H] [_root_.HopfAlgebra R H]

/-- Evaluation of the conjugation coaction against an algebra map `ψ` out of the tensor square:
it conjugates the first restriction of `ψ` by the inverse of the second. -/
private theorem comp_conjugationCoactAlgHom {A : Type*} [CommSemiring A] [Algebra R A]
    (ψ : H ⊗[R] H →ₐ[R] A) :
    ψ.comp (conjugationCoactAlgHom R H) =
      ((toConv (ψ.comp Algebra.TensorProduct.includeRight))⁻¹ *
        toConv (ψ.comp Algebra.TensorProduct.includeLeft) *
        toConv (ψ.comp Algebra.TensorProduct.includeRight)).ofConv := by
  apply toConv_injective
  rw [toConv_ofConv, ← BialgHom.twoSidedTranslationCoactAlgHom_id,
    BialgHom.toConv_comp_twoSidedTranslationCoactAlgHom, BialgHom.mapDomain_id,
    MonoidHom.id_apply]

/-- The identity element acts trivially: the right counit law of the conjugation coaction. -/
private theorem map_counitAlgHom_comp_conjugationCoactAlgHom :
    (Algebra.TensorProduct.map (AlgHom.id R H) (Bialgebra.counitAlgHom R H)).comp
        (conjugationCoactAlgHom R H) =
      Algebra.TensorProduct.includeLeft := by
  have hone : toConv ((Algebra.TensorProduct.map (AlgHom.id R H)
      (Bialgebra.counitAlgHom R H)).comp Algebra.TensorProduct.includeRight) =
      (1 : WithConv (H →ₐ[R] H ⊗[R] R)) := by
    apply ofConv_injective
    ext p
    simp only [AlgHom.coe_comp, Function.comp_apply, Algebra.TensorProduct.includeRight_apply,
      Algebra.TensorProduct.map_tmul, map_one, AlgHom.convOne_apply,
      Algebra.TensorProduct.algebraMap_apply, Bialgebra.counitAlgHom_apply]
    rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, smul_eq_mul, mul_one]
  rw [comp_conjugationCoactAlgHom, hone, inv_one, one_mul, mul_one,
    Algebra.TensorProduct.map_comp_includeLeft, AlgHom.comp_id, ofConv_toConv]

/-- The action-associativity law of the conjugation coaction: conjugating by `g₁` and then by `g₂`
is conjugating by `g₁ * g₂`. -/
private theorem assoc_comp_map_conjugationCoactAlgHom :
    (Algebra.TensorProduct.assoc R R R H H H).toAlgHom.comp
        ((Algebra.TensorProduct.map (conjugationCoactAlgHom R H) (AlgHom.id R H)).comp
          (conjugationCoactAlgHom R H)) =
      (Algebra.TensorProduct.map (AlgHom.id R H) (Bialgebra.comulAlgHom R H)).comp
        (conjugationCoactAlgHom R H) := by
  set assoc := (Algebra.TensorProduct.assoc R R R H H H).toAlgHom
  -- The acted-on point `x` and the two acting points `g₁`, `g₂` of the triple tensor algebra.
  let x : WithConv (H →ₐ[R] H ⊗[R] (H ⊗[R] H)) := toConv Algebra.TensorProduct.includeLeft
  let g₁ : WithConv (H →ₐ[R] H ⊗[R] (H ⊗[R] H)) :=
    toConv (Algebra.TensorProduct.includeRight.comp Algebra.TensorProduct.includeLeft)
  let g₂ : WithConv (H →ₐ[R] H ⊗[R] (H ⊗[R] H)) :=
    toConv (Algebra.TensorProduct.includeRight.comp Algebra.TensorProduct.includeRight)
  have hx : toConv ((assoc.comp Algebra.TensorProduct.includeLeft).comp
      Algebra.TensorProduct.includeLeft) = x := by
    apply congrArg toConv
    ext h
    simp [assoc, Algebra.TensorProduct.one_def]
  have hg₁ : toConv ((assoc.comp Algebra.TensorProduct.includeLeft).comp
      Algebra.TensorProduct.includeRight) = g₁ := by
    apply congrArg toConv
    ext h
    simp [assoc]
  have hg₂ : toConv ((assoc.comp (Algebra.TensorProduct.map (conjugationCoactAlgHom R H)
      (AlgHom.id R H))).comp Algebra.TensorProduct.includeRight) = g₂ := by
    apply congrArg toConv
    ext h
    simp [assoc, Algebra.TensorProduct.one_def]
  have hleft : (assoc.comp (Algebra.TensorProduct.map (conjugationCoactAlgHom R H)
      (AlgHom.id R H))).comp Algebra.TensorProduct.includeLeft =
      (assoc.comp Algebra.TensorProduct.includeLeft).comp (conjugationCoactAlgHom R H) := by
    rw [AlgHom.comp_assoc, Algebra.TensorProduct.map_comp_includeLeft, AlgHom.comp_assoc]
  have hcomul : toConv ((Algebra.TensorProduct.map (AlgHom.id R H)
      (Bialgebra.comulAlgHom R H)).comp Algebra.TensorProduct.includeRight) = g₁ * g₂ := by
    rw [Algebra.TensorProduct.map_comp_includeRight, AlgHom.toConv_comp_comulAlgHom]
  have hmapLeft : (Algebra.TensorProduct.map (AlgHom.id R H)
      (Bialgebra.comulAlgHom R H)).comp Algebra.TensorProduct.includeLeft =
      (Algebra.TensorProduct.includeLeft : H →ₐ[R] H ⊗[R] (H ⊗[R] H)) := by
    rw [Algebra.TensorProduct.map_comp_includeLeft, AlgHom.comp_id]
  rw [← AlgHom.comp_assoc, comp_conjugationCoactAlgHom,
    comp_conjugationCoactAlgHom, hleft, comp_conjugationCoactAlgHom, toConv_ofConv, hx, hg₁, hg₂,
    hcomul, hmapLeft]
  apply congrArg ofConv
  rw [toConv_ofConv]
  -- Conjugating by `g₁` and then by `g₂` is conjugating by `g₁ * g₂`, in any group.
  have conj_conj {G : Type _} [Group G] (x a b : G) :
      b⁻¹ * (a⁻¹ * x * a) * b = (a * b)⁻¹ * x * (a * b) := by
    group
  exact conj_conj x g₁ g₂

end ConjugationCoaction

/-! ### Part 1: Adjoint coaction on kernel primitives -/

section AdjointCoaction

variable {k : Type u} [Field k]

/-- On points, a primitive element is additive under convolution multiplication. -/
private theorem convMul_apply_of_isPrimitive {A B : Type*} [CommRing A] [HopfAlgebra k A]
    [CommRing B] [Algebra k B] (g₁ g₂ : WithConv (A →ₐ[k] B)) {v : A}
    (hv : Bialgebra.IsPrimitiveElem k v) :
    (g₁ * g₂).ofConv v = g₁.ofConv v + g₂.ofConv v := by
  rw [AlgHom.convMul_apply, hv.comul_eq_tmul_add_tmul, map_add,
    Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul,
    map_one, map_one, one_mul, mul_one, add_comm]

/-- On points, a primitive element changes sign under convolution inversion. -/
private theorem convInv_apply_of_isPrimitive {A B : Type*} [CommRing A] [HopfAlgebra k A]
    [CommRing B] [Algebra k B] (g : WithConv (A →ₐ[k] B)) {v : A}
    (hv : Bialgebra.IsPrimitiveElem k v) :
    g⁻¹.ofConv v = -g.ofConv v := by
  rw [WithConv.algHom_inv_apply, hv.antipode_eq_neg, map_neg]

/-- Every primitive element of a commutative Hopf algebra is invariant under the
self-conjugation coaction. -/
theorem conjugationCoactAlgHom_eq_tmul_one_of_isPrimitive {A : Type u} [CommRing A]
    [HopfAlgebra k A] {v : A} (hv : Bialgebra.IsPrimitiveElem k v) :
    conjugationCoactAlgHom k A v = v ⊗ₜ[k] (1 : A) := by
  have h := AlgHom.congr_fun
    (productMap_comp_conjugationCoactAlgHom (R := k) (H := A)
      (toConv (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A))
      (toConv (Algebra.TensorProduct.includeRight : A →ₐ[k] A ⊗[k] A))) v
  have hprod : Algebra.TensorProduct.productMap
      (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A)
      (Algebra.TensorProduct.includeRight : A →ₐ[k] A ⊗[k] A) = AlgHom.id k (A ⊗[k] A) :=
    Algebra.TensorProduct.lift_includeLeft_includeRight
  rw [ofConv_toConv, ofConv_toConv, hprod, AlgHom.id_comp] at h
  rw [h, convMul_apply_of_isPrimitive _ _ hv, convMul_apply_of_isPrimitive _ _ hv,
    convInv_apply_of_isPrimitive _ hv, ofConv_toConv, ofConv_toConv,
    Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply]
  abel

variable {H P N : _root_.CommHopfAlgCat.{u} k} {f : H ⟶ P} {q : P ⟶ N}

/-- The right conjugation coaction of `P` sends `ker q` into `ker (q ⊗ id_P)`. -/
private theorem ker_le_ker_map_q_id_comp_conjugationCoactAlgHom (h : IsShortExact f q) :
    RingHom.ker q.hom.toAlgHom.toRingHom ≤
      RingHom.ker ((Algebra.TensorProduct.map q.hom.toAlgHom (AlgHom.id k P)).comp
        (conjugationCoactAlgHom k P)).toRingHom := by
  intro x hx
  rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  let ψ : P ⊗[k] P →ₐ[k] N ⊗[k] P := Algebra.TensorProduct.map q.hom.toAlgHom (AlgHom.id k P)
  have hcomp := AlgHom.congr_fun (comp_conjugationCoactAlgHom (R := k) (H := P) ψ) x
  rw [hcomp]
  let A : CommAlgCat.{u} k := CommAlgCat.of k (N ⊗[k] P)
  let g : HopfAlgebra.points (R := k) (H := P) A :=
    toConv (ψ.comp Algebra.TensorProduct.includeRight)
  let n : HopfAlgebra.points (R := k) (H := P) A :=
    toConv (ψ.comp Algebra.TensorProduct.includeLeft)
  have hn : n ∈ quotientPointsSubgroup P (kernelHopfIdeal f) A := by
    rw [mem_quotientPointsSubgroup_iff]
    intro y hy
    have hq0 : q.hom y = 0 := by
      have : y ∈ RingHom.ker q.hom.toAlgHom.toRingHom := by
        rw [h.ker_eq]
        exact HopfIdeal.mem_toIdeal.mpr hy
      exact RingHom.mem_ker.mp this
    simp [n, ψ, hq0]
  have hnorm : (quotientPointsSubgroup P (kernelHopfIdeal f) A).Normal :=
    quotientPointsSubgroup_normal P (kernelHopfIdeal f) (isNormal_kernelHopfIdeal f) A
  have hconj : g⁻¹ * n * g ∈ quotientPointsSubgroup P (kernelHopfIdeal f) A := by
    simpa [mul_assoc] using hnorm.conj_mem n hn g⁻¹
  rw [mem_quotientPointsSubgroup_iff] at hconj
  exact hconj x (HopfIdeal.mem_toIdeal.mp (h.ker_eq ▸ hx))

/-- The descended adjoint coaction `O(N) →ₐ[k] O(N) ⊗[k] P` induced by right conjugation
of `P` on the normal closed subgroup `N`. -/
def adjointKernelCoactP (h : IsShortExact f q) : N →ₐ[k] N ⊗[k] P :=
  (Ideal.Quotient.liftₐ (RingHom.ker (q.hom.toAlgHom : P →+* N))
    ((Algebra.TensorProduct.map q.hom.toAlgHom (AlgHom.id k P)).comp
      (conjugationCoactAlgHom k P))
    (by
      intro a ha
      exact RingHom.mem_ker.mp (ker_le_ker_map_q_id_comp_conjugationCoactAlgHom h ha))).comp
    (Ideal.quotientKerAlgEquivOfSurjective (f := q.hom.toAlgHom)
      (by exact h.surjective)).symm.toAlgHom

@[simp]
theorem adjointKernelCoactP_apply (h : IsShortExact f q) (x : P) :
    adjointKernelCoactP h (q.hom x) =
      Algebra.TensorProduct.map q.hom.toAlgHom (AlgHom.id k P)
        (conjugationCoactAlgHom k P x) := by
  have hsurj : Function.Surjective q.hom.toAlgHom := h.surjective
  have he : (Ideal.quotientKerAlgEquivOfSurjective (f := q.hom.toAlgHom) hsurj).symm
      (q.hom x) = Ideal.Quotient.mk (RingHom.ker (q.hom.toAlgHom : P →+* N)) x := by
    apply (Ideal.quotientKerAlgEquivOfSurjective (f := q.hom.toAlgHom) hsurj).injective
    rw [AlgEquiv.apply_symm_apply]
    rfl
  unfold adjointKernelCoactP
  rw [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, he]
  rfl

/-- Composing `adjointKernelCoactP` with `id ⊗ q` recovers self-conjugation of `N`. -/
theorem map_id_q_comp_adjointKernelCoactP (h : IsShortExact f q) :
    (Algebra.TensorProduct.map (AlgHom.id k N) q.hom.toAlgHom).comp (adjointKernelCoactP h) =
      conjugationCoactAlgHom k N := by
  ext v
  obtain ⟨x, rfl⟩ := h.surjective v
  rw [AlgHom.comp_apply, adjointKernelCoactP_apply]
  have h1 : (Algebra.TensorProduct.map (AlgHom.id k N) q.hom.toAlgHom).comp
      (Algebra.TensorProduct.map q.hom.toAlgHom (AlgHom.id k P)) =
      Algebra.TensorProduct.map q.hom.toAlgHom q.hom.toAlgHom := by
    ext <;> simp
  rw [← AlgHom.comp_apply, h1]
  have hnat : (Algebra.TensorProduct.map q.hom.toAlgHom q.hom.toAlgHom).comp
      (conjugationCoactAlgHom k P) =
      (conjugationCoactAlgHom k N).comp q.hom.toAlgHom := by
    rw [comp_conjugationCoactAlgHom, Algebra.TensorProduct.map_comp_includeLeft,
      Algebra.TensorProduct.map_comp_includeRight]
    apply WithConv.toConv_injective
    simp only [toConv_ofConv]
    have hpre : BialgHom.mapDomain q.hom (toConv (conjugationCoactAlgHom k N)) =
        toConv ((conjugationCoactAlgHom k N).comp q.hom.toAlgHom) := by
      rw [BialgHom.mapDomain_apply, ofConv_toConv]
    rw [← hpre, toConv_conjugationCoactAlgHom, map_mul, map_mul, map_inv]
    have hR : toConv ((Algebra.TensorProduct.includeRight : N →ₐ[k] N ⊗[k] N).comp q.hom.toAlgHom) =
        BialgHom.mapDomain q.hom
          (toConv (Algebra.TensorProduct.includeRight : N →ₐ[k] N ⊗[k] N)) := by
      apply ofConv_injective; ext a; simp [BialgHom.mapDomain_apply]
    have hL : toConv ((Algebra.TensorProduct.includeLeft : N →ₐ[k] N ⊗[k] N).comp q.hom.toAlgHom) =
        BialgHom.mapDomain q.hom
          (toConv (Algebra.TensorProduct.includeLeft : N →ₐ[k] N ⊗[k] N)) := by
      apply ofConv_injective; ext a; simp [BialgHom.mapDomain_apply]
    rw [hR, hL]
  exact AlgHom.congr_fun hnat x

/-- The descended adjoint coaction satisfies the right counit law. -/
theorem map_counit_comp_adjointKernelCoactP (h : IsShortExact f q) :
    (Algebra.TensorProduct.map (AlgHom.id k N) (Bialgebra.counitAlgHom k P)).comp
        (adjointKernelCoactP h) =
      Algebra.TensorProduct.includeLeft := by
  ext v
  obtain ⟨x, rfl⟩ := h.surjective v
  rw [AlgHom.comp_apply, adjointKernelCoactP_apply]
  have h1 : (Algebra.TensorProduct.map (AlgHom.id k N) (Bialgebra.counitAlgHom k P)).comp
      (Algebra.TensorProduct.map q.hom.toAlgHom (AlgHom.id k P)) =
      (Algebra.TensorProduct.map q.hom.toAlgHom (AlgHom.id k k)).comp
        (Algebra.TensorProduct.map (AlgHom.id k P) (Bialgebra.counitAlgHom k P)) := by
    ext <;> simp
  rw [← AlgHom.comp_apply, h1, AlgHom.comp_apply,
    ← AlgHom.comp_apply (Algebra.TensorProduct.map (AlgHom.id k P) (Bialgebra.counitAlgHom k P)),
    map_counitAlgHom_comp_conjugationCoactAlgHom]
  simp

/-- The descended adjoint coaction satisfies coassociativity with `Δ_P`. -/
theorem assoc_comp_map_adjointKernelCoactP (h : IsShortExact f q) :
    (Algebra.TensorProduct.assoc k k k N P P).toAlgHom.comp
        ((Algebra.TensorProduct.map (adjointKernelCoactP h) (AlgHom.id k P)).comp
          (adjointKernelCoactP h)) =
      (Algebra.TensorProduct.map (AlgHom.id k N) (Bialgebra.comulAlgHom k P)).comp
        (adjointKernelCoactP h) := by
  ext v
  obtain ⟨x, rfl⟩ := h.surjective v
  have h1 : (Algebra.TensorProduct.map (adjointKernelCoactP h) (AlgHom.id k P)).comp
      (Algebra.TensorProduct.map q.hom.toAlgHom (AlgHom.id k P)) =
      (Algebra.TensorProduct.map (Algebra.TensorProduct.map q.hom.toAlgHom (AlgHom.id k P))
        (AlgHom.id k P)).comp
        (Algebra.TensorProduct.map (conjugationCoactAlgHom k P) (AlgHom.id k P)) := by
    apply Algebra.TensorProduct.ext'
    intro a b
    simp
  have h2 : (Algebra.TensorProduct.assoc k k k N P P).toAlgHom.comp
      (Algebra.TensorProduct.map (Algebra.TensorProduct.map q.hom.toAlgHom (AlgHom.id k P))
        (AlgHom.id k P)) =
      (Algebra.TensorProduct.map q.hom.toAlgHom (AlgHom.id k (P ⊗[k] P))).comp
        (Algebra.TensorProduct.assoc k k k P P P).toAlgHom := by
    apply Algebra.TensorProduct.ext'
    intro ab c
    induction ab with
    | tmul a b => simp
    | add y z hy hz =>
      simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, TensorProduct.add_tmul,
        map_add] at hy hz ⊢
      rw [hy, hz]
  have h3 : (Algebra.TensorProduct.map (AlgHom.id k N) (Bialgebra.comulAlgHom k P)).comp
      (Algebra.TensorProduct.map q.hom.toAlgHom (AlgHom.id k P)) =
      (Algebra.TensorProduct.map q.hom.toAlgHom (AlgHom.id k (P ⊗[k] P))).comp
        (Algebra.TensorProduct.map (AlgHom.id k P) (Bialgebra.comulAlgHom k P)) := by
    ext <;> simp
  have hca := AlgHom.congr_fun (assoc_comp_map_conjugationCoactAlgHom (R := k) (H := P)) x
  simp only [AlgHom.comp_apply] at hca ⊢
  rw [adjointKernelCoactP_apply,
    ← AlgHom.comp_apply (Algebra.TensorProduct.map (adjointKernelCoactP h) _), h1,
    AlgHom.comp_apply, ← AlgHom.comp_apply (Algebra.TensorProduct.assoc k k k N P P).toAlgHom,
    h2, AlgHom.comp_apply, hca,
    ← AlgHom.comp_apply _ (Algebra.TensorProduct.map (AlgHom.id k P) _), ← h3, AlgHom.comp_apply]

/-- Multiplication of the `P`-factors in `(N ⊗ P) ⊗ (N ⊗ P) → (N ⊗ N) ⊗ P`. -/
private def mulRightFactor (A B : Type u) [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] :
    (A ⊗[k] B) ⊗[k] (A ⊗[k] B) →ₐ[k] (A ⊗[k] A) ⊗[k] B :=
  Algebra.TensorProduct.lift
    (Algebra.TensorProduct.lift
      (Algebra.TensorProduct.includeLeft.comp Algebra.TensorProduct.includeLeft)
      Algebra.TensorProduct.includeRight (fun _ _ ↦ Commute.all _ _))
    (Algebra.TensorProduct.lift
      (Algebra.TensorProduct.includeLeft.comp Algebra.TensorProduct.includeRight)
      Algebra.TensorProduct.includeRight (fun _ _ ↦ Commute.all _ _))
    (fun _ _ ↦ Commute.all _ _)

/-- `adjointKernelCoactP` is a coalgebra homomorphism relative to `P`: conjugation by each point
is a group homomorphism of `N`. -/
private theorem map_comul_id_comp_adjointKernelCoactP (h : IsShortExact f q) :
    (Algebra.TensorProduct.map (Bialgebra.comulAlgHom k N) (AlgHom.id k P)).comp
        (adjointKernelCoactP h) =
      (mulRightFactor (k := k) N P).comp
        ((Algebra.TensorProduct.map (adjointKernelCoactP h) (adjointKernelCoactP h)).comp
          (Bialgebra.comulAlgHom k N)) := by
  ext v
  obtain ⟨x, rfl⟩ := h.surjective v
  let T := (N ⊗[k] N) ⊗[k] P
  let x₁ : WithConv (P →ₐ[k] T) :=
    toConv ((Algebra.TensorProduct.includeLeft.comp Algebra.TensorProduct.includeLeft).comp
      q.hom.toAlgHom)
  let x₂ : WithConv (P →ₐ[k] T) :=
    toConv ((Algebra.TensorProduct.includeLeft.comp Algebra.TensorProduct.includeRight).comp
      q.hom.toAlgHom)
  let g : WithConv (P →ₐ[k] T) := toConv Algebra.TensorProduct.includeRight
  have hLHS : ((Algebra.TensorProduct.map (Bialgebra.comulAlgHom k N) (AlgHom.id k P)).comp
      ((adjointKernelCoactP h).comp q.hom.toAlgHom)) x = (g⁻¹ * (x₁ * x₂) * g).ofConv x := by
    have hcomp : (Algebra.TensorProduct.map (Bialgebra.comulAlgHom k N) (AlgHom.id k P)).comp
        ((adjointKernelCoactP h).comp q.hom.toAlgHom) =
        ((Algebra.TensorProduct.map (Bialgebra.comulAlgHom k N) (AlgHom.id k P)).comp
          (Algebra.TensorProduct.map q.hom.toAlgHom (AlgHom.id k P))).comp
          (conjugationCoactAlgHom k P) := by
      ext a; simp
    rw [hcomp, comp_conjugationCoactAlgHom]
    have hleft : toConv (((Algebra.TensorProduct.map (Bialgebra.comulAlgHom k N)
        (AlgHom.id k P)).comp (Algebra.TensorProduct.map q.hom.toAlgHom (AlgHom.id k P))).comp
        Algebra.TensorProduct.includeLeft) = x₁ * x₂ := by
      apply ofConv_injective
      ext a
      rw [AlgHom.convMul_apply]
      have hlift : Algebra.TensorProduct.lift x₁.ofConv x₂.ofConv (fun _ _ ↦ Commute.all _ _) =
          (Algebra.TensorProduct.includeLeft : N ⊗[k] N →ₐ[k] T).comp
            (Algebra.TensorProduct.map q.hom.toAlgHom q.hom.toAlgHom) := by
        ext <;> simp [x₁, x₂]
      rw [hlift]
      have hq : Algebra.TensorProduct.map q.hom.toAlgHom q.hom.toAlgHom
          (Coalgebra.comul (R := k) a) = Coalgebra.comul (R := k) (q.hom a) :=
        CoalgHomClass.map_comp_comul_apply q.hom a
      simp only [AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply,
        Algebra.TensorProduct.map_tmul, AlgHom.id_apply, BialgHom.coe_toAlgHom,
        Bialgebra.comulAlgHom_apply, hq]
    have hright : toConv (((Algebra.TensorProduct.map (Bialgebra.comulAlgHom k N)
        (AlgHom.id k P)).comp (Algebra.TensorProduct.map q.hom.toAlgHom (AlgHom.id k P))).comp
        Algebra.TensorProduct.includeRight) = g := by
      apply ofConv_injective; ext a; simp [g]
    rw [hleft, hright]
  have hRHS : ((mulRightFactor (k := k) N P).comp
      ((Algebra.TensorProduct.map (adjointKernelCoactP h) (adjointKernelCoactP h)).comp
        ((Bialgebra.comulAlgHom k N).comp q.hom.toAlgHom))) x =
      ((g⁻¹ * x₁ * g) * (g⁻¹ * x₂ * g)).ofConv x := by
    let φ₁ : N ⊗[k] P →ₐ[k] T :=
      (mulRightFactor (k := k) N P).comp Algebra.TensorProduct.includeLeft
    let φ₂ : N ⊗[k] P →ₐ[k] T :=
      (mulRightFactor (k := k) N P).comp Algebra.TensorProduct.includeRight
    have hφ₁ : φ₁.comp ((adjointKernelCoactP h).comp q.hom.toAlgHom) = (g⁻¹ * x₁ * g).ofConv := by
      have hc : φ₁.comp ((adjointKernelCoactP h).comp q.hom.toAlgHom) =
          (φ₁.comp (Algebra.TensorProduct.map q.hom.toAlgHom (AlgHom.id k P))).comp
            (conjugationCoactAlgHom k P) := by ext a; simp
      rw [hc, comp_conjugationCoactAlgHom]
      have hl : toConv ((φ₁.comp (Algebra.TensorProduct.map q.hom.toAlgHom (AlgHom.id k P))).comp
          Algebra.TensorProduct.includeLeft) = x₁ := by
        apply ofConv_injective; ext a; simp [φ₁, mulRightFactor, x₁]
      have hr : toConv ((φ₁.comp (Algebra.TensorProduct.map q.hom.toAlgHom (AlgHom.id k P))).comp
          Algebra.TensorProduct.includeRight) = g := by
        apply ofConv_injective; ext a
        simp [φ₁, mulRightFactor, g, T, Algebra.TensorProduct.one_def]
      rw [hl, hr]
    have hφ₂ : φ₂.comp ((adjointKernelCoactP h).comp q.hom.toAlgHom) = (g⁻¹ * x₂ * g).ofConv := by
      have hc : φ₂.comp ((adjointKernelCoactP h).comp q.hom.toAlgHom) =
          (φ₂.comp (Algebra.TensorProduct.map q.hom.toAlgHom (AlgHom.id k P))).comp
            (conjugationCoactAlgHom k P) := by ext a; simp
      rw [hc, comp_conjugationCoactAlgHom]
      have hl : toConv ((φ₂.comp (Algebra.TensorProduct.map q.hom.toAlgHom (AlgHom.id k P))).comp
          Algebra.TensorProduct.includeLeft) = x₂ := by
        apply ofConv_injective; ext a; simp [φ₂, mulRightFactor, x₂]
      have hr : toConv ((φ₂.comp (Algebra.TensorProduct.map q.hom.toAlgHom (AlgHom.id k P))).comp
          Algebra.TensorProduct.includeRight) = g := by
        apply ofConv_injective; ext a
        simp [φ₂, mulRightFactor, g, T, Algebra.TensorProduct.one_def]
      rw [hl, hr]
    rw [AlgHom.convMul_apply, ← hφ₁, ← hφ₂]
    have hcomul : ((Bialgebra.comulAlgHom k N).comp q.hom.toAlgHom) x =
        Algebra.TensorProduct.map q.hom.toAlgHom q.hom.toAlgHom (Coalgebra.comul (R := k) x) :=
      (CoalgHomClass.map_comp_comul_apply q.hom x).symm
    simp only [AlgHom.comp_apply] at hcomul ⊢
    rw [hcomul]
    have hlift : Algebra.TensorProduct.lift
        (φ₁.comp ((adjointKernelCoactP h).comp q.hom.toAlgHom))
        (φ₂.comp ((adjointKernelCoactP h).comp q.hom.toAlgHom)) (fun _ _ ↦ Commute.all _ _) =
        (mulRightFactor (k := k) N P).comp
          ((Algebra.TensorProduct.map (adjointKernelCoactP h) (adjointKernelCoactP h)).comp
            (Algebra.TensorProduct.map q.hom.toAlgHom q.hom.toAlgHom)) := by
      ext <;> simp [φ₁, φ₂]
    exact (AlgHom.congr_fun hlift (Coalgebra.comul (R := k) x)).symm
  have hgrp : g⁻¹ * (x₁ * x₂) * g = (g⁻¹ * x₁ * g) * (g⁻¹ * x₂ * g) := by
    refine (fun {G : Type u} [Group G] (a b c : G) ↦ ?_) g x₁ x₂
    simp [mul_assoc]
  simpa only [AlgHom.comp_apply, BialgHom.coe_toAlgHom] using
    hLHS.trans ((congrArg (fun p : WithConv (P →ₐ[k] T) ↦ p.ofConv x) hgrp).trans hRHS.symm)

/-- The primitivity defect `v ↦ Δ v - 1 ⊗ v - v ⊗ 1` on a bialgebra. -/
private def primDefect (A : Type u) [CommRing A] [Bialgebra k A] : A →ₗ[k] A ⊗[k] A :=
  (Coalgebra.comul : A →ₗ[k] A ⊗[k] A) - TensorProduct.mk k A A 1 - (TensorProduct.mk k A A).flip 1

private theorem ker_primDefect (A : Type u) [CommRing A] [Bialgebra k A] :
    LinearMap.ker (primDefect (k := k) A) = PrimitiveFunctions k A := by
  ext a
  rw [LinearMap.mem_ker, primDefect, LinearMap.sub_apply, LinearMap.sub_apply,
    TensorProduct.mk_apply, LinearMap.flip_apply, TensorProduct.mk_apply,
    sub_sub, sub_eq_zero]
  exact (Bialgebra.isPrimitiveElem_iff_comul_eq_tmul_add_tmul (R := k)).symm

/-- The right-translation defect `p ↦ (id_P ⊗ q)(Δ_P p) - p ⊗ 1` on `P`. -/
private def kernelTransDefect (q : P ⟶ N) : P →ₗ[k] P ⊗[k] N :=
  (Algebra.TensorProduct.map (AlgHom.id k P) q.hom.toAlgHom).toLinearMap.comp
      (Coalgebra.comul : P →ₗ[k] P ⊗[k] P) -
    (TensorProduct.mk k P N).flip 1

/-- In a short exact sequence `H --f--> P --q--> N`, the kernel of `kernelTransDefect q` is
precisely `range f.hom`. -/
private theorem ker_kernelTransDefect_eq_range (h : IsShortExact f q) :
    LinearMap.ker (kernelTransDefect q) = LinearMap.range f.hom.toLinearMap := by
  have hcoinv : (kernelHopfIdeal f).coinvariants = f.hom.toAlgHom.range :=
    coinvariants_kernelHopfIdeal_eq_range f h.faithfullyFlat
  ext p
  rw [LinearMap.mem_ker, kernelTransDefect, LinearMap.sub_apply, LinearMap.comp_apply,
    AlgHom.toLinearMap_apply, LinearMap.flip_apply, TensorProduct.mk_apply, sub_eq_zero]
  have hfac : Algebra.TensorProduct.map (AlgHom.id k P) q.hom.toAlgHom =
      (Algebra.TensorProduct.map (AlgHom.id k P) h.kernelIso.hom.hom.toAlgHom).comp
        (Algebra.TensorProduct.map (AlgHom.id k P)
          (Ideal.Quotient.mkₐ k (kernelHopfIdeal f).toIdeal)) := by
    apply Algebra.TensorProduct.ext'
    intro a b
    simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      BialgHom.coe_toAlgHom]
    congr 1
    have hmk := congrArg (fun g : P ⟶ N ↦ g.hom b) h.mkQuotient_comp_kernelIso_hom
    change h.kernelIso.hom.hom ((mkQuotient P (kernelHopfIdeal f)).hom b) = q.hom b at hmk
    rw [mkQuotient_apply] at hmk
    exact hmk.symm
  have hinj : Function.Injective
      (Algebra.TensorProduct.map (AlgHom.id k P) h.kernelIso.hom.hom.toAlgHom) :=
    Module.Flat.lTensor_preserves_injective_linearMap _
      (ConcreteCategory.bijective_of_isIso h.kernelIso.hom).1
  rw [hfac, AlgHom.comp_apply]
  have h1 : p ⊗ₜ[k] (1 : N) =
      Algebra.TensorProduct.map (AlgHom.id k P) h.kernelIso.hom.hom.toAlgHom
        (p ⊗ₜ[k] (1 : P ⧸ (kernelHopfIdeal f).toIdeal)) := by
    simp
  rw [h1, hinj.eq_iff, ← HopfIdeal.mem_coinvariants_iff, hcoinv]
  rfl

/-- For a primitive element `v ∈ Prim(N)`, its adjoint `P`-coaction lies in the image of
`Prim(N) ⊗[k] H` under `Prim(N).subtype ⊗ f`. -/
private theorem adjointKernelCoactP_mem_range_map (h : IsShortExact f q)
    (v : PrimitiveFunctions k N) :
    adjointKernelCoactP h v.val ∈
      LinearMap.range
        (TensorProduct.map (PrimitiveFunctions k N).subtype f.hom.toLinearMap) := by
  have h1 : adjointKernelCoactP h v.val ∈ LinearMap.ker ((primDefect (k := k) N).rTensor P) := by
    rw [LinearMap.mem_ker]
    have hm := AlgHom.congr_fun (map_comul_id_comp_adjointKernelCoactP h) v.val
    simp only [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, v.property.comul_eq_tmul_add_tmul,
      map_add, Algebra.TensorProduct.map_tmul, map_one] at hm
    have hmul_left (t : N ⊗[k] P) :
        mulRightFactor (k := k) N P (1 ⊗ₜ[k] t) =
          (TensorProduct.mk k N N 1).rTensor P t := by
      induction t with
      | tmul a b => simp [mulRightFactor, Algebra.TensorProduct.one_def]
      | add y z hy hz => simp [TensorProduct.tmul_add, hy, hz]
    have hmul_right (t : N ⊗[k] P) :
        mulRightFactor (k := k) N P (t ⊗ₜ[k] 1) =
          ((TensorProduct.mk k N N).flip 1).rTensor P t := by
      induction t with
      | tmul a b => simp [mulRightFactor, Algebra.TensorProduct.one_def]
      | add y z hy hz => simp [TensorProduct.add_tmul, hy, hz]
    have hcomul_eq (t : N ⊗[k] P) :
        Algebra.TensorProduct.map (Bialgebra.comulAlgHom k N) (AlgHom.id k P) t =
          (Coalgebra.comul : N →ₗ[k] N ⊗[k] N).rTensor P t := by
      induction t with
      | tmul a b => simp [Bialgebra.comulAlgHom_apply]
      | add y z hy hz => simp [hy, hz]
    rw [hcomul_eq, hmul_left, hmul_right] at hm
    simp only [primDefect, LinearMap.rTensor_sub, LinearMap.sub_apply, hm]
    abel
  have h2 : adjointKernelCoactP h v.val ∈ LinearMap.ker ((kernelTransDefect q).lTensor N) := by
    rw [LinearMap.mem_ker]
    have hassoc := AlgHom.congr_fun (assoc_comp_map_adjointKernelCoactP h) v.val
    have hq := congrArg
      (Algebra.TensorProduct.map (AlgHom.id k N)
        (Algebra.TensorProduct.map (AlgHom.id k P) q.hom.toAlgHom)) hassoc
    have hR : (Algebra.TensorProduct.map (AlgHom.id k N)
        (Algebra.TensorProduct.map (AlgHom.id k P) q.hom.toAlgHom))
        ((Algebra.TensorProduct.map (AlgHom.id k N) (Bialgebra.comulAlgHom k P))
          (adjointKernelCoactP h v.val)) =
        (((Algebra.TensorProduct.map (AlgHom.id k P) q.hom.toAlgHom).toLinearMap.comp
          (Coalgebra.comul : P →ₗ[k] P ⊗[k] P)).lTensor N) (adjointKernelCoactP h v.val) := by
      generalize adjointKernelCoactP h v.val = t
      induction t with
      | tmul a b =>
        simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Bialgebra.comulAlgHom_apply,
          LinearMap.lTensor_tmul, LinearMap.comp_apply, AlgHom.toLinearMap_apply]
      | add y z hy hz => simp only [map_add, hy, hz]
    have hL : (Algebra.TensorProduct.map (AlgHom.id k N)
        (Algebra.TensorProduct.map (AlgHom.id k P) q.hom.toAlgHom))
        ((Algebra.TensorProduct.assoc k k k N P P).toAlgHom
          ((Algebra.TensorProduct.map (adjointKernelCoactP h) (AlgHom.id k P))
            (adjointKernelCoactP h v.val))) =
        ((TensorProduct.mk k P N).flip 1).lTensor N (adjointKernelCoactP h v.val) := by
      have hstep : ∀ t : N ⊗[k] P,
          (Algebra.TensorProduct.map (AlgHom.id k N)
            (Algebra.TensorProduct.map (AlgHom.id k P) q.hom.toAlgHom))
            ((Algebra.TensorProduct.assoc k k k N P P).toAlgHom
              ((Algebra.TensorProduct.map (adjointKernelCoactP h) (AlgHom.id k P)) t)) =
          (Algebra.TensorProduct.assoc k k k N P N).toAlgHom
            ((Algebra.TensorProduct.map (adjointKernelCoactP h) (AlgHom.id k N))
              ((Algebra.TensorProduct.map (AlgHom.id k N) q.hom.toAlgHom) t)) := by
        intro t
        induction t with
        | tmul a b =>
          simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
          generalize adjointKernelCoactP h a = s
          induction s with
          | tmul c d => simp
          | add y z hy hz =>
            simp only [AlgEquiv.toAlgHom_apply, TensorProduct.add_tmul, map_add] at hy hz ⊢
            rw [hy, hz]
        | add y z hy hz =>
          simp only [AlgEquiv.toAlgHom_apply, map_add] at hy hz ⊢
          rw [hy, hz]
      rw [hstep, ← AlgHom.comp_apply (Algebra.TensorProduct.map (AlgHom.id k N) q.hom.toAlgHom),
        map_id_q_comp_adjointKernelCoactP h,
        conjugationCoactAlgHom_eq_tmul_one_of_isPrimitive v.property,
        Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
      generalize adjointKernelCoactP h v.val = t
      induction t with
      | tmul a b => simp
      | add y z hy hz => simp only [TensorProduct.add_tmul, map_add, hy, hz]
    simp only [AlgHom.comp_apply] at hq
    rw [hL, hR] at hq
    simp only [kernelTransDefect, LinearMap.lTensor_sub, LinearMap.sub_apply, hq.symm, sub_self]
  have hinter : adjointKernelCoactP h v.val ∈
      LinearMap.range (TensorProduct.map
        (LinearMap.ker (primDefect (k := k) N)).subtype
        (LinearMap.ker (kernelTransDefect q)).subtype) := by
    rw [← LinearMap.ker_rTensor_inf_ker_lTensor]
    exact ⟨h1, h2⟩
  rw [ker_primDefect, ker_kernelTransDefect_eq_range h] at hinter
  obtain ⟨t, ht⟩ := hinter
  let e : H ≃ₗ[k] LinearMap.range f.hom.toLinearMap :=
    LinearEquiv.ofInjective f.hom.toLinearMap h.faithfullyFlat.injective
  refine ⟨TensorProduct.map LinearMap.id e.symm.toLinearMap t, ?_⟩
  rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.comp_id]
  have hcomp : f.hom.toLinearMap.comp e.symm.toLinearMap =
      (LinearMap.range f.hom.toLinearMap).subtype := by
    ext ⟨y, hy⟩
    exact congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)
  rw [hcomp, ht]

/-- The unique linear map `Prim(O(N)) →ₗ[k] Prim(O(N)) ⊗[k] H` obtained by descending the
adjoint `P`-coaction to `H`. -/
def adjointKernelPrimitiveCoact (h : IsShortExact f q) :
    PrimitiveFunctions k N →ₗ[k] PrimitiveFunctions k N ⊗[k] H := by
  let ι : PrimitiveFunctions k N ⊗[k] H →ₗ[k] N ⊗[k] P :=
    TensorProduct.map (PrimitiveFunctions k N).subtype f.hom.toLinearMap
  have hinj : Function.Injective ι :=
    TensorProduct.map_injective_of_flat_flat _ _ (Submodule.injective_subtype _)
      h.faithfullyFlat.injective
  exact (LinearEquiv.ofInjective ι hinj).symm.toLinearMap.comp
    (((adjointKernelCoactP h).toLinearMap.comp (PrimitiveFunctions k N).subtype).codRestrict
      (LinearMap.range ι) (by exact adjointKernelCoactP_mem_range_map h))

theorem map_subtype_f_adjointKernelPrimitiveCoact (h : IsShortExact f q)
    (v : PrimitiveFunctions k N) :
    TensorProduct.map (PrimitiveFunctions k N).subtype f.hom.toLinearMap
      (adjointKernelPrimitiveCoact h v) = adjointKernelCoactP h v.val := by
  let ι : PrimitiveFunctions k N ⊗[k] H →ₗ[k] N ⊗[k] P :=
    TensorProduct.map (PrimitiveFunctions k N).subtype f.hom.toLinearMap
  have hinj : Function.Injective ι :=
    TensorProduct.map_injective_of_flat_flat _ _ (Submodule.injective_subtype _)
      h.faithfullyFlat.injective
  exact congrArg Subtype.val ((LinearEquiv.ofInjective ι hinj).apply_symm_apply
    ⟨adjointKernelCoactP h v.val, adjointKernelCoactP_mem_range_map h v⟩)

/-- The rational right `H`-comodule structure on `PrimitiveFunctions k N` induced by the
adjoint conjugation action of `P` on `N`. -/
@[instance_reducible]
def adjointKernelPrimitiveComodule (h : IsShortExact f q) :
    Comodule k H (PrimitiveFunctions k N) where
  coact := adjointKernelPrimitiveCoact h
  coassoc := by
    let ι₃ : PrimitiveFunctions k N ⊗[k] (H ⊗[k] H) →ₗ[k] N ⊗[k] (P ⊗[k] P) :=
      TensorProduct.map (PrimitiveFunctions k N).subtype
        (TensorProduct.map f.hom.toLinearMap f.hom.toLinearMap)
    have hinj₃ : Function.Injective ι₃ :=
      TensorProduct.map_injective_of_flat_flat _ _ (Submodule.injective_subtype _)
        (TensorProduct.map_injective_of_flat_flat _ _ h.faithfullyFlat.injective
          h.faithfullyFlat.injective)
    ext v
    apply hinj₃
    have hL : ι₃ (TensorProduct.assoc k (PrimitiveFunctions k N) H H
        ((adjointKernelPrimitiveCoact h).rTensor H (adjointKernelPrimitiveCoact h v))) =
        (Algebra.TensorProduct.assoc k k k N P P).toAlgHom
          ((Algebra.TensorProduct.map (adjointKernelCoactP h) (AlgHom.id k P))
            (adjointKernelCoactP h v.val)) := by
      rw [← map_subtype_f_adjointKernelPrimitiveCoact h v]
      generalize adjointKernelPrimitiveCoact h v = t
      induction t with
      | tmul w a =>
        simp only [LinearMap.rTensor_tmul, TensorProduct.map_tmul, Submodule.subtype_apply,
          Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
        rw [← map_subtype_f_adjointKernelPrimitiveCoact h w]
        generalize adjointKernelPrimitiveCoact h w = s
        induction s with
        | tmul u b => simp [ι₃]
        | add y z hy hz => simp only [TensorProduct.add_tmul, map_add, hy, hz]
      | add y z hy hz => simp only [map_add, hy, hz]
    have hR : ι₃ ((Coalgebra.comul : H →ₗ[k] H ⊗[k] H).lTensor (PrimitiveFunctions k N)
        (adjointKernelPrimitiveCoact h v)) =
        (Algebra.TensorProduct.map (AlgHom.id k N) (Bialgebra.comulAlgHom k P))
          (adjointKernelCoactP h v.val) := by
      rw [← map_subtype_f_adjointKernelPrimitiveCoact h v]
      generalize adjointKernelPrimitiveCoact h v = t
      induction t with
      | tmul w a =>
        simp only [LinearMap.lTensor_tmul, TensorProduct.map_tmul, Submodule.subtype_apply,
          Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Bialgebra.comulAlgHom_apply, ι₃]
        have hcomul : TensorProduct.map f.hom.toLinearMap f.hom.toLinearMap
            (Coalgebra.comul (R := k) a) = Coalgebra.comul (R := k) (f.hom a) :=
          CoalgHomClass.map_comp_comul_apply f.hom a
        rw [hcomul]
        rfl
      | add y z hy hz => simp only [map_add, hy, hz]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [hL, hR]
    exact AlgHom.congr_fun (assoc_comp_map_adjointKernelCoactP h) v.val
  lTensor_counit_comp_coact := by
    let ι₁ : PrimitiveFunctions k N ⊗[k] k →ₗ[k] N ⊗[k] k :=
      TensorProduct.map (PrimitiveFunctions k N).subtype LinearMap.id
    have hinj₁ : Function.Injective ι₁ :=
      TensorProduct.map_injective_of_flat_flat _ _ (Submodule.injective_subtype _)
        Function.injective_id
    ext v
    apply hinj₁
    have hL : ι₁ ((Coalgebra.counit : H →ₗ[k] k).lTensor (PrimitiveFunctions k N)
        (adjointKernelPrimitiveCoact h v)) =
        (Algebra.TensorProduct.map (AlgHom.id k N) (Bialgebra.counitAlgHom k P))
          (adjointKernelCoactP h v.val) := by
      rw [← map_subtype_f_adjointKernelPrimitiveCoact h v]
      generalize adjointKernelPrimitiveCoact h v = t
      induction t with
      | tmul w a =>
        simp only [LinearMap.lTensor_tmul, TensorProduct.map_tmul, Submodule.subtype_apply,
          LinearMap.id_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
          Bialgebra.counitAlgHom_apply, ι₁]
        congr 1
        exact (CoalgHomClass.counit_comp_apply f.hom a).symm
      | add y z hy hz => simp only [map_add, hy, hz]
    simp only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply]
    rw [hL]
    have hc := AlgHom.congr_fun (map_counit_comp_adjointKernelCoactP h) v.val
    simpa [ι₁] using hc

/-- An element `v ∈ Prim(N)` is fixed under the adjoint `H`-comodule structure if and only if
`adjointKernelCoactP h v.val = v.val ⊗ₜ[k] 1`. -/
theorem mem_fixedSubcomodule_adjointKernelPrimitive_iff (h : IsShortExact f q)
    (v : PrimitiveFunctions k N) :
    letI := adjointKernelPrimitiveComodule h
    v ∈ Comodule.fixedSubcomodule k H (PrimitiveFunctions k N) ↔
      adjointKernelCoactP h v.val = v.val ⊗ₜ[k] (1 : P) := by
  let _ := adjointKernelPrimitiveComodule h
  let ι : PrimitiveFunctions k N ⊗[k] H →ₗ[k] N ⊗[k] P :=
    TensorProduct.map (PrimitiveFunctions k N).subtype f.hom.toLinearMap
  have hinj : Function.Injective ι :=
    TensorProduct.map_injective_of_flat_flat _ _ (Submodule.injective_subtype _)
      h.faithfullyFlat.injective
  rw [Comodule.mem_fixedSubcomodule, ← hinj.eq_iff]
  change ι (adjointKernelPrimitiveCoact h v) = ι (v ⊗ₜ[k] 1) ↔ _
  rw [map_subtype_f_adjointKernelPrimitiveCoact, TensorProduct.map_tmul,
    Submodule.subtype_apply]
  change _ = v.val ⊗ₜ[k] f.hom 1 ↔ _
  rw [map_one]

/-- Compatibility of the adjoint `H`-comodule action on `Prim(N)` with point conjugation on `P`:
if `g ∈ P(k)` maps to `BialgHom.mapDomain f.hom g ∈ H(k)`, then the comodule point action of
`BialgHom.mapDomain f.hom g` on `1 ⊗ₜ v` agrees with restricted point conjugation by `g⁻¹` on `N`
(sending `q(x)` to `q(pointConjugationAlgHom g⁻¹ x)`). -/
theorem endOfPoint_adjointKernelPrimitive_eq_pointConjugation (h : IsShortExact f q)
    (g : WithConv (P →ₐ[k] k)) (x : P) (hv : Bialgebra.IsPrimitiveElem k (q.hom x)) :
    letI := adjointKernelPrimitiveComodule h
    TensorProduct.lid k N
      (LinearMap.lTensor k (PrimitiveFunctions k N).subtype
        (Comodule.endOfPoint (PrimitiveFunctions k N)
          (BialgHom.mapDomain f.hom g).ofConv (1 ⊗ₜ[k] ⟨q.hom x, hv⟩))) =
      q.hom (pointConjugationAlgHom g⁻¹ x) := by
  let _ := adjointKernelPrimitiveComodule h
  have hstep : ∀ t : PrimitiveFunctions k N ⊗[k] H,
      TensorProduct.lid k N (LinearMap.lTensor k (PrimitiveFunctions k N).subtype
        (Comodule.pointCochain (PrimitiveFunctions k N) (BialgHom.mapDomain f.hom g).ofConv t)) =
      (TensorProduct.rid k N)
        ((Algebra.TensorProduct.map (AlgHom.id k N) g.ofConv)
          (TensorProduct.map (PrimitiveFunctions k N).subtype f.hom.toLinearMap t)) := by
    intro t
    induction t with
    | tmul w a => simp
    | add y z hy hz => simp only [map_add, hy, hz]
  rw [Comodule.endOfPoint_tmul, one_smul, ← Comodule.pointCochain_apply, hstep]
  change TensorProduct.rid k N ((Algebra.TensorProduct.map (AlgHom.id k N) g.ofConv)
    (TensorProduct.map (PrimitiveFunctions k N).subtype f.hom.toLinearMap
      (adjointKernelPrimitiveCoact h ⟨q.hom x, Coalgebra.mem_skewPrimitive.mpr hv⟩))) = _
  rw [map_subtype_f_adjointKernelPrimitiveCoact, adjointKernelCoactP_apply]
  have h1 : (Algebra.TensorProduct.map (AlgHom.id k N) g.ofConv).comp
      (Algebra.TensorProduct.map q.hom.toAlgHom (AlgHom.id k P)) =
      (Algebra.TensorProduct.map q.hom.toAlgHom (AlgHom.id k k)).comp
        (Algebra.TensorProduct.map (AlgHom.id k P) g.ofConv) := by
    ext <;> simp
  rw [← AlgHom.comp_apply, h1, AlgHom.comp_apply]
  have hrid : ∀ t : P ⊗[k] k,
      TensorProduct.rid k N (Algebra.TensorProduct.map q.hom.toAlgHom (AlgHom.id k k) t) =
        q.hom (TensorProduct.rid k P t) := by
    intro t
    induction t with
    | tmul a c => simp
    | add y z hy hz => simp only [map_add, hy, hz]
  rw [hrid]
  congr 1
  have hpt : (Algebra.TensorProduct.rid k k P).toAlgHom.comp
      ((Algebra.TensorProduct.map (AlgHom.id k P) g.ofConv).comp
        (conjugationCoactAlgHom k P)) = pointConjugationAlgHom g⁻¹ := by
    have hprod : (Algebra.TensorProduct.rid k k P).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id k P) g.ofConv) =
        Algebra.TensorProduct.productMap (AlgHom.id k P)
          ((Algebra.ofId k P).comp g.ofConv) := by
      apply Algebra.TensorProduct.ext'
      intro a c
      simp [Algebra.smul_def, mul_comm]
    rw [← AlgHom.comp_assoc, hprod]
    have hcg := productMap_comp_conjugationCoactAlgHom (R := k) (H := P)
      (toConv (AlgHom.id k P)) (AlgHom.mapValue (Algebra.ofId k P) g⁻¹)⁻¹
    have hinv : (AlgHom.mapValue (Algebra.ofId k P) g⁻¹)⁻¹ =
        AlgHom.mapValue (Algebra.ofId k P) g := by rw [← map_inv, inv_inv]
    rw [ofConv_toConv, inv_inv] at hcg
    conv_lhs at hcg => rw [hinv]
    have heq : (Algebra.TensorProduct.productMap (AlgHom.id k P)
        ((Algebra.ofId k P).comp g.ofConv)).comp (conjugationCoactAlgHom k P) =
        ((AlgHom.mapValue (Algebra.ofId k P) g⁻¹) * toConv (AlgHom.id k P) *
          (AlgHom.mapValue (Algebra.ofId k P) g⁻¹)⁻¹).ofConv := by
      simpa only [AlgHom.mapValue_apply] using hcg
    rw [heq]
    apply WithConv.toConv_injective
    rw [toConv_ofConv, toConv_pointConjugationAlgHom]
  exact AlgHom.congr_fun hpt x

end AdjointCoaction

/-! ### Part 2: Explicit 5-term inflation–restriction sequence on Hochschild cochains -/

section InflationRestriction

variable {k : Type u} [Field k]

section TrivialPullback

variable {A B : Type u} [CommRing A] [Bialgebra k A] [CommRing B] [Bialgebra k B]

attribute [local instance] Comodule.trivial

open Comodule.Cohomology

/-- Pullback on trivial-coefficient Hochschild cochains along a bialgebra morphism. -/
def trivialCochainsPullback (f : A →ₐc[k] B) :
    (n : ℕ) → TauCeti.Comodule.hochschildCochains k A k n →ₗ[k] TauCeti.Comodule.hochschildCochains k B k n
  | 0 => LinearMap.id
  | n + 1 => TensorProduct.map (trivialCochainsPullback f n) f.toLinearMap

theorem trivialCochainsPullback_injective (f : A →ₐc[k] B) (hf : Function.Injective f) :
    ∀ n, Function.Injective (trivialCochainsPullback f n)
  | 0 => Function.injective_id
  | n + 1 => TensorProduct.map_injective_of_flat_flat _ _
      (trivialCochainsPullback_injective f hf n) hf

theorem d_trivialCochainsPullback (f : A →ₐc[k] B) :
    ∀ n, TauCeti.Comodule.hochschildDifferential k B k n ∘ₗ trivialCochainsPullback f n =
      trivialCochainsPullback f (n + 1) ∘ₗ TauCeti.Comodule.hochschildDifferential k A k n
  | 0 => by
    ext
    change TauCeti.Comodule.hochschildDifferential k B k 0 1 = TensorProduct.map LinearMap.id f.toLinearMap (TauCeti.Comodule.hochschildDifferential k A k 0 1)
    rw [TauCeti.Comodule.hochschildDifferential_zero_apply, TauCeti.Comodule.hochschildDifferential_zero_apply, Comodule.trivial_coact_apply, Comodule.trivial_coact_apply,
      sub_self, sub_self, map_zero]
  | n + 1 => by
    refine TensorProduct.ext' fun x a ↦ ?_
    have hassoc (v : A ⊗[k] A) :
        trivialCochainsPullback f (n + 2)
          ((TensorProduct.assoc k (TauCeti.Comodule.hochschildCochains k A k n) A A).symm (x ⊗ₜ[k] v)) =
        (TensorProduct.assoc k (TauCeti.Comodule.hochschildCochains k B k n) B B).symm
          (trivialCochainsPullback f n x ⊗ₜ[k]
            TensorProduct.map f.toLinearMap f.toLinearMap v) := by
      induction v with
      | tmul a₁ a₂ => simp [trivialCochainsPullback]
      | add y z hy hz => simp only [TensorProduct.tmul_add, map_add, hy, hz]
    have hrec := LinearMap.congr_fun (d_trivialCochainsPullback f n) x
    have hcomul : TensorProduct.map f.toLinearMap f.toLinearMap (Coalgebra.comul (R := k) a) =
        Coalgebra.comul (R := k) (f a) := CoalgHomClass.map_comp_comul_apply f a
    simp only [LinearMap.comp_apply] at hrec ⊢
    change TauCeti.Comodule.hochschildDifferential k B k (n + 1) (trivialCochainsPullback f n x ⊗ₜ[k] f a) =
      trivialCochainsPullback f (n + 2) (TauCeti.Comodule.hochschildDifferential k A k (n + 1) (x ⊗ₜ[k] a))
    rw [TauCeti.Comodule.hochschildDifferential_succ_tmul, TauCeti.Comodule.hochschildDifferential_succ_tmul, hrec, map_add, map_smul, map_sub, map_sub, hassoc, hcomul]
    simp [trivialCochainsPullback]

/-- The linear equivalence identifying `cochains k A k 2 = (k ⊗ A) ⊗ A` with `A ⊗ A`. -/
private def cochainsTwoEquiv (A : Type u) [CommRing A] [Bialgebra k A] :
    TauCeti.Comodule.hochschildCochains k A k 2 ≃ₗ[k] A ⊗[k] A :=
  (TensorProduct.assoc k k A A).trans (TensorProduct.lid k (A ⊗[k] A))

private theorem cochainsTwoEquiv_natural (f : A →ₐc[k] B) (c : TauCeti.Comodule.hochschildCochains k A k 2) :
    cochainsTwoEquiv (k := k) B (trivialCochainsPullback f 2 c) =
      TensorProduct.map f.toLinearMap f.toLinearMap (cochainsTwoEquiv (k := k) A c) := by
  induction c using TensorProduct.inductionOn with
  | tmul y a =>
    induction y using TensorProduct.inductionOn with
    | tmul r b => simp [cochainsTwoEquiv, trivialCochainsPullback]
    | add y₁ y₂ hy₁ hy₂ => simp only [TensorProduct.add_tmul, map_add, hy₁, hy₂]
  | add c₁ c₂ hc₁ hc₂ => simp only [map_add, hc₁, hc₂]

end TrivialPullback

variable {H P N : _root_.CommHopfAlgCat.{u} k} {f : H ⟶ P} {q : P ⟶ N}

/-- `H`-linear right-translation defect on `P` for the canonical quotient
`N₀ = P ⧸ kernelHopfIdeal f`. -/
private def kernelTransDefectH (f : H ⟶ P) :
    letI := f.hom.toAlgHom.toAlgebra
    haveI : IsScalarTower k H P :=
      IsScalarTower.of_algebraMap_eq fun r ↦ (f.hom.toAlgHom.commutes r).symm
    P →ₗ[H] P ⊗[k] (P ⧸ (kernelHopfIdeal f).toIdeal) := by
  let _ := f.hom.toAlgHom.toAlgebra
  have _ : IsScalarTower k H P :=
    IsScalarTower.of_algebraMap_eq fun r ↦ (f.hom.toAlgHom.commutes r).symm
  let N₀ := P ⧸ (kernelHopfIdeal f).toIdeal
  let π := Ideal.Quotient.mkₐ k (kernelHopfIdeal f).toIdeal
  refine
    { toFun := fun x ↦ Algebra.TensorProduct.map (AlgHom.id k P) π (Coalgebra.comul x) -
        x ⊗ₜ[k] (1 : N₀)
      map_add' := fun x y ↦ by
        simp only [map_add, TensorProduct.add_tmul]
        abel
      map_smul' := fun a x ↦ ?_ }
  change Algebra.TensorProduct.map (AlgHom.id k P) π (Coalgebra.comul (f.hom a * x)) -
      (f.hom a * x) ⊗ₜ[k] (1 : N₀) =
    f.hom a • (Algebra.TensorProduct.map (AlgHom.id k P) π (Coalgebra.comul x) -
      x ⊗ₜ[k] (1 : N₀))
  have hfa : Algebra.TensorProduct.map (AlgHom.id k P) π (Coalgebra.comul (f.hom a)) =
      f.hom a ⊗ₜ[k] (1 : N₀) := by
    have hπf : π.comp f.hom.toAlgHom = (Algebra.ofId k N₀).comp (Bialgebra.counitAlgHom k H) :=
      (kernelHopfIdeal_toIdeal_le_ker_iff f π).mp (by
        intro y hy
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hy)
    have hcomul : Coalgebra.comul (R := k) (f.hom a) =
        Algebra.TensorProduct.map f.hom.toAlgHom f.hom.toAlgHom (Coalgebra.comul (R := k) a) :=
      (CoalgHomClass.map_comp_comul_apply f.hom a).symm
    rw [hcomul, ← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, AlgHom.id_comp, hπf]
    have hmap : Algebra.TensorProduct.map f.hom.toAlgHom
        ((Algebra.ofId k N₀).comp (Bialgebra.counitAlgHom k H)) =
        (Algebra.TensorProduct.map f.hom.toAlgHom (Algebra.ofId k N₀)).comp
          (Algebra.TensorProduct.map (AlgHom.id k H) (Bialgebra.counitAlgHom k H)) := by
      ext x
      · simp
      · simp [Algebra.algebraMap_eq_smul_one]
    rw [hmap, AlgHom.comp_apply]
    have hl : Algebra.TensorProduct.map (AlgHom.id k H) (Bialgebra.counitAlgHom k H)
        (Coalgebra.comul (R := k) a) = a ⊗ₜ[k] (1 : k) := by
      have hmap_eq : ∀ t : H ⊗[k] H,
          Algebra.TensorProduct.map (AlgHom.id k H) (Bialgebra.counitAlgHom k H) t =
            (Coalgebra.counit : H →ₗ[k] k).lTensor H t := by
        intro t
        induction t with
        | tmul x y => simp [Bialgebra.counitAlgHom_apply]
        | add y z hy hz => simp only [map_add, hy, hz]
      rw [hmap_eq]
      exact Coalgebra.lTensor_counit_comul (R := k) a
    rw [hl]
    simp
  have hmul : ∀ t : P ⊗[k] N₀, (f.hom a ⊗ₜ[k] (1 : N₀)) * t = f.hom a • t := by
    intro t
    induction t with
    | tmul p n => simp [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.smul_tmul']
    | add y z hy hz => simp only [mul_add, smul_add, hy, hz]
  rw [Bialgebra.comul_mul, map_mul, hfa, hmul]
  simp only [smul_sub, TensorProduct.smul_tmul', smul_eq_mul]

/-- If `f : H ⟶ P` is faithfully flat and `v` is a primitive element of `P ⧸ kernelHopfIdeal f`,
then `1 ⊗ v` lies in the image of the right-translation defect `x ↦ (id ⊗ π)(Δ x) - x ⊗ 1`.
This is the direct `kernelPairTensorEquiv` proof of vanishing of the obstruction in `H¹(N, P)`. -/
private theorem exists_kernelTransDefectH_eq_one_tmul (hf : f.hom.toAlgHom.toRingHom.FaithfullyFlat)
    (v : P ⧸ (kernelHopfIdeal f).toIdeal) (hv : Bialgebra.IsPrimitiveElem k v) :
    ∃ x : P, Algebra.TensorProduct.map (AlgHom.id k P)
        (Ideal.Quotient.mkₐ k (kernelHopfIdeal f).toIdeal) (Coalgebra.comul x) -
        x ⊗ₜ[k] (1 : P ⧸ (kernelHopfIdeal f).toIdeal) =
      (1 : P) ⊗ₜ[k] v := by
  let _ := f.hom.toAlgHom.toAlgebra
  have _ : IsScalarTower k H P :=
    IsScalarTower.of_algebraMap_eq fun r ↦ (f.hom.toAlgHom.commutes r).symm
  have _ : Module.FaithfullyFlat H P := hf
  let N₀ := P ⧸ (kernelHopfIdeal f).toIdeal
  let π := Ideal.Quotient.mkₐ k (kernelHopfIdeal f).toIdeal
  let d₀ : P →ₗ[H] P ⊗[k] N₀ := kernelTransDefectH f
  let e : P ⊗[H] P ≃ₐ[P] P ⊗[k] N₀ := kernelPairTensorEquiv f
  let E : P ⊗[H] (P ⊗[k] N₀) ≃ₗ[k] (P ⊗[k] N₀) ⊗[k] N₀ :=
    (TensorProduct.AlgebraTensorModule.assoc k H P P P N₀).symm.restrictScalars k ≪≫ₗ
      TensorProduct.congr (e.toLinearEquiv.restrictScalars k) (LinearEquiv.refl k N₀)
  have hE_d₀ : ∀ u : P ⊗[H] P,
      E (d₀.lTensor P u) =
        (TensorProduct.assoc k P N₀ N₀).symm ((Coalgebra.comul : N₀ →ₗ[k] N₀ ⊗[k] N₀).lTensor P
          (e u)) - e u ⊗ₜ[k] (1 : N₀) := by
    intro u
    induction u with
    | tmul a b =>
      simp only [LinearMap.lTensor_tmul, d₀, kernelTransDefectH, LinearMap.coe_mk, AddHom.coe_mk,
        TensorProduct.tmul_sub, map_sub]
      congr 1
      · have hstep : ∀ t : P ⊗[k] P,
            E (a ⊗ₜ[H] Algebra.TensorProduct.map (AlgHom.id k P) π t) =
            (TensorProduct.assoc k P N₀ N₀).symm
              (Algebra.TensorProduct.map (AlgHom.id k P)
                (Algebra.TensorProduct.map π π)
                ((a ⊗ₜ[k] (1 : P ⊗[k] P)) *
                  ((Coalgebra.comul : P →ₗ[k] P ⊗[k] P).rTensor P t |>
                    TensorProduct.assoc k P P P))) := by
          intro t
          induction t with
          | tmul p r =>
            simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, E,
              LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply,
              TensorProduct.AlgebraTensorModule.assoc_symm_tmul, TensorProduct.congr_tmul,
              AlgEquiv.toLinearEquiv_apply, LinearEquiv.refl_apply, e, LinearMap.rTensor_tmul]
            rw [kernelPairTensorEquiv_tmul]
            generalize Coalgebra.comul (R := k) p = s
            induction s with
            | tmul p₁ p₂ =>
              simp [π, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.one_def,
                Ideal.Quotient.mkₐ_eq_mk]
            | add s₁ s₂ hs₁ hs₂ =>
              simp only [map_add, mul_add, TensorProduct.add_tmul] at hs₁ hs₂ ⊢
              rw [hs₁, hs₂]
          | add t₁ t₂ ht₁ ht₂ =>
            simp only [map_add, TensorProduct.tmul_add, mul_add] at ht₁ ht₂ ⊢
            rw [ht₁, ht₂]
        rw [hstep, Coalgebra.coassoc_apply]
        have hstep2 : ∀ s : P ⊗[k] P,
            (TensorProduct.assoc k P N₀ N₀).symm
              (Algebra.TensorProduct.map (AlgHom.id k P)
                (Algebra.TensorProduct.map π π)
                ((a ⊗ₜ[k] (1 : P ⊗[k] P)) *
                  ((Coalgebra.comul : P →ₗ[k] P ⊗[k] P).lTensor P s))) =
            (TensorProduct.assoc k P N₀ N₀).symm
              ((Coalgebra.comul : N₀ →ₗ[k] N₀ ⊗[k] N₀).lTensor P
                ((a ⊗ₜ[k] (1 : N₀)) * Algebra.TensorProduct.map (AlgHom.id k P) π s)) := by
          intro s
          induction s with
          | tmul p₁ p₂ =>
            simp only [LinearMap.lTensor_tmul, Algebra.TensorProduct.tmul_mul_tmul,
              Algebra.TensorProduct.map_tmul, AlgHom.id_apply, one_mul]
            have hπ : Algebra.TensorProduct.map π π (Coalgebra.comul (R := k) p₂) =
                Coalgebra.comul (R := k) (π p₂) :=
              CoalgHomClass.map_comp_comul_apply (Bialgebra.Quotient.mkBialgHom _) p₂
            rw [hπ]
          | add s₁ s₂ hs₁ hs₂ =>
            simp only [map_add, mul_add] at hs₁ hs₂ ⊢
            rw [hs₁, hs₂]
        rw [hstep2]
        congr 2
        exact (kernelPairTensorEquiv_tmul f a b).symm
    | add u₁ u₂ hu₁ hu₂ =>
      simp only [map_add, TensorProduct.add_tmul, hu₁, hu₂]
      abel
  let u : P ⊗[H] P := e.symm ((1 : P) ⊗ₜ[k] v)
  have hu : d₀.lTensor P u = (1 : P) ⊗ₜ[H] ((1 : P) ⊗ₜ[k] v) := by
    apply E.injective
    rw [hE_d₀]
    have heu : e u = (1 : P) ⊗ₜ[k] v := e.apply_symm_apply _
    rw [heu, LinearMap.lTensor_tmul, hv.comul_eq_tmul_add_tmul, TensorProduct.tmul_add, map_add,
      TensorProduct.assoc_symm_tmul, TensorProduct.assoc_symm_tmul]
    have hE1 : E ((1 : P) ⊗ₜ[H] ((1 : P) ⊗ₜ[k] v)) = ((1 : P) ⊗ₜ[k] (1 : N₀)) ⊗ₜ[k] v := by
      simp only [E, LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply,
        TensorProduct.AlgebraTensorModule.assoc_symm_tmul, TensorProduct.congr_tmul,
        AlgEquiv.toLinearEquiv_apply, LinearEquiv.refl_apply, e]
      rw [← Algebra.TensorProduct.one_def, map_one, Algebra.TensorProduct.one_def]
    rw [hE1]
    abel
  let g : H →ₗ[H] (P ⊗[k] N₀) ⧸ LinearMap.range d₀ :=
    (LinearMap.range d₀).mkQ.comp (LinearMap.toSpanSingleton H (P ⊗[k] N₀) ((1 : P) ⊗ₜ[k] v))
  have hgP : g.lTensor P = 0 := by
    apply TensorProduct.ext'
    intro a b
    have hsmul : g.lTensor P (a ⊗ₜ[H] b) =
        ((LinearMap.range d₀).mkQ.lTensor P) (a ⊗ₜ[H] (b • ((1 : P) ⊗ₜ[k] v))) := by
      simp [g]
    rw [hsmul, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    have hba : b • a = f.hom b * a := Algebra.smul_def b a
    rw [hba]
    have hmul : (f.hom b * a) ⊗ₜ[H] ((1 : P) ⊗ₜ[k] v) =
        d₀.lTensor P ((f.hom b * a) • u) := by
      have : (f.hom b * a) • ((1 : P) ⊗ₜ[H] ((1 : P) ⊗ₜ[k] v)) =
          (f.hom b * a) ⊗ₜ[H] ((1 : P) ⊗ₜ[k] v) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [← this, ← hu]
      change (f.hom b * a) • (d₀.baseChange P u) = d₀.baseChange P ((f.hom b * a) • u)
      exact (map_smul (d₀.baseChange P) (f.hom b * a) u).symm
    change ((LinearMap.range d₀).mkQ.lTensor P) ((f.hom b * a) ⊗ₜ[H] ((1 : P) ⊗ₜ[k] v)) = 0
    rw [hmul, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
    have hzero : (LinearMap.range d₀).mkQ.comp d₀ = 0 := by
      ext x
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩
    rw [hzero, LinearMap.lTensor_zero, LinearMap.zero_apply]
  have hexP : Function.Exact ((LinearMap.id : H →ₗ[H] H).lTensor P) (g.lTensor P) := by
    intro y
    rw [hgP, LinearMap.lTensor_id]
    simp
  have hex : Function.Exact (LinearMap.id : H →ₗ[H] H) g :=
    (Module.FaithfullyFlat.lTensor_exact_iff_exact H P LinearMap.id g).mp hexP
  have hg1 : g 1 = 0 := (hex 1).mpr ⟨1, rfl⟩
  have hmem : (1 : P) ⊗ₜ[k] v ∈ LinearMap.range d₀ := by
    rw [← Submodule.Quotient.mk_eq_zero]
    simpa [g] using hg1
  exact hmem

/-- In any short exact sequence `H --f--> P --q--> N`, every primitive `v ∈ Prim(N)` lifts to an
element `x ∈ P` satisfying `q(x) = v` and `(id_P ⊗ q)(Δ_P x) = x ⊗ 1 + 1 ⊗ v`. -/
theorem exists_lift_rightTrans_eq_add_tmul (h : IsShortExact f q) (v : PrimitiveFunctions k N) :
    ∃ x : P, q.hom x = v.val ∧
      Algebra.TensorProduct.map (AlgHom.id k P) q.hom.toAlgHom (Coalgebra.comul x) =
        x ⊗ₜ[k] (1 : N) + (1 : P) ⊗ₜ[k] v.val := by
  let v₀ : P ⧸ (kernelHopfIdeal f).toIdeal := h.kernelIso.inv.hom v.val
  have hv₀ : Bialgebra.IsPrimitiveElem k v₀ := by
    simpa only [map_one] using v.property.map h.kernelIso.inv.hom
  obtain ⟨x₀, hx₀⟩ := exists_kernelTransDefectH_eq_one_tmul h.faithfullyFlat v₀ hv₀
  have htrans₀ : Algebra.TensorProduct.map (AlgHom.id k P) q.hom.toAlgHom (Coalgebra.comul x₀) =
      x₀ ⊗ₜ[k] (1 : N) + (1 : P) ⊗ₜ[k] v.val := by
    have hfac : Algebra.TensorProduct.map (AlgHom.id k P) q.hom.toAlgHom =
        (Algebra.TensorProduct.map (AlgHom.id k P) h.kernelIso.hom.hom.toAlgHom).comp
          (Algebra.TensorProduct.map (AlgHom.id k P)
            (Ideal.Quotient.mkₐ k (kernelHopfIdeal f).toIdeal)) := by
      apply Algebra.TensorProduct.ext'
      intro a b
      simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        BialgHom.coe_toAlgHom]
      congr 1
      have hmk := congrArg (fun g : P ⟶ N ↦ g.hom b) h.mkQuotient_comp_kernelIso_hom
      change h.kernelIso.hom.hom ((mkQuotient P (kernelHopfIdeal f)).hom b) = q.hom b at hmk
      rw [mkQuotient_apply] at hmk
      exact hmk.symm
    have heq : Algebra.TensorProduct.map (AlgHom.id k P)
        (Ideal.Quotient.mkₐ k (kernelHopfIdeal f).toIdeal) (Coalgebra.comul x₀) =
        x₀ ⊗ₜ[k] 1 + 1 ⊗ₜ[k] v₀ := (eq_add_of_sub_eq hx₀).trans (add_comm _ _)
    rw [hfac, AlgHom.comp_apply, heq, map_add, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AlgHom.id_apply, map_one]
    have hv_eq : h.kernelIso.hom.hom v₀ = v.val := by
      change (h.kernelIso.inv ≫ h.kernelIso.hom).hom v.val = v.val
      simp
    rw [BialgHom.coe_toAlgHom, hv_eq]
  let x : P := x₀ - algebraMap k P (Coalgebra.counit (R := k) x₀)
  have htrans : Algebra.TensorProduct.map (AlgHom.id k P) q.hom.toAlgHom (Coalgebra.comul x) =
      x ⊗ₜ[k] (1 : N) + (1 : P) ⊗ₜ[k] v.val := by
    simp only [x, map_sub, Algebra.algebraMap_eq_smul_one, map_smul, Bialgebra.comul_one,
      Algebra.TensorProduct.one_def, Algebra.TensorProduct.map_tmul, map_one,
      htrans₀, TensorProduct.sub_tmul, TensorProduct.smul_tmul']
    abel
  refine ⟨x, ?_, htrans⟩
  have hεx : Coalgebra.counit (R := k) x = 0 := by simp [x]
  let e : P ⊗[k] N →ₗ[k] N :=
    (TensorProduct.lid k N).toLinearMap.comp ((Coalgebra.counit : P →ₗ[k] k).rTensor N)
  have heL : e (Algebra.TensorProduct.map (AlgHom.id k P) q.hom.toAlgHom (Coalgebra.comul x)) =
      q.hom x := by
    have hcomm : e.comp (Algebra.TensorProduct.map (AlgHom.id k P) q.hom.toAlgHom).toLinearMap =
        q.hom.toLinearMap.comp ((TensorProduct.lid k P).toLinearMap.comp
          ((Coalgebra.counit : P →ₗ[k] k).rTensor P)) := by
      ext a b
      simp [e]
    have hc := LinearMap.congr_fun hcomm (Coalgebra.comul (R := k) x)
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearEquiv.coe_toLinearMap,
      Coalgebra.rTensor_counit_comul, TensorProduct.lid_tmul, one_smul] at hc
    exact hc
  have heR : e (x ⊗ₜ[k] (1 : N) + (1 : P) ⊗ₜ[k] v.val) = v.val := by
    simp [e, hεx]
  rw [← heL, htrans, heR]

/-- For a primitive `x ∈ Prim(P)`, its restriction `q(x) ∈ Prim(N)` is invariant under the
adjoint `H`-comodule action. -/
def kernelPrimitiveRestrict (h : IsShortExact f q) :
    letI := adjointKernelPrimitiveComodule h
    PrimitiveFunctions k P →ₗ[k] Comodule.fixedSubcomodule k H (PrimitiveFunctions k N) := by
  let _ := adjointKernelPrimitiveComodule h
  exact (primitiveMap k P q.hom).codRestrict
    (Comodule.fixedSubcomodule k H _).toSubmodule fun p ↦ by
    change primitiveMap k P q.hom p ∈ Comodule.fixedSubcomodule k H (PrimitiveFunctions k N)
    rw [mem_fixedSubcomodule_adjointKernelPrimitive_iff]
    change adjointKernelCoactP h (q.hom p.val) = q.hom p.val ⊗ₜ[k] (1 : P)
    rw [adjointKernelCoactP_apply, conjugationCoactAlgHom_eq_tmul_one_of_isPrimitive p.property,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply, BialgHom.coe_toAlgHom]

@[simp]
theorem kernelPrimitiveRestrict_apply_val (h : IsShortExact f q) (p : PrimitiveFunctions k P) :
    ((kernelPrimitiveRestrict h p).val : N) = q.hom p.val :=
  rfl

/-- Exactness at `Prim(H)`: `f* : Prim(H) → Prim(P)` is injective. -/
theorem primitiveMap_injective_of_isShortExact (h : IsShortExact f q) :
    Function.Injective (primitiveMap k H f.hom) := by
  intro a b hab
  exact Subtype.ext (h.faithfullyFlat.injective (congrArg Subtype.val hab))

/-- Exactness at `Prim(P)`: `ker(q*) = range(f*)`. -/
theorem ker_kernelPrimitiveRestrict_eq_range (h : IsShortExact f q) :
    LinearMap.ker (kernelPrimitiveRestrict h) = LinearMap.range (primitiveMap k H f.hom) := by
  ext p
  rw [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro hp
    have hq0 : q.hom p.val = 0 := congrArg (fun z ↦ z.val.val) hp
    have hcoinv : p.val ∈ LinearMap.ker (kernelTransDefect q) := by
      rw [LinearMap.mem_ker, kernelTransDefect, LinearMap.sub_apply, LinearMap.comp_apply,
        AlgHom.toLinearMap_apply, p.property.comul_eq_tmul_add_tmul, map_add,
        Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        AlgHom.id_apply, BialgHom.coe_toAlgHom, map_one, hq0, TensorProduct.tmul_zero, zero_add]
      simp
    rw [ker_kernelTransDefect_eq_range h] at hcoinv
    obtain ⟨a, ha⟩ := hcoinv
    have hap : Bialgebra.IsPrimitiveElem k a := by
      rw [Bialgebra.isPrimitiveElem_iff_comul_eq_tmul_add_tmul]
      apply TensorProduct.map_injective_of_flat_flat f.hom.toLinearMap f.hom.toLinearMap
        h.faithfullyFlat.injective h.faithfullyFlat.injective
      have hcomul : TensorProduct.map f.hom.toLinearMap f.hom.toLinearMap
          (Coalgebra.comul (R := k) a) = Coalgebra.comul (R := k) (f.hom a) :=
        CoalgHomClass.map_comp_comul_apply f.hom a
      rw [hcomul, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul]
      have hfa : f.hom a = p.val := ha
      change _ = f.hom 1 ⊗ₜ[k] f.hom a + f.hom a ⊗ₜ[k] f.hom 1
      rw [map_one, hfa]
      exact p.property.comul_eq_tmul_add_tmul
    exact ⟨⟨a, hap⟩, Subtype.ext ha⟩
  · rintro ⟨a, rfl⟩
    apply Subtype.ext
    apply Subtype.ext
    change q.hom (f.hom a.val) = 0
    have hcomp := congrArg (fun g : H ⟶ N ↦ g.hom a.val) h.comp_eq_unit_comp_counit
    simpa [a.property.counit_eq_zero] using hcomp

/-- Right-factor invariance of `1 ⊗ x - Δ x + x ⊗ 1` for a lift `x` of `v ∈ Prim(N)`. -/
private theorem defect_mem_ker_lTensor_kernelTransDefect
    {v : PrimitiveFunctions k N} {x : P}
    (hx : Algebra.TensorProduct.map (AlgHom.id k P) q.hom.toAlgHom (Coalgebra.comul x) =
      x ⊗ₜ[k] (1 : N) + (1 : P) ⊗ₜ[k] v.val) :
    (1 : P) ⊗ₜ[k] x - Coalgebra.comul x + x ⊗ₜ[k] (1 : P) ∈
      LinearMap.ker ((kernelTransDefect q).lTensor P) := by
  rw [LinearMap.mem_ker]
  have hΔ : ((Algebra.TensorProduct.map (AlgHom.id k P) q.hom.toAlgHom).toLinearMap.comp
      (Coalgebra.comul : P →ₗ[k] P ⊗[k] P)).lTensor P (Coalgebra.comul (R := k) x) =
      ((TensorProduct.mk k P N).flip 1).lTensor P (Coalgebra.comul (R := k) x) +
        (1 : P) ⊗ₜ[k] ((1 : P) ⊗ₜ[k] v.val) := by
    have hcomm : ((Algebra.TensorProduct.map (AlgHom.id k P) q.hom.toAlgHom).toLinearMap.comp
        (Coalgebra.comul : P →ₗ[k] P ⊗[k] P)).lTensor P (Coalgebra.comul (R := k) x) =
        (TensorProduct.assoc k P P N)
          (((Coalgebra.comul : P →ₗ[k] P ⊗[k] P).rTensor N)
            (Algebra.TensorProduct.map (AlgHom.id k P) q.hom.toAlgHom (Coalgebra.comul x))) := by
      rw [LinearMap.lTensor_comp_apply, ← Coalgebra.coassoc_apply]
      have hstep : ∀ s : (P ⊗[k] P) ⊗[k] P,
          (Algebra.TensorProduct.map (AlgHom.id k P) q.hom.toAlgHom).toLinearMap.lTensor P
            (TensorProduct.assoc k P P P s) =
          TensorProduct.assoc k P P N
            ((TensorProduct.map (LinearMap.id : P ⊗[k] P →ₗ[k] P ⊗[k] P)
              q.hom.toLinearMap) s) := by
        intro s
        induction s with
        | tmul ab c =>
          induction ab with
          | tmul a b => simp
          | add y z hy hz =>
            simp only [TensorProduct.add_tmul, map_add] at hy hz ⊢
            rw [hy, hz]
        | add s₁ s₂ hs₁ hs₂ =>
          simp only [map_add] at hs₁ hs₂ ⊢
          rw [hs₁, hs₂]
      rw [hstep]
      congr 1
      generalize Coalgebra.comul (R := k) x = t
      induction t with
      | tmul a b =>
        simp only [LinearMap.rTensor_tmul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
          BialgHom.coe_toAlgHom]
        generalize Coalgebra.comul (R := k) a = u
        induction u with
        | tmul a₁ a₂ => simp
        | add u₁ u₂ hu₁ hu₂ =>
          simp only [TensorProduct.add_tmul, map_add] at hu₁ hu₂ ⊢
          rw [hu₁, hu₂]
      | add t₁ t₂ ht₁ ht₂ =>
        simp only [map_add] at ht₁ ht₂ ⊢
        rw [ht₁, ht₂]
    rw [hcomm, hx, map_add, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, Bialgebra.comul_one,
      Algebra.TensorProduct.one_def, map_add, TensorProduct.assoc_tmul]
    congr 1
    generalize Coalgebra.comul (R := k) x = t
    induction t with
    | tmul a b => simp
    | add t₁ t₂ ht₁ ht₂ => simp only [TensorProduct.add_tmul, map_add, ht₁, ht₂]
  have h1x : ((Algebra.TensorProduct.map (AlgHom.id k P) q.hom.toAlgHom).toLinearMap.comp
      (Coalgebra.comul : P →ₗ[k] P ⊗[k] P)).lTensor P ((1 : P) ⊗ₜ[k] x) =
      ((TensorProduct.mk k P N).flip 1).lTensor P ((1 : P) ⊗ₜ[k] x) +
        (1 : P) ⊗ₜ[k] ((1 : P) ⊗ₜ[k] v.val) := by
    simp only [LinearMap.lTensor_tmul, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      LinearMap.flip_apply, TensorProduct.mk_apply, hx, TensorProduct.tmul_add]
  have hx1 : ((Algebra.TensorProduct.map (AlgHom.id k P) q.hom.toAlgHom).toLinearMap.comp
      (Coalgebra.comul : P →ₗ[k] P ⊗[k] P)).lTensor P (x ⊗ₜ[k] (1 : P)) =
      ((TensorProduct.mk k P N).flip 1).lTensor P (x ⊗ₜ[k] (1 : P)) := by
    simp [Bialgebra.comul_one, Algebra.TensorProduct.one_def]
  simp only [kernelTransDefect, LinearMap.lTensor_sub, LinearMap.sub_apply, map_add, map_sub,
    hΔ, h1x, hx1]
  abel

/-- Left-factor invariance of `1 ⊗ x - Δ x + x ⊗ 1` for an `H`-invariant `v ∈ Prim(N)^H`. -/
private theorem defect_mem_ker_rTensor_kernelTransDefect (h : IsShortExact f q)
    {v : PrimitiveFunctions k N} (hv_inv : adjointKernelCoactP h v.val = v.val ⊗ₜ[k] (1 : P))
    {x : P}
    (hx : Algebra.TensorProduct.map (AlgHom.id k P) q.hom.toAlgHom (Coalgebra.comul x) =
      x ⊗ₜ[k] (1 : N) + (1 : P) ⊗ₜ[k] v.val) :
    (1 : P) ⊗ₜ[k] x - Coalgebra.comul x + x ⊗ₜ[k] (1 : P) ∈
      LinearMap.ker ((kernelTransDefect q).rTensor P) := by
  rw [LinearMap.mem_ker]
  let A := (P ⊗[k] N) ⊗[k] P
  let g₁ : WithConv (P →ₐ[k] A) :=
    toConv (Algebra.TensorProduct.includeLeft.comp Algebra.TensorProduct.includeLeft)
  let nN : WithConv (N →ₐ[k] A) :=
    toConv (Algebra.TensorProduct.includeLeft.comp Algebra.TensorProduct.includeRight)
  let n : WithConv (P →ₐ[k] A) := BialgHom.mapDomain q.hom nN
  let g₂ : WithConv (P →ₐ[k] A) := toConv Algebra.TensorProduct.includeRight
  have hmul_x : ∀ (g : WithConv (P →ₐ[k] A)) (mN : WithConv (N →ₐ[k] A)),
      (g * BialgHom.mapDomain q.hom mN).ofConv x = g.ofConv x + mN.ofConv v.val := by
    intro g mN
    rw [AlgHom.convMul_apply]
    have hlift : Algebra.TensorProduct.lift g.ofConv (BialgHom.mapDomain q.hom mN).ofConv
        (fun _ _ ↦ Commute.all _ _) =
        (Algebra.TensorProduct.lift g.ofConv mN.ofConv (fun _ _ ↦ Commute.all _ _)).comp
          (Algebra.TensorProduct.map (AlgHom.id k P) q.hom.toAlgHom) := by
      ext a <;> simp
    rw [hlift, AlgHom.comp_apply, hx, map_add, Algebra.TensorProduct.lift_tmul,
      Algebra.TensorProduct.lift_tmul, map_one, map_one, mul_one, one_mul]
  let mN : WithConv (N →ₐ[k] A) :=
    toConv ((Algebra.TensorProduct.productMap nN.ofConv g₂.ofConv).comp (adjointKernelCoactP h))
  have hconj : g₂⁻¹ * n * g₂ = BialgHom.mapDomain q.hom mN := by
    apply ofConv_injective
    ext y
    rw [BialgHom.mapDomain_apply_apply, ofConv_toConv, AlgHom.comp_apply, adjointKernelCoactP_apply]
    have hprod : (Algebra.TensorProduct.productMap nN.ofConv g₂.ofConv).comp
        (Algebra.TensorProduct.map q.hom.toAlgHom (AlgHom.id k P)) =
        Algebra.TensorProduct.productMap n.ofConv g₂.ofConv := by
      ext a <;> simp [n]
    rw [← AlgHom.comp_apply, hprod]
    exact (AlgHom.congr_fun (productMap_comp_conjugationCoactAlgHom (R := k) (H := P) n g₂) y).symm
  have hmNv : mN.ofConv v.val = nN.ofConv v.val := by simp [mN, hv_inv]
  have htriple : ((g₁ * n) * g₂).ofConv x = (g₁ * g₂).ofConv x + nN.ofConv v.val := by
    have hgrp : (g₁ * n) * g₂ = (g₁ * g₂) * (g₂⁻¹ * n * g₂) := by
      refine (fun {G : Type u} [Group G] (a b c : G) ↦ ?_) g₁ n g₂
      simp [mul_assoc]
    rw [hgrp, hconj, hmul_x, hmNv]
  have hpair : (g₁ * n).ofConv x = g₁.ofConv x + nN.ofConv v.val := hmul_x g₁ nN
  have hmapL : ∀ t : P ⊗[k] P,
      ((Algebra.TensorProduct.map (AlgHom.id k P) q.hom.toAlgHom).toLinearMap.comp
        (Coalgebra.comul : P →ₗ[k] P ⊗[k] P)).rTensor P t =
      Algebra.TensorProduct.lift (g₁ * n).ofConv g₂.ofConv (fun _ _ ↦ Commute.all _ _) t := by
    intro t
    have hg₁n : (g₁ * n).ofConv =
        (Algebra.TensorProduct.includeLeft : P ⊗[k] N →ₐ[k] A).comp
          ((Algebra.TensorProduct.map (AlgHom.id k P) q.hom.toAlgHom).comp
            (Bialgebra.comulAlgHom k P)) := by
      ext y
      rw [AlgHom.convMul_apply]
      have hl : Algebra.TensorProduct.lift g₁.ofConv n.ofConv (fun _ _ ↦ Commute.all _ _) =
          (Algebra.TensorProduct.includeLeft : P ⊗[k] N →ₐ[k] A).comp
            (Algebra.TensorProduct.map (AlgHom.id k P) q.hom.toAlgHom) := by
        ext a <;> simp [g₁, n, nN]
      rw [hl]
      rfl
    induction t with
    | tmul a b =>
      rw [LinearMap.rTensor_tmul, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        Algebra.TensorProduct.lift_tmul, hg₁n]
      simp only [AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply,
        Bialgebra.comulAlgHom_apply, g₂, A, Algebra.TensorProduct.includeRight_apply,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    | add t₁ t₂ ht₁ ht₂ =>
      simp only [map_add] at ht₁ ht₂ ⊢
      rw [ht₁, ht₂]
  have hmapR : ∀ t : P ⊗[k] P,
      ((TensorProduct.mk k P N).flip 1).rTensor P t =
      Algebra.TensorProduct.lift g₁.ofConv g₂.ofConv (fun _ _ ↦ Commute.all _ _) t := by
    intro t
    induction t with
    | tmul a b =>
      simp only [LinearMap.rTensor_tmul, LinearMap.flip_apply, TensorProduct.mk_apply,
        Algebra.TensorProduct.lift_tmul, g₁, g₂, A, AlgHom.comp_apply,
        Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    | add t₁ t₂ ht₁ ht₂ => simp only [map_add, ht₁, ht₂]
  let ω : P ⊗[k] P := (1 : P) ⊗ₜ[k] x - Coalgebra.comul x + x ⊗ₜ[k] (1 : P)
  have h1 : ((Algebra.TensorProduct.map (AlgHom.id k P) q.hom.toAlgHom).toLinearMap.comp
      (Coalgebra.comul : P →ₗ[k] P ⊗[k] P)).rTensor P ω =
      g₂.ofConv x - ((g₁ * n) * g₂).ofConv x + (g₁ * n).ofConv x := by
    rw [hmapL]
    simp only [ω, map_add, map_sub, Algebra.TensorProduct.lift_tmul, map_one, one_mul, mul_one,
      ← AlgHom.convMul_apply]
  have h2 : ((TensorProduct.mk k P N).flip 1).rTensor P ω =
      g₂.ofConv x - (g₁ * g₂).ofConv x + g₁.ofConv x := by
    rw [hmapR]
    simp only [ω, map_add, map_sub, Algebra.TensorProduct.lift_tmul, map_one, one_mul, mul_one,
      ← AlgHom.convMul_apply]
  change (kernelTransDefect q).rTensor P ω = 0
  simp only [kernelTransDefect, LinearMap.rTensor_sub, LinearMap.sub_apply, h1, h2, htriple, hpair]
  abel

/-- If `x ∈ P` satisfies `(id_P ⊗ q)(Δ_P x) = x ⊗ 1 + 1 ⊗ v` for an `H`-invariant kernel
primitive `v ∈ Prim(N)^H`, then the Hochschild 2-cochain `d¹(1 ⊗ x)` lies in the image of
`trivialCochainsPullback f.hom 2`. -/
private theorem d_one_mem_range_pullback (h : IsShortExact f q)
    {v : PrimitiveFunctions k N} (hv_inv : adjointKernelCoactP h v.val = v.val ⊗ₜ[k] (1 : P))
    {x : P}
    (hx : Algebra.TensorProduct.map (AlgHom.id k P) q.hom.toAlgHom (Coalgebra.comul x) =
      x ⊗ₜ[k] (1 : N) + (1 : P) ⊗ₜ[k] v.val) :
    letI : Comodule k P k := Comodule.trivial
    letI : Comodule k H k := Comodule.trivial
    Comodule.hochschildDifferential k P k 1 ((1 : k) ⊗ₜ[k] x) ∈
      LinearMap.range (trivialCochainsPullback f.hom 2) := by
  let _ : Comodule k P k := Comodule.trivial
  let _ : Comodule k H k := Comodule.trivial
  let ω : P ⊗[k] P := (1 : P) ⊗ₜ[k] x - Coalgebra.comul x + x ⊗ₜ[k] (1 : P)
  have hω_eq : cochainsTwoEquiv (k := k) P (Comodule.hochschildDifferential k P k 1 ((1 : k) ⊗ₜ[k] x)) =
      ω := hochschild_d_one k P x
  have hinter : ω ∈ LinearMap.range
      (TensorProduct.map (LinearMap.ker (kernelTransDefect q)).subtype
        (LinearMap.ker (kernelTransDefect q)).subtype) := by
    rw [← LinearMap.ker_rTensor_inf_ker_lTensor]
    exact ⟨defect_mem_ker_rTensor_kernelTransDefect h hv_inv hx,
      defect_mem_ker_lTensor_kernelTransDefect hx⟩
  rw [ker_kernelTransDefect_eq_range h] at hinter
  obtain ⟨t, ht⟩ := hinter
  let e : H ≃ₗ[k] LinearMap.range f.hom.toLinearMap :=
    LinearEquiv.ofInjective f.hom.toLinearMap h.faithfullyFlat.injective
  let z : H ⊗[k] H := TensorProduct.map e.symm.toLinearMap e.symm.toLinearMap t
  have hz : TensorProduct.map f.hom.toLinearMap f.hom.toLinearMap z = ω := by
    dsimp only [z]
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp]
    have hcomp : f.hom.toLinearMap.comp e.symm.toLinearMap =
        (LinearMap.range f.hom.toLinearMap).subtype := by
      ext ⟨y, hy⟩
      exact congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)
    rw [hcomp, ht]
  refine ⟨(cochainsTwoEquiv (k := k) H).symm z, ?_⟩
  apply (cochainsTwoEquiv (k := k) P).injective
  rw [cochainsTwoEquiv_natural, LinearEquiv.apply_symm_apply, hz, hω_eq]

/-- A chosen lift `x ∈ P` for an `H`-invariant kernel primitive `v`, packaged together with the
resulting 2-cocycle in `cochains k H k 2`. -/
theorem exists_transgression_cocycle (h : IsShortExact f q)
    (v : letI := adjointKernelPrimitiveComodule h
      Comodule.fixedSubcomodule k H (PrimitiveFunctions k N)) :
    letI : Comodule k H k := Comodule.trivial
    letI : Comodule k P k := Comodule.trivial
    ∃ (x : P) (c : Comodule.hochschildCochains k H k 2),
      q.hom x = v.val.val ∧
      Algebra.TensorProduct.map (AlgHom.id k P) q.hom.toAlgHom (Coalgebra.comul x) =
        x ⊗ₜ[k] (1 : N) + (1 : P) ⊗ₜ[k] v.val.val ∧
      trivialCochainsPullback f.hom 2 c = Comodule.hochschildDifferential k P k 1 ((1 : k) ⊗ₜ[k] x) ∧
      Comodule.hochschildDifferential k H k 2 c = 0 := by
  let _ : Comodule k H k := Comodule.trivial
  let _ : Comodule k P k := Comodule.trivial
  obtain ⟨x, hqx, hx⟩ := exists_lift_rightTrans_eq_add_tmul h v.val
  have hv_inv : adjointKernelCoactP h v.val.val = v.val.val ⊗ₜ[k] (1 : P) :=
    (mem_fixedSubcomodule_adjointKernelPrimitive_iff h v.val).mp v.property
  obtain ⟨c, hc⟩ := d_one_mem_range_pullback h hv_inv hx
  refine ⟨x, c, hqx, hx, hc, ?_⟩
  apply trivialCochainsPullback_injective f.hom h.faithfullyFlat.injective 3
  rw [map_zero, ← LinearMap.comp_apply, ← d_trivialCochainsPullback f.hom 2,
    LinearMap.comp_apply, hc, Comodule.hochschildDifferential_hochschildDifferential]

/-- Two 2-cocycles in `cochains k H k 2` whose difference is a coboundary have the same
cohomology class in `rationalCohomology k H 2`. -/
private theorem homologyπ_cocyclesMk_eq_of_sub_eq_d {A : Type u} [CommRing A] [Bialgebra k A]
    {c₁ c₂ : letI : Comodule k A k := Comodule.trivial; Comodule.hochschildCochains k A k 2}
    (hc₁ : letI : Comodule k A k := Comodule.trivial; Comodule.hochschildDifferential k A k 2 c₁ = 0)
    (hc₂ : letI : Comodule k A k := Comodule.trivial; Comodule.hochschildDifferential k A k 2 c₂ = 0)
    (w : letI : Comodule k A k := Comodule.trivial; Comodule.hochschildCochains k A k 1)
    (hw : letI : Comodule k A k := Comodule.trivial; Comodule.hochschildDifferential k A k 1 w = c₁ - c₂) :
    letI : Comodule k A k := Comodule.trivial
    ((Comodule.hochschildComplex k A k).homologyπ 2).hom
        (Comodule.Cohomology.cocyclesMk c₁ hc₁) =
      ((Comodule.hochschildComplex k A k).homologyπ 2).hom
        (Comodule.Cohomology.cocyclesMk c₂ hc₂) := by
  let _ : Comodule k A k := Comodule.trivial
  set C := Comodule.hochschildComplex k A k
  rw [← sub_eq_zero, ← map_sub]
  have hsub : Comodule.Cohomology.cocyclesMk c₁ hc₁ - Comodule.Cohomology.cocyclesMk c₂ hc₂ =
      (C.toCycles 1 2).hom w := by
    apply (ConcreteCategory.mono_iff_injective_of_preservesPullback (C.iCycles 2)).mp inferInstance
    rw [map_sub, Comodule.Cohomology.iCycles_cocyclesMk, Comodule.Cohomology.iCycles_cocyclesMk]
    have hcomp := congrArg (fun g ↦ g.hom w) (C.toCycles_i 1 2)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, Comodule.hochschildComplex_d,
      ModuleCat.hom_ofHom, C] at hcomp
    exact hw.symm.trans hcomp.symm
  rw [hsub]
  have hcomp := congrArg (fun g ↦ g.hom w) (C.toCycles_comp_homologyπ 1 2)
  simp only [ModuleCat.hom_comp, ModuleCat.hom_zero] at hcomp
  exact hcomp

/-- A 2-cocycle has trivial class in `rationalCohomology k H 2` if and only if it is a
coboundary. -/
private theorem homologyπ_cocyclesMk_eq_zero_iff {A : Type u} [CommRing A] [Bialgebra k A]
    (c : letI : Comodule k A k := Comodule.trivial; Comodule.hochschildCochains k A k 2)
    (hc : letI : Comodule k A k := Comodule.trivial; Comodule.hochschildDifferential k A k 2 c = 0) :
    letI : Comodule k A k := Comodule.trivial
    ((Comodule.hochschildComplex k A k).homologyπ 2).hom
        (Comodule.Cohomology.cocyclesMk c hc) = 0 ↔
      ∃ w : Comodule.hochschildCochains k A k 1, Comodule.hochschildDifferential k A k 1 w = c := by
  let _ : Comodule k A k := Comodule.trivial
  set C := Comodule.hochschildComplex k A k
  constructor
  · intro h0
    let S := ShortComplex.mk (C.toCycles 1 2) (C.homologyπ 2) (C.toCycles_comp_homologyπ 1 2)
    have hex' : S.Exact :=
      ShortComplex.exact_of_g_is_cokernel S (C.homologyIsCokernel 1 2 (by simp))
    obtain ⟨w, hw⟩ := (ShortComplex.moduleCat_exact_iff S).mp hex'
      (Comodule.Cohomology.cocyclesMk c hc) h0
    refine ⟨w, ?_⟩
    have hi := congrArg (C.iCycles 2).hom hw
    have hto := congrArg (fun g ↦ g.hom w) (C.toCycles_i 1 2)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, Comodule.hochschildComplex_d,
      Comodule.Cohomology.iCycles_cocyclesMk, C] at hi hto
    exact hto.symm.trans hi
  · rintro ⟨w, hw⟩
    have h0 : Comodule.hochschildDifferential k A k 2 (0 : Comodule.hochschildCochains k A k 2) = 0 :=
      LinearMap.map_zero _
    have hzero :
        Comodule.Cohomology.cocyclesMk (0 : Comodule.hochschildCochains k A k 2) h0 = 0 := by
      apply (ConcreteCategory.mono_iff_injective_of_preservesPullback (C.iCycles 2)).mp
        inferInstance
      rw [Comodule.Cohomology.iCycles_cocyclesMk, map_zero]
      rfl
    rw [← map_zero ((C.homologyπ 2).hom), ← hzero]
    exact homologyπ_cocyclesMk_eq_of_sub_eq_d hc h0 w (by simpa using hw)

/-- The cohomology class in `H²(H, k)` attached to an `H`-invariant kernel primitive does not
depend on the choice of lift `x ∈ P`. -/
theorem transgression_class_unique (h : IsShortExact f q)
    {v : letI := adjointKernelPrimitiveComodule h
      Comodule.fixedSubcomodule k H (PrimitiveFunctions k N)}
    {x₁ x₂ : P}
    {c₁ c₂ : letI : Comodule k H k := Comodule.trivial; Comodule.hochschildCochains k H k 2}
    (hx₁ : Algebra.TensorProduct.map (AlgHom.id k P) q.hom.toAlgHom (Coalgebra.comul x₁) =
      x₁ ⊗ₜ[k] (1 : N) + (1 : P) ⊗ₜ[k] v.val.val)
    (hx₂ : Algebra.TensorProduct.map (AlgHom.id k P) q.hom.toAlgHom (Coalgebra.comul x₂) =
      x₂ ⊗ₜ[k] (1 : N) + (1 : P) ⊗ₜ[k] v.val.val)
    (hc₁ : letI : Comodule k H k := Comodule.trivial; letI : Comodule k P k := Comodule.trivial
      trivialCochainsPullback f.hom 2 c₁ = Comodule.hochschildDifferential k P k 1 ((1 : k) ⊗ₜ[k] x₁))
    (hc₂ : letI : Comodule k H k := Comodule.trivial; letI : Comodule k P k := Comodule.trivial
      trivialCochainsPullback f.hom 2 c₂ = Comodule.hochschildDifferential k P k 1 ((1 : k) ⊗ₜ[k] x₂))
    (hd₁ : letI : Comodule k H k := Comodule.trivial; Comodule.hochschildDifferential k H k 2 c₁ = 0)
    (hd₂ : letI : Comodule k H k := Comodule.trivial; Comodule.hochschildDifferential k H k 2 c₂ = 0) :
    letI : Comodule k H k := Comodule.trivial
    ((Comodule.hochschildComplex k H k).homologyπ 2).hom
        (Comodule.Cohomology.cocyclesMk c₁ hd₁) =
      ((Comodule.hochschildComplex k H k).homologyπ 2).hom
        (Comodule.Cohomology.cocyclesMk c₂ hd₂) := by
  let _ : Comodule k H k := Comodule.trivial
  let _ : Comodule k P k := Comodule.trivial
  have hdiff : x₁ - x₂ ∈ LinearMap.ker (kernelTransDefect q) := by
    rw [LinearMap.mem_ker, kernelTransDefect, LinearMap.sub_apply, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply, map_sub, map_sub, hx₁, hx₂, LinearMap.flip_apply,
      TensorProduct.mk_apply, TensorProduct.sub_tmul]
    abel
  rw [ker_kernelTransDefect_eq_range h] at hdiff
  obtain ⟨a, ha⟩ := hdiff
  refine homologyπ_cocyclesMk_eq_of_sub_eq_d hd₁ hd₂ ((1 : k) ⊗ₜ[k] a) ?_
  apply trivialCochainsPullback_injective f.hom h.faithfullyFlat.injective 2
  rw [map_sub, hc₁, hc₂, ← map_sub, ← TensorProduct.tmul_sub, ← LinearMap.comp_apply,
    ← d_trivialCochainsPullback f.hom 1, LinearMap.comp_apply]
  have h1 : trivialCochainsPullback f.hom 1 ((1 : k) ⊗ₜ[k] a) = (1 : k) ⊗ₜ[k] (x₁ - x₂) := by
    simpa [trivialCochainsPullback] using congrArg ((1 : k) ⊗ₜ[k] ·) ha
  rw [h1]

/-- The explicit transgression map `Prim(O(N))^H →ₗ[k] H²(H, k)` in the 5-term
inflation–restriction sequence, constructed directly on Hochschild cochains. -/
def kernelPrimitiveTransgression (h : IsShortExact f q) :
    letI := adjointKernelPrimitiveComodule h
    Comodule.fixedSubcomodule k H (PrimitiveFunctions k N) →ₗ[k] rationalCohomology k H 2 := by
  let _ := adjointKernelPrimitiveComodule h
  let _ : Comodule k H k := Comodule.trivial
  let _ : Comodule k P k := Comodule.trivial
  let φ (v : Comodule.fixedSubcomodule k H (PrimitiveFunctions k N)) : rationalCohomology k H 2 :=
    let data := Classical.choose_spec (exists_transgression_cocycle h v)
    let c := Classical.choose data
    let hc := Classical.choose_spec data
    ((Comodule.hochschildComplex k H k).homologyπ 2).hom
      (Comodule.Cohomology.cocyclesMk c hc.2.2.2)
  have hφ_eq : ∀ (v : Comodule.fixedSubcomodule k H (PrimitiveFunctions k N))
      (x : P) (c : Comodule.hochschildCochains k H k 2),
      Algebra.TensorProduct.map (AlgHom.id k P) q.hom.toAlgHom (Coalgebra.comul x) =
        x ⊗ₜ[k] (1 : N) + (1 : P) ⊗ₜ[k] v.val.val →
      trivialCochainsPullback f.hom 2 c = Comodule.hochschildDifferential k P k 1 ((1 : k) ⊗ₜ[k] x) →
      (hd : Comodule.hochschildDifferential k H k 2 c = 0) →
      φ v = ((Comodule.hochschildComplex k H k).homologyπ 2).hom
        (Comodule.Cohomology.cocyclesMk c hd) := by
    intro v x c hx hc hd
    let data := Classical.choose_spec (exists_transgression_cocycle h v)
    let c₀ := Classical.choose data
    let hc₀ := Classical.choose_spec data
    exact transgression_class_unique h hc₀.2.1 hx hc₀.2.2.1 hc hc₀.2.2.2 hd
  refine
    { toFun := φ
      map_add' := fun v₁ v₂ ↦ ?_
      map_smul' := fun r v ↦ ?_ }
  · obtain ⟨x₁, c₁, _, hx₁, hc₁, hd₁⟩ := exists_transgression_cocycle h v₁
    obtain ⟨x₂, c₂, _, hx₂, hc₂, hd₂⟩ := exists_transgression_cocycle h v₂
    have hx12 : Algebra.TensorProduct.map (AlgHom.id k P) q.hom.toAlgHom
        (Coalgebra.comul (x₁ + x₂)) =
        (x₁ + x₂) ⊗ₜ[k] (1 : N) + (1 : P) ⊗ₜ[k] (v₁ + v₂).val.val := by
      have hv12 : (v₁ + v₂).val.val = v₁.val.val + v₂.val.val := rfl
      rw [hv12, TensorProduct.tmul_add]
      simp only [map_add, hx₁, hx₂, TensorProduct.add_tmul]
      abel
    have hc12 : trivialCochainsPullback f.hom 2 (c₁ + c₂) =
        Comodule.hochschildDifferential k P k 1 ((1 : k) ⊗ₜ[k] (x₁ + x₂)) := by
      rw [map_add, hc₁, hc₂, TensorProduct.tmul_add, map_add]
    have hd12 : Comodule.hochschildDifferential k H k 2 (c₁ + c₂) = 0 := by
      rw [map_add, hd₁, hd₂, add_zero]
    rw [hφ_eq (v₁ + v₂) (x₁ + x₂) (c₁ + c₂) hx12 hc12 hd12,
      hφ_eq v₁ x₁ c₁ hx₁ hc₁ hd₁, hφ_eq v₂ x₂ c₂ hx₂ hc₂ hd₂, ← map_add]
    congr 1
    apply (ConcreteCategory.mono_iff_injective_of_preservesPullback
      ((Comodule.hochschildComplex k H k).iCycles 2)).mp inferInstance
    simp
    rfl
  · obtain ⟨x, c, _, hx, hc, hd⟩ := exists_transgression_cocycle h v
    have hxr : Algebra.TensorProduct.map (AlgHom.id k P) q.hom.toAlgHom
        (Coalgebra.comul (r • x)) =
        (r • x) ⊗ₜ[k] (1 : N) + (1 : P) ⊗ₜ[k] (r • v).val.val := by
      have hvr : (r • v).val.val = r • v.val.val := rfl
      rw [hvr]
      simp only [map_smul, hx, smul_add, TensorProduct.smul_tmul', TensorProduct.tmul_smul]
    have hcr : trivialCochainsPullback f.hom 2 (r • c) =
        Comodule.hochschildDifferential k P k 1 ((1 : k) ⊗ₜ[k] (r • x)) := by
      rw [map_smul, hc, TensorProduct.tmul_smul, map_smul]
    have hdr : Comodule.hochschildDifferential k H k 2 (r • c) = 0 := by
      rw [map_smul, hd, smul_zero]
    rw [hφ_eq (r • v) (r • x) (r • c) hxr hcr hdr, hφ_eq v x c hx hc hd, RingHom.id_apply,
      ← map_smul]
    congr 1
    apply (ConcreteCategory.mono_iff_injective_of_preservesPullback
      ((Comodule.hochschildComplex k H k).iCycles 2)).mp inferInstance
    simp
    rfl

/-- Evaluating `kernelPrimitiveTransgression h` on any lift `(x, c)`. -/
theorem kernelPrimitiveTransgression_eq (h : IsShortExact f q)
    (v : letI := adjointKernelPrimitiveComodule h
      Comodule.fixedSubcomodule k H (PrimitiveFunctions k N))
    (x : P)
    (c : letI : Comodule k H k := Comodule.trivial; Comodule.hochschildCochains k H k 2)
    (hx : Algebra.TensorProduct.map (AlgHom.id k P) q.hom.toAlgHom (Coalgebra.comul x) =
      x ⊗ₜ[k] (1 : N) + (1 : P) ⊗ₜ[k] v.val.val)
    (hc : letI : Comodule k H k := Comodule.trivial; letI : Comodule k P k := Comodule.trivial
      trivialCochainsPullback f.hom 2 c = Comodule.hochschildDifferential k P k 1 ((1 : k) ⊗ₜ[k] x))
    (hd : letI : Comodule k H k := Comodule.trivial; Comodule.hochschildDifferential k H k 2 c = 0) :
    letI : Comodule k H k := Comodule.trivial
    kernelPrimitiveTransgression h v =
      ((Comodule.hochschildComplex k H k).homologyπ 2).hom
        (Comodule.Cohomology.cocyclesMk c hd) := by
  let _ := adjointKernelPrimitiveComodule h
  let _ : Comodule k H k := Comodule.trivial
  let _ : Comodule k P k := Comodule.trivial
  let data := Classical.choose_spec (exists_transgression_cocycle h v)
  let c₀ := Classical.choose data
  let hc₀ := Classical.choose_spec data
  exact transgression_class_unique h hc₀.2.1 hx hc₀.2.2.1 hc hc₀.2.2.2 hd

/-- Exactness at `Prim(O(N))^H`: `ker(transgression) = range(q*)`. -/
theorem ker_kernelPrimitiveTransgression_eq_range (h : IsShortExact f q) :
    LinearMap.ker (kernelPrimitiveTransgression h) =
      LinearMap.range (kernelPrimitiveRestrict h) := by
  let _ := adjointKernelPrimitiveComodule h
  let _ : Comodule k H k := Comodule.trivial
  let _ : Comodule k P k := Comodule.trivial
  ext v
  rw [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro hv0
    obtain ⟨x, c, hqx, hx, hc, hd⟩ := exists_transgression_cocycle h v
    rw [kernelPrimitiveTransgression_eq h v x c hx hc hd,
      homologyπ_cocyclesMk_eq_zero_iff] at hv0
    obtain ⟨w, hw⟩ := hv0
    let a : H := TensorProduct.lid k H w
    have hw_eq : (1 : k) ⊗ₜ[k] a = w := (TensorProduct.lid k H).symm_apply_apply w
    let p : P := x - f.hom a
    have hp : Bialgebra.IsPrimitiveElem k p := by
      rw [← hochschild_one_cocycle_iff k P p]
      change Comodule.hochschildDifferential k P k 1 ((1 : k) ⊗ₜ[k] (x - f.hom a)) = 0
      rw [TensorProduct.tmul_sub, map_sub, ← hc, ← hw, ← hw_eq]
      have h1 : (1 : k) ⊗ₜ[k] f.hom a = trivialCochainsPullback f.hom 1 ((1 : k) ⊗ₜ[k] a) := by
        simp [trivialCochainsPullback]
      have hd1 := LinearMap.congr_fun (d_trivialCochainsPullback f.hom 1) ((1 : k) ⊗ₜ[k] a)
      simp only [LinearMap.comp_apply] at hd1
      rw [h1, hd1, sub_self]
    refine ⟨⟨p, hp⟩, Subtype.ext (Subtype.ext ?_)⟩
    change q.hom (x - f.hom a) = v.val.val
    have hcomp := congrArg (fun g : H ⟶ N ↦ g.hom a) h.comp_eq_unit_comp_counit
    have hqfa : q.hom (f.hom a) = algebraMap k N (Coalgebra.counit (R := k) a) := by
      simpa using hcomp
    have hεa : Coalgebra.counit (R := k) a = 0 := by
      have hεp : Coalgebra.counit (R := k) (q.hom p) = 0 := by
        rw [CoalgHomClass.counit_comp_apply]
        exact hp.counit_eq_zero
      have hqp : q.hom p = v.val.val - algebraMap k N (Coalgebra.counit (R := k) a) := by
        rw [map_sub, hqx, hqfa]
      rw [hqp, map_sub, v.val.property.counit_eq_zero, zero_sub, neg_eq_zero,
        Bialgebra.counit_algebraMap] at hεp
      exact hεp
    rw [map_sub, hqx, hqfa, hεa, map_zero, sub_zero]
  · rintro ⟨p, rfl⟩
    have hx : Algebra.TensorProduct.map (AlgHom.id k P) q.hom.toAlgHom (Coalgebra.comul p.val) =
        p.val ⊗ₜ[k] (1 : N) + (1 : P) ⊗ₜ[k] (kernelPrimitiveRestrict h p).val.val := by
      rw [p.property.comul_eq_tmul_add_tmul, map_add, Algebra.TensorProduct.map_tmul,
        Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AlgHom.id_apply, map_one,
        kernelPrimitiveRestrict_apply_val, BialgHom.coe_toAlgHom, add_comm]
    have hc : trivialCochainsPullback f.hom 2 (0 : Comodule.hochschildCochains k H k 2) =
        Comodule.hochschildDifferential k P k 1 ((1 : k) ⊗ₜ[k] p.val) := by
      rw [map_zero, (hochschild_one_cocycle_iff k P p.val).mpr p.property]
    rw [kernelPrimitiveTransgression_eq h (kernelPrimitiveRestrict h p) p.val 0 hx hc (map_zero _)]
    exact (homologyπ_cocyclesMk_eq_zero_iff 0 (map_zero _)).mpr ⟨0, map_zero _⟩

/-- A zero object in `ModuleCat k` is a subsingleton. -/
private theorem subsingleton_of_isZero_moduleCat {M : ModuleCat.{u} k}
    (hM : Limits.IsZero M) : Subsingleton M := by
  refine ⟨fun x y ↦ ?_⟩
  have heq := hM.eq_of_tgt
    (ModuleCat.ofHom (LinearMap.toSpanSingleton k M x))
    (ModuleCat.ofHom (LinearMap.toSpanSingleton k M y))
  simpa using congrArg (fun g : ModuleCat.of k k ⟶ M ↦ g.hom (1 : k)) heq

/-- When `H²(H, k) = 0`, every `H`-invariant primitive element of `O(N)` lifts to a primitive
element of `P`. -/
theorem kernelPrimitiveRestrict_surjective_of_isZero_cohomology (h : IsShortExact f q)
    (hH2 : Limits.IsZero (rationalCohomology k H 2)) :
    Function.Surjective (kernelPrimitiveRestrict h) := by
  intro v
  have _ : Subsingleton (rationalCohomology k H 2) := subsingleton_of_isZero_moduleCat hH2
  have hv0 : kernelPrimitiveTransgression h v = 0 := Subsingleton.elim _ _
  have hmem : v ∈ LinearMap.range (kernelPrimitiveRestrict h) := by
    rw [← ker_kernelPrimitiveTransgression_eq_range h]
    exact hv0
  exact hmem

/-- When `H²(H, k) = 0` and `Prim(P) = 0`, every `H`-invariant primitive element of `O(N)` is
zero. -/
theorem subsingleton_fixedSubcomodule_kernelPrimitive (h : IsShortExact f q)
    (hH2 : Limits.IsZero (rationalCohomology k H 2))
    (hP1 : Subsingleton (PrimitiveFunctions k P)) :
    letI := adjointKernelPrimitiveComodule h
    Subsingleton (Comodule.fixedSubcomodule k H (PrimitiveFunctions k N)) := by
  let _ := adjointKernelPrimitiveComodule h
  refine ⟨fun v₁ v₂ ↦ ?_⟩
  obtain ⟨p₁, rfl⟩ := kernelPrimitiveRestrict_surjective_of_isZero_cohomology h hH2 v₁
  obtain ⟨p₂, rfl⟩ := kernelPrimitiveRestrict_surjective_of_isZero_cohomology h hH2 v₂
  rw [Subsingleton.elim p₁ p₂]

/-- Equivalent form taking `H¹(P, k) = 0` in place of `Subsingleton (PrimitiveFunctions k P)`. -/
theorem subsingleton_primitiveFunctions_of_isZero_cohomology_one {A : Type u} [CommRing A]
    [Bialgebra k A] (hA1 : Limits.IsZero (rationalCohomology k A 1)) :
    Subsingleton (PrimitiveFunctions k A) :=
  subsingleton_of_isZero_moduleCat (hA1.of_iso (rationalFirstCohomologyIsoPrimitive k A).symm)

end InflationRestriction

/-! ### Part 3: Unipotent kernel triviality & Hopf-algebra isomorphism `PGL2Arc k ≅ P` -/

section KernelTriviality

variable {k : Type u} [Field k]

/-- The line `k · 1` is a subcomodule of the regular comodule `A` of any bialgebra `A`. -/
private def oneSubcomodule (A : Type u) [CommRing A] [Bialgebra k A] : Subcomodule k A A where
  carrier := Submodule.span k {(1 : A)}
  coact_mem' := by
    intro a ha
    rw [Submodule.mem_span_singleton] at ha
    obtain ⟨c, rfl⟩ := ha
    refine ⟨⟨c • (1 : A), Submodule.mem_span_singleton.mpr ⟨c, rfl⟩⟩ ⊗ₜ[k] (1 : A), ?_⟩
    change (c • (1 : A)) ⊗ₜ[k] (1 : A) = Coalgebra.comul (c • (1 : A))
    rw [map_smul, Bialgebra.comul_one, Algebra.TensorProduct.one_def, TensorProduct.smul_tmul']

/-- Every element of `(span {1}) ⊗ A` maps to a pure tensor `1 ⊗ y` inside `A ⊗ A`. -/
private theorem exists_one_tmul_of_mem_range_oneSubcomodule {A : Type u} [CommRing A]
    [Bialgebra k A] (t : (oneSubcomodule (k := k) A).toSubmodule ⊗[k] A) :
    ∃ y : A, (oneSubcomodule (k := k) A).toSubmodule.subtype.rTensor A t = (1 : A) ⊗ₜ[k] y := by
  induction t with
  | tmul s a =>
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp s.property
    refine ⟨c • a, ?_⟩
    rw [LinearMap.rTensor_tmul, Submodule.subtype_apply, ← hc, TensorProduct.smul_tmul]
  | add t₁ t₂ ht₁ ht₂ =>
    obtain ⟨y₁, hy₁⟩ := ht₁
    obtain ⟨y₂, hy₂⟩ := ht₂
    exact ⟨y₁ + y₂, by rw [map_add, hy₁, hy₂, TensorProduct.tmul_add]⟩

/-- **Unipotent triviality from vanishing primitives.** If a commutative Hopf algebra `N` over a
field `k` is unipotent in the comodule sense (which includes all pro-unipotent affine group
schemes, with no finite-type or characteristic hypothesis) and has no nonzero primitive
elements, then its augmentation ideal is zero (`N ≅ k`). -/
theorem augmentation_eq_bot_of_unipotent_of_primitive_eq_zero
    (N : _root_.CommHopfAlgCat.{u} k)
    (hunip : unipotentCommHopfAlgProperty k N)
    (hprim : ∀ v : N, Bialgebra.IsPrimitiveElem k v → v = 0) :
    HopfIdeal.augmentation k N = ⊥ := by
  let S := oneSubcomodule (k := k) N
  have hsub : Subsingleton (N ⧸ S.toSubmodule) := by
    by_contra hnot
    have _ : Nontrivial (N ⧸ S.toSubmodule) := not_subsingleton_iff_nontrivial.mp hnot
    obtain ⟨q₀, hq₀_ne, hq₀_fix⟩ :=
      Comodule.hasNonzeroFixedVector_iff.mp (hunip.hasNonzeroFixedVector (M := N ⧸ S.toSubmodule))
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective S.toSubmodule q₀
    let p : N := x - algebraMap k N (Coalgebra.counit (R := k) x)
    have hmk : (Submodule.Quotient.mk p : N ⧸ S.toSubmodule) = Submodule.Quotient.mk x := by
      rw [Submodule.Quotient.eq]
      have hsub_eq : p - x = -(Coalgebra.counit (R := k) x • (1 : N)) := by
        simp [p, Algebra.algebraMap_eq_smul_one]
      rw [hsub_eq]
      exact S.toSubmodule.neg_mem (Submodule.mem_span_singleton.mpr ⟨_, rfl⟩)
    have hp_ne : p ≠ 0 := by
      intro hp0
      apply hq₀_ne
      rw [← hmk, hp0, Submodule.Quotient.mk_zero]
    have hp_fix : S.toSubmodule.mkQ.rTensor N (Coalgebra.comul p - p ⊗ₜ[k] (1 : N)) = 0 := by
      rw [map_sub, LinearMap.rTensor_tmul, Submodule.mkQ_apply]
      have hq := hq₀_fix
      rw [← hmk, Subcomodule.quotient_coact, Subcomodule.quotientCoact_mk] at hq
      change TensorProduct.map S.toSubmodule.mkQ LinearMap.id (Comodule.coact p) -
        Submodule.Quotient.mk p ⊗ₜ[k] (1 : N) = 0
      rw [hq, sub_self]
    have hmem : Coalgebra.comul p - p ⊗ₜ[k] (1 : N) ∈
        LinearMap.range (S.toSubmodule.subtype.rTensor N) := by
      rw [← rTensor_mkQ, LinearMap.mem_ker]
      exact hp_fix
    obtain ⟨t, ht⟩ := hmem
    obtain ⟨y, hy⟩ := exists_one_tmul_of_mem_range_oneSubcomodule t
    have hcomul : Coalgebra.comul p = p ⊗ₜ[k] (1 : N) + (1 : N) ⊗ₜ[k] y := by
      rw [← hy, ht]
      abel
    have hεp : Coalgebra.counit (R := k) p = 0 := by simp [p]
    have hy_eq : y = p := by
      let e : N ⊗[k] N →ₗ[k] N :=
        (TensorProduct.lid k N).toLinearMap.comp ((Coalgebra.counit : N →ₗ[k] k).rTensor N)
      have hL : e (Coalgebra.comul p) = p := by simp [e]
      have hR : e (p ⊗ₜ[k] (1 : N) + (1 : N) ⊗ₜ[k] y) = y := by simp [e, hεp]
      rw [← hR, ← hcomul, hL]
    have hp_prim : Bialgebra.IsPrimitiveElem k p := by
      rw [Bialgebra.isPrimitiveElem_iff_comul_eq_tmul_add_tmul, hcomul, hy_eq, add_comm]
    exact hp_ne (hprim p hp_prim)
  apply eq_bot_iff.mpr
  intro a ha
  have hmem : a ∈ S.toSubmodule := by
    rw [← Submodule.Quotient.mk_eq_zero]
    exact Subsingleton.elim _ _
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hmem
  have hc : c = 0 := by
    have h0 : Coalgebra.counit (R := k) (c • (1 : N)) = 0 :=
      (HopfIdeal.mem_augmentation k N).mp ha
    simpa using h0
  simp [hc]

variable {H P N : _root_.CommHopfAlgCat.{u} k} {f : H ⟶ P} {q : P ⟶ N}

/-- If the kernel `O(N)` of a short exact sequence has trivial augmentation ideal, then
`kernelHopfIdeal f = HopfIdeal.augmentation k P`. -/
theorem kernelHopfIdeal_eq_augmentation_of_augmentation_eq_bot (h : IsShortExact f q)
    (hN : HopfIdeal.augmentation k N = ⊥) :
    kernelHopfIdeal f = HopfIdeal.augmentation k P := by
  apply le_antisymm (HopfIdeal.le_augmentation k P _)
  intro x hx
  have hqx : q.hom x ∈ HopfIdeal.augmentation k N := by
    rw [HopfIdeal.mem_augmentation, CoalgHomClass.counit_comp_apply]
    exact (HopfIdeal.mem_augmentation k P).mp hx
  rw [hN, HopfIdeal.mem_bot] at hqx
  have hker : x ∈ RingHom.ker q.hom.toAlgHom.toRingHom := hqx
  rw [h.ker_eq] at hker
  exact HopfIdeal.mem_toIdeal.mp hker

/-- In a short exact sequence `H --f--> P --q--> N`, if `HopfIdeal.augmentation k N = ⊥` then
`f.hom` is bijective. -/
theorem bijective_of_isShortExact_of_augmentation_eq_bot (h : IsShortExact f q)
    (hN : HopfIdeal.augmentation k N = ⊥) :
    Function.Bijective f.hom := by
  refine ⟨h.faithfullyFlat.injective, fun y ↦ ?_⟩
  have hrange : f.hom.toAlgHom.range = ⊤ := by
    rw [← coinvariants_kernelHopfIdeal_eq_range f h.faithfullyFlat,
      kernelHopfIdeal_eq_augmentation_of_augmentation_eq_bot h hN,
      HopfIdeal.coinvariants_augmentation]
  have hy : y ∈ f.hom.toAlgHom.range := hrange.symm ▸ Algebra.mem_top
  exact hy

/-- The Hopf-algebra isomorphism `H ≅ P` obtained when the kernel of a short exact sequence has
trivial augmentation ideal. Its forward morphism is `f`. -/
def isoOfKernelAugmentationEqBot (h : IsShortExact f q) (hN : HopfIdeal.augmentation k N = ⊥) :
    H ≅ P :=
  _root_.CommHopfAlgCat.isoMk
    (BialgEquiv.ofBijective f.hom (bijective_of_isShortExact_of_augmentation_eq_bot h hN))

@[simp]
theorem isoOfKernelAugmentationEqBot_hom (h : IsShortExact f q)
    (hN : HopfIdeal.augmentation k N = ⊥) :
    (isoOfKernelAugmentationEqBot h hN).hom = f := by
  apply _root_.CommHopfAlgCat.hom_ext
  ext x
  exact congrFun
    (BialgEquiv.coe_ofBijective f.hom (bijective_of_isShortExact_of_augmentation_eq_bot h hN)) x

/-- When `H` has trivial `H²(H, k)`, `Prim(P) = 0`, the adjoint `H`-coaction on `Prim(O(N))` is
trivial, and `O(N)` is unipotent, `f : H ⟶ P` is an isomorphism of commutative Hopf algebras. -/
def isoOfKernelUnipotentTrivialAction (h : IsShortExact f q)
    (hH2 : Limits.IsZero (rationalCohomology k H 2))
    (hP1 : Subsingleton (PrimitiveFunctions k P))
    (hact : letI := adjointKernelPrimitiveComodule h
      ∀ v : PrimitiveFunctions k N, Comodule.coact (R := k) (C := H) v = v ⊗ₜ[k] (1 : H))
    (hunip : unipotentCommHopfAlgProperty k N) :
    H ≅ P := by
  let _ := adjointKernelPrimitiveComodule h
  have hfix : Subsingleton (Comodule.fixedSubcomodule k H (PrimitiveFunctions k N)) :=
    subsingleton_fixedSubcomodule_kernelPrimitive h hH2 hP1
  have hprim : ∀ v : N, Bialgebra.IsPrimitiveElem k v → v = 0 := by
    intro v hv
    let v' : Comodule.fixedSubcomodule k H (PrimitiveFunctions k N) :=
      ⟨⟨v, hv⟩, Comodule.mem_fixedSubcomodule.mpr (hact ⟨v, hv⟩)⟩
    exact congrArg (fun z : Comodule.fixedSubcomodule k H (PrimitiveFunctions k N) ↦ z.val.val)
      (Subsingleton.elim v' 0)
  exact isoOfKernelAugmentationEqBot h
    (augmentation_eq_bot_of_unipotent_of_primitive_eq_zero N hunip hprim)

@[simp]
theorem isoOfKernelUnipotentTrivialAction_hom (h : IsShortExact f q)
    (hH2 : Limits.IsZero (rationalCohomology k H 2))
    (hP1 : Subsingleton (PrimitiveFunctions k P))
    (hact : letI := adjointKernelPrimitiveComodule h
      ∀ v : PrimitiveFunctions k N, Comodule.coact (R := k) (C := H) v = v ⊗ₜ[k] (1 : H))
    (hunip : unipotentCommHopfAlgProperty k N) :
    (isoOfKernelUnipotentTrivialAction h hH2 hP1 hact hunip).hom = f := by
  unfold isoOfKernelUnipotentTrivialAction
  exact isoOfKernelAugmentationEqBot_hom h _

/-! ### Specialization to `PGL2Arc k` and integration with finite-jet faithful flatness -/

section PGL2Arc

variable [IsAlgClosed k]

/-- For a short exact sequence `PGL2Arc k --f--> P --q--> N` over an algebraically closed field
with `2 ≠ 0`, if the constant diagonal torus acts trivially on `Prim(O(N))`, `H²(L⁺PGL₂, k) = 0`,
and `Prim(P) = 0`, then `Prim(O(N)) = 0`. -/
theorem primitive_kernel_eq_zero_of_constant_torus
    {P N : _root_.CommHopfAlgCat.{u} k}
    {f : _root_.CommHopfAlgCat.of k (PGL2Arc k) ⟶ P} {q : P ⟶ N}
    (h : IsShortExact f q) (h2 : (2 : k) ≠ 0)
    (hH2 : Limits.IsZero (rationalCohomology k (PGL2Arc k) 2))
    (hP1 : Subsingleton (PrimitiveFunctions k P))
    (htorus : letI := adjointKernelPrimitiveComodule h
      ∀ (u : kˣ) (x : k ⊗[k] PrimitiveFunctions k N),
        rationalLoopAction k _ (PrimitiveFunctions k N) k
          (projectiveMatrixPoint k _ (constantArcDiagonal u)) x = x)
    (v : N) (hv : Bialgebra.IsPrimitiveElem k v) : v = 0 := by
  let _ := adjointKernelPrimitiveComodule h
  have hact : ∀ w : PrimitiveFunctions k N,
      Comodule.coact (C := PGL2Arc k) w = w ⊗ₜ[k] (1 : PGL2Arc k) :=
    projectiveLoop_coact_eq_tmul_one_of_constant_torus h2 htorus
  have hfix : Subsingleton (Comodule.fixedSubcomodule k (PGL2Arc k) (PrimitiveFunctions k N)) :=
    subsingleton_fixedSubcomodule_kernelPrimitive h hH2 hP1
  let v' : Comodule.fixedSubcomodule k (PGL2Arc k) (PrimitiveFunctions k N) :=
    ⟨⟨v, hv⟩, Comodule.mem_fixedSubcomodule.mpr (hact ⟨v, hv⟩)⟩
  exact congrArg (fun z : Comodule.fixedSubcomodule k (PGL2Arc k) (PrimitiveFunctions k N) ↦
    z.val.val) (Subsingleton.elim v' 0)

/-- Hopf-algebra isomorphism `PGL2Arc k ≅ P` from faithful flatness, vanishing `H²(L⁺PGL₂, k)`
and `Prim(P)`, trivial constant-torus action on `Prim(O(N))`, and unipotence of the kernel
`O(N) = P ⧸ kernelHopfIdeal f`. -/
def pgl2ArcIsoOfConstantTorus
    {P : _root_.CommHopfAlgCat.{u} k}
    (f : _root_.CommHopfAlgCat.of k (PGL2Arc k) ⟶ P)
    (hf : f.hom.toAlgHom.toRingHom.FaithfullyFlat)
    (h2 : (2 : k) ≠ 0)
    (hH2 : Limits.IsZero (rationalCohomology k (PGL2Arc k) 2))
    (hP1 : Subsingleton (PrimitiveFunctions k P))
    (htorus : letI := adjointKernelPrimitiveComodule (isShortExact_mkQuotient_kernelHopfIdeal f hf)
      ∀ (u : kˣ) (x : k ⊗[k] PrimitiveFunctions k (quotient P (kernelHopfIdeal f))),
        rationalLoopAction k _ (PrimitiveFunctions k (quotient P (kernelHopfIdeal f))) k
          (projectiveMatrixPoint k _ (constantArcDiagonal u)) x = x)
    (hunip : unipotentCommHopfAlgProperty k (quotient P (kernelHopfIdeal f))) :
    _root_.CommHopfAlgCat.of k (PGL2Arc k) ≅ P :=
  isoOfKernelUnipotentTrivialAction (isShortExact_mkQuotient_kernelHopfIdeal f hf) hH2 hP1
    (fun w ↦ by
      let _ := adjointKernelPrimitiveComodule (isShortExact_mkQuotient_kernelHopfIdeal f hf)
      exact projectiveLoop_coact_eq_tmul_one_of_constant_torus h2 htorus w)
    hunip

theorem pgl2ArcIsoOfConstantTorus_hom
    {P : _root_.CommHopfAlgCat.{u} k}
    (f : _root_.CommHopfAlgCat.of k (PGL2Arc k) ⟶ P)
    (hf : f.hom.toAlgHom.toRingHom.FaithfullyFlat)
    (h2 : (2 : k) ≠ 0)
    (hH2 : Limits.IsZero (rationalCohomology k (PGL2Arc k) 2))
    (hP1 : Subsingleton (PrimitiveFunctions k P))
    (htorus : letI := adjointKernelPrimitiveComodule (isShortExact_mkQuotient_kernelHopfIdeal f hf)
      ∀ (u : kˣ) (x : k ⊗[k] PrimitiveFunctions k (quotient P (kernelHopfIdeal f))),
        rationalLoopAction k _ (PrimitiveFunctions k (quotient P (kernelHopfIdeal f))) k
          (projectiveMatrixPoint k _ (constantArcDiagonal u)) x = x)
    (hunip : unipotentCommHopfAlgProperty k (quotient P (kernelHopfIdeal f))) :
    (pgl2ArcIsoOfConstantTorus f hf h2 hH2 hP1 htorus hunip).hom = f := by
  unfold pgl2ArcIsoOfConstantTorus
  exact isoOfKernelUnipotentTrivialAction_hom (isShortExact_mkQuotient_kernelHopfIdeal f hf)
    hH2 hP1 _ hunip

/-- Characteristic-zero specialization of `pgl2ArcIsoOfConstantTorus`, supplying `2 ≠ 0` and
`H²(L⁺PGL₂, k) = 0` automatically from `cohomologyOfRankTwoArcs`. -/
def pgl2ArcIsoOfConstantTorusCharZero {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {P : _root_.CommHopfAlgCat.{0} K}
    (f : _root_.CommHopfAlgCat.of K (PGL2Arc K) ⟶ P)
    (hf : f.hom.toAlgHom.toRingHom.FaithfullyFlat)
    (hP1 : Limits.IsZero (rationalCohomology K P 1))
    (htorus : letI := adjointKernelPrimitiveComodule (isShortExact_mkQuotient_kernelHopfIdeal f hf)
      ∀ (u : Kˣ) (x : K ⊗[K] PrimitiveFunctions K (quotient P (kernelHopfIdeal f))),
        rationalLoopAction K _ (PrimitiveFunctions K (quotient P (kernelHopfIdeal f))) K
          (projectiveMatrixPoint K _ (constantArcDiagonal u)) x = x)
    (hunip : unipotentCommHopfAlgProperty K (quotient P (kernelHopfIdeal f))) :
    _root_.CommHopfAlgCat.of K (PGL2Arc K) ≅ P :=
  pgl2ArcIsoOfConstantTorus f hf two_ne_zero
    ((cohomologyOfRankTwoArcs K).2 two_ne_zero 1)
    (subsingleton_primitiveFunctions_of_isZero_cohomology_one hP1)
    htorus hunip

/-- Conditional isomorphism `L⁺PGL₂ ≅ Spec P` (in coordinates `PGL2Arc K ≅ P`), given projective
matrix jet surjectivity (`hpoints`, `hjets`), `H¹(P, K) = 0` (`hP1`), trivial constant-torus
action on kernel primitives (`htorus`), and kernel unipotence (`hunip`) over an algebraically
closed field `K` of characteristic zero. -/
def pgl2ArcIsoOfProjectiveMatrixJets {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {P : _root_.CommHopfAlgCat.{0} K} {Γ : Type*}
    (f : _root_.CommHopfAlgCat.of K (PGL2Arc K) ⟶ P)
    (points : Γ → WithConv (P →ₐ[K] K)) (matrices : Γ → PGL(Fin 2, K⟦X⟧))
    (hpoints : ∀ z, loopOfSourcePoint f (points z) = projectiveMatrixPoint K _ (matrices z))
    (hjets : ∀ N : ℕ, Function.Surjective (fun z ↦ projectiveJet K (N + 1) (matrices z)))
    (hP1 : Limits.IsZero (rationalCohomology K P 1))
    (htorus :
      letI hf := faithfullyFlat_of_projective_matrix_jets f points matrices hpoints hjets
      letI := adjointKernelPrimitiveComodule (isShortExact_mkQuotient_kernelHopfIdeal f hf)
      ∀ (u : Kˣ) (x : K ⊗[K] PrimitiveFunctions K (quotient P (kernelHopfIdeal f))),
        rationalLoopAction K _ (PrimitiveFunctions K (quotient P (kernelHopfIdeal f))) K
          (projectiveMatrixPoint K _ (constantArcDiagonal u)) x = x)
    (hunip : unipotentCommHopfAlgProperty K (quotient P (kernelHopfIdeal f))) :
    _root_.CommHopfAlgCat.of K (PGL2Arc K) ≅ P :=
  pgl2ArcIsoOfConstantTorusCharZero f
    (faithfullyFlat_of_projective_matrix_jets f points matrices hpoints hjets)
    hP1 htorus hunip

/-- Conditional isomorphism `PGL2Arc K ≅ P`, given entrywise constant-determinant jet surjectivity
(`hquot`, `htrunc`), `H¹(P, K) = 0` (`hP1`), trivial constant-torus action on kernel primitives
(`htorus`), and kernel unipotence (`hunip`) over an algebraically closed field `K` of
characteristic zero. -/
def pgl2ArcIsoOfConstDetTrunc {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {P : _root_.CommHopfAlgCat.{0} K} {Γ : Type*}
    (f : _root_.CommHopfAlgCat.of K (PGL2Arc K) ⟶ P)
    (points : Γ → WithConv (P →ₐ[K] K)) (νg : Γ → constDetSubgroup K)
    (hquot : ∀ z, loopOfSourcePoint f (points z) =
      projectiveMatrixPoint K _ (projectivizeConstDet (νg z)))
    (htrunc : ∀ (N : ℕ) (g : constDetSubgroup K), ∃ z, ∀ i j,
      PowerSeries.trunc N ((νg z).val.val i j) = PowerSeries.trunc N (g.val.val i j))
    (hP1 : Limits.IsZero (rationalCohomology K P 1))
    (htorus :
      letI hf := faithfullyFlat_of_constDet_trunc two_ne_zero f points νg hquot htrunc
      letI := adjointKernelPrimitiveComodule (isShortExact_mkQuotient_kernelHopfIdeal f hf)
      ∀ (u : Kˣ) (x : K ⊗[K] PrimitiveFunctions K (quotient P (kernelHopfIdeal f))),
        rationalLoopAction K _ (PrimitiveFunctions K (quotient P (kernelHopfIdeal f))) K
          (projectiveMatrixPoint K _ (constantArcDiagonal u)) x = x)
    (hunip : unipotentCommHopfAlgProperty K (quotient P (kernelHopfIdeal f))) :
    _root_.CommHopfAlgCat.of K (PGL2Arc K) ≅ P :=
  pgl2ArcIsoOfConstantTorusCharZero f
    (faithfullyFlat_of_constDet_trunc two_ne_zero f points νg hquot htrunc)
    hP1 htorus hunip

theorem pgl2ArcIsoOfConstDetTrunc_hom {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {P : _root_.CommHopfAlgCat.{0} K} {Γ : Type*}
    (f : _root_.CommHopfAlgCat.of K (PGL2Arc K) ⟶ P)
    (points : Γ → WithConv (P →ₐ[K] K)) (νg : Γ → constDetSubgroup K)
    (hquot : ∀ z, loopOfSourcePoint f (points z) =
      projectiveMatrixPoint K _ (projectivizeConstDet (νg z)))
    (htrunc : ∀ (N : ℕ) (g : constDetSubgroup K), ∃ z, ∀ i j,
      PowerSeries.trunc N ((νg z).val.val i j) = PowerSeries.trunc N (g.val.val i j))
    (hP1 : Limits.IsZero (rationalCohomology K P 1))
    (htorus :
      letI hf := faithfullyFlat_of_constDet_trunc two_ne_zero f points νg hquot htrunc
      letI := adjointKernelPrimitiveComodule (isShortExact_mkQuotient_kernelHopfIdeal f hf)
      ∀ (u : Kˣ) (x : K ⊗[K] PrimitiveFunctions K (quotient P (kernelHopfIdeal f))),
        rationalLoopAction K _ (PrimitiveFunctions K (quotient P (kernelHopfIdeal f))) K
          (projectiveMatrixPoint K _ (constantArcDiagonal u)) x = x)
    (hunip : unipotentCommHopfAlgProperty K (quotient P (kernelHopfIdeal f))) :
    (pgl2ArcIsoOfConstDetTrunc f points νg hquot htrunc hP1 htorus hunip).hom = f := by
  unfold pgl2ArcIsoOfConstDetTrunc pgl2ArcIsoOfConstantTorusCharZero
    pgl2ArcIsoOfConstantTorus isoOfKernelUnipotentTrivialAction
  exact isoOfKernelAugmentationEqBot_hom _ _

end PGL2Arc

end KernelTriviality

end ExoticS4.ArcGroup
