/-
Equivariant algebraic de Rham complex of a commutative bialgebra or Hopf algebra.
-/
module

public import ExoticS4.Lib.ArcGroup.Unipotent.DeRhamContraction
public import ExoticS4.Lib.ArcGroup.Reduction.Hochschild
public import TauCeti.Algebra.Homology.DG.Algebra.BaseChange
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.HopfModule

/-!
# Equivariant de Rham forms and cofree Hochschild acyclicity

For a commutative bialgebra `A` over `k`, right translation on `Spec A` lifts by the universal
property of the algebraic de Rham DG algebra to a right `A`-coaction on `ExteriorAlgebra A Ω[A⁄k]`,
preserving every form degree and commuting with `extDeriv`. Every homogeneous form piece is a
relative `(A, A)`-Hopf module. When `A` is a commutative Hopf algebra over a field `k`, Hopf–Galois
descent (`IsRelativeHopfModule.baseChangeCoinvariantsEquiv`) identifies each degree-`n` form module
with the cofree `A`-comodule on its right-invariant forms, proving positive-degree Hochschild
acyclicity in every form degree.

This file is part of step B for X Lemma 7.9 (lines 4830–4913; ledger III.10).
-/

@[expose] public section

noncomputable section

open scoped DirectSum TensorProduct
open CategoryTheory CliffordAlgebra TauCeti TauCeti.KaehlerDeRham
open TauCeti.ExteriorAlgebra (algebraMap_mem_restrictScalarsIntegerGrading_zero mem_restrictScalarsIntegerGrading_natCast restrictScalarsIntegerGrading)

namespace ExoticS4.ArcGroup.Unipotent

section BaseChangeDG

variable (k A B : Type*) [CommRing k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]

/-- Homogeneous pieces of `B ⊗[k] ExteriorAlgebra A Ω[A⁄k]` restricted to `k`-submodules. -/
def deRhamBaseGrading (p : ℤ) : Submodule k (B ⊗[k] ExteriorAlgebra A Ω[A⁄k]) :=
  ((restrictScalarsIntegerGrading k A Ω[A⁄k] p).baseChange B).restrictScalars k

/-- `B ⊗[k] ExteriorAlgebra A Ω[A⁄k]` is internally `ℤ`-graded over `k`. -/
instance : GradedAlgebra (deRhamBaseGrading k A B) :=
  inferInstanceAs <| GradedAlgebra fun p ↦ ((restrictScalarsIntegerGrading k A Ω[A⁄k] p).baseChange B).restrictScalars k

/-- Differential `1 ⊗ d` on `B ⊗[k] ExteriorAlgebra A Ω[A⁄k]` as a `k`-linear map. -/
def deRhamBaseDeriv :
    (B ⊗[k] ExteriorAlgebra A Ω[A⁄k]) →ₗ[k] (B ⊗[k] ExteriorAlgebra A Ω[A⁄k]) :=
  ((extDeriv k A).baseChange B).restrictScalars k

/-- `B ⊗[k] ExteriorAlgebra A Ω[A⁄k]` is a differential graded `k`-algebra. -/
theorem isDGAlgebra_deRhamBase :
    IsDGAlgebra (deRhamBaseGrading k A B) (deRhamBaseDeriv k A B) where
  map_mem hx := ((isDGAlgebra k A).baseChange B).map_mem hx
  sq_zero x := ((isDGAlgebra k A).baseChange B).sq_zero x
  leibniz hx y := ((isDGAlgebra k A).baseChange B).leibniz hx y

end BaseChangeDG

section BialgebraCoaction

universe u

variable (k A : Type u) [CommRing k] [CommRing A] [Bialgebra k A]

local notation "Ω" => ExteriorAlgebra A Ω[A⁄k]

/-- Swapped comultiplication `a ↦ ∑ a₍₂₎ ⊗ algebraMap A Ω a₍₁₎` into degree zero of `A ⊗[k] Ω`. -/
def comulSwapToDeRham : A →ₐ[k] A ⊗[k] Ω :=
  ((Algebra.TensorProduct.map (AlgHom.id k A) (IsScalarTower.toAlgHom k A Ω)).comp
    (Algebra.TensorProduct.comm k A A).toAlgHom).comp (Bialgebra.comulAlgHom k A)

theorem comulSwapToDeRham_mem_zero (a : A) :
    comulSwapToDeRham k A a ∈ deRhamBaseGrading k A A 0 := by
  have hmem : ∀ z : A ⊗[k] A,
      (Algebra.TensorProduct.map (AlgHom.id k A) (IsScalarTower.toAlgHom k A Ω))
        ((Algebra.TensorProduct.comm k A A) z) ∈ (restrictScalarsIntegerGrading k A Ω[A⁄k] 0).baseChange A := by
    intro z
    induction z with
    | tmul x y =>
      simpa [Algebra.TensorProduct.comm_tmul] using
        Submodule.tmul_mem_baseChange_of_mem y (algebraMap_mem_restrictScalarsIntegerGrading_zero (S := k) x)
    | add u v hu hv =>
      simpa only [map_add] using add_mem hu hv
  exact hmem (Coalgebra.comul (R := k) a)

theorem deRhamBaseDeriv_ι_sq_zero (z : A ⊗[k] Ω) (hz : z ∈ deRhamBaseGrading k A A 0) :
    deRhamBaseDeriv k A A z * deRhamBaseDeriv k A A z = 0 := by
  change ((extDeriv k A).baseChange A z) * ((extDeriv k A).baseChange A z) = 0
  obtain ⟨w, rfl⟩ := Submodule.toBaseChange_surjective' _ _ hz
  clear hz
  have hanti : ∀ (u v : A ⊗[k] ↥(restrictScalarsIntegerGrading k A Ω[A⁄k] 0)),
      (extDeriv k A).baseChange A (Submodule.toBaseChange _ _ u) *
        (extDeriv k A).baseChange A (Submodule.toBaseChange _ _ v) +
      (extDeriv k A).baseChange A (Submodule.toBaseChange _ _ v) *
        (extDeriv k A).baseChange A (Submodule.toBaseChange _ _ u) = 0 := by
    intro u v
    induction u with
    | tmul b₁ x₁ =>
      rcases x₁ with ⟨x₁, hx₁⟩
      rw [← Nat.cast_zero, mem_restrictScalarsIntegerGrading_natCast, _root_.ExteriorAlgebra.exteriorPower,
        pow_zero] at hx₁
      obtain ⟨s₁, rfl⟩ := Submodule.mem_one.mp hx₁
      induction v with
      | tmul b₂ x₂ =>
        rcases x₂ with ⟨x₂, hx₂⟩
        rw [← Nat.cast_zero, mem_restrictScalarsIntegerGrading_natCast, _root_.ExteriorAlgebra.exteriorPower,
          pow_zero] at hx₂
        obtain ⟨s₂, rfl⟩ := Submodule.mem_one.mp hx₂
        simp only [Submodule.coe_toBaseChange_tmul, LinearMap.baseChange_tmul,
          Algebra.TensorProduct.tmul_mul_tmul, extDeriv_algebraMap]
        rw [mul_comm b₂ b₁, ← TensorProduct.tmul_add, ExteriorAlgebra.ι_add_mul_swap,
          TensorProduct.tmul_zero]
      | add v₁ v₂ ihv₁ ihv₂ =>
        simp only [map_add, Submodule.coe_add, mul_add, add_mul]
        rw [add_add_add_comm, ihv₁, ihv₂, add_zero]
    | add u₁ u₂ ihu₁ ihu₂ =>
      simp only [map_add, Submodule.coe_add, mul_add, add_mul]
      rw [add_add_add_comm, ihu₁, ihu₂, add_zero]
  induction w with
  | tmul b x =>
    rcases x with ⟨x, hx⟩
    rw [← Nat.cast_zero, mem_restrictScalarsIntegerGrading_natCast, _root_.ExteriorAlgebra.exteriorPower, pow_zero] at hx
    obtain ⟨s, rfl⟩ := Submodule.mem_one.mp hx
    simp only [Submodule.coe_toBaseChange_tmul, LinearMap.baseChange_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, extDeriv_algebraMap, ExteriorAlgebra.ι_sq_zero,
      TensorProduct.tmul_zero]
  | add w₁ w₂ ih₁ ih₂ =>
    rw [map_add, Submodule.coe_add, map_add, mul_add, add_mul, add_mul, ih₁, ih₂, zero_add,
      add_zero]
    exact hanti w₂ w₁

theorem comulSwapToDeRham_comm_deriv (s t : A) :
    comulSwapToDeRham k A s * deRhamBaseDeriv k A A (comulSwapToDeRham k A t) =
      deRhamBaseDeriv k A A (comulSwapToDeRham k A t) * comulSwapToDeRham k A s := by
  obtain ⟨w, hw⟩ := Submodule.toBaseChange_surjective' _ _ (comulSwapToDeRham_mem_zero k A s)
  rw [← hw]
  set y := deRhamBaseDeriv k A A (comulSwapToDeRham k A t)
  clear hw
  induction w with
  | tmul b x =>
    rcases x with ⟨x, hx⟩
    rw [← Nat.cast_zero, mem_restrictScalarsIntegerGrading_natCast, _root_.ExteriorAlgebra.exteriorPower, pow_zero] at hx
    obtain ⟨a, rfl⟩ := Submodule.mem_one.mp hx
    induction y with
    | tmul c ω =>
      simp only [Submodule.coe_toBaseChange_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        mul_comm b c, Algebra.commutes a ω]
    | add u v ihu ihv =>
      simp only [mul_add, add_mul, ihu, ihv]
  | add w₁ w₂ ih₁ ih₂ =>
    simp only [map_add, Submodule.coe_add, add_mul, mul_add, ih₁, ih₂]

/-- Swapped DG-algebra coaction `Ω → A ⊗[k] Ω`. -/
def deRhamCoactSwapDG : DGAlgHom (isDGAlgebra k A) (isDGAlgebra_deRhamBase k A A) :=
  liftDGAlgHom (isDGAlgebra_deRhamBase k A A) (comulSwapToDeRham k A)
    (comulSwapToDeRham_mem_zero k A)
    (comulSwapToDeRham_comm_deriv k A)
    (fun s ↦ deRhamBaseDeriv_ι_sq_zero k A _ (comulSwapToDeRham_mem_zero k A s))

/-- Right coaction `Ω →ₐ[k] Ω ⊗[k] A` extending comultiplication on functions and `(d ⊗ id) ∘ Δ`
on differentials. -/
def deRhamCoactAlgHom : Ω →ₐ[k] Ω ⊗[k] A :=
  (Algebra.TensorProduct.comm k A Ω).toAlgHom.comp (deRhamCoactSwapDG k A).toGradedAlgHom.toAlgHom

@[simp]
theorem deRhamCoactAlgHom_algebraMap (a : A) :
    deRhamCoactAlgHom k A (algebraMap A Ω a) =
      (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k A Ω) (AlgHom.id k A))
        (Coalgebra.comul (R := k) a) := by
  change (Algebra.TensorProduct.comm k A Ω) (deRhamCoactSwapDG k A (algebraMap A Ω a)) = _
  rw [deRhamCoactSwapDG, liftDGAlgHom_algebraMap, comulSwapToDeRham, AlgHom.comp_apply,
    AlgHom.comp_apply, Bialgebra.comulAlgHom_apply]
  have hswap : ((Algebra.TensorProduct.comm k A Ω).toLinearMap.comp
      ((Algebra.TensorProduct.map (AlgHom.id k A) (IsScalarTower.toAlgHom k A Ω)).toLinearMap.comp
        (Algebra.TensorProduct.comm k A A).toLinearMap)) =
      (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k A Ω) (AlgHom.id k A)).toLinearMap :=
    TensorProduct.ext' fun _ _ ↦ rfl
  exact LinearMap.congr_fun hswap (Coalgebra.comul (R := k) a)

/-- `deRhamCoactAlgHom` intertwines `extDeriv` with `extDeriv ⊗ id_A`. -/
theorem deRhamCoactAlgHom_extDeriv (x : Ω) :
    deRhamCoactAlgHom k A (extDeriv k A x) =
      (extDeriv k A).rTensor A (deRhamCoactAlgHom k A x) := by
  change (Algebra.TensorProduct.comm k A Ω) (deRhamCoactSwapDG k A (extDeriv k A x)) =
    (extDeriv k A).rTensor A ((Algebra.TensorProduct.comm k A Ω) (deRhamCoactSwapDG k A x))
  rw [← (deRhamCoactSwapDG k A).map_d]
  have hcomm : ((Algebra.TensorProduct.comm k A Ω).toLinearMap.comp (deRhamBaseDeriv k A A)) =
      ((extDeriv k A).rTensor A).comp (Algebra.TensorProduct.comm k A Ω).toLinearMap :=
    TensorProduct.ext' fun _ _ ↦ rfl
  exact LinearMap.congr_fun hcomm (deRhamCoactSwapDG k A x)

@[simp]
theorem deRhamCoactAlgHom_ι_D (a : A) :
    deRhamCoactAlgHom k A (ExteriorAlgebra.ι A (KaehlerDifferential.D k A a)) =
      (extDeriv k A).rTensor A
        ((Algebra.TensorProduct.map (IsScalarTower.toAlgHom k A Ω) (AlgHom.id k A))
          (Coalgebra.comul (R := k) a)) := by
  rw [← extDeriv_algebraMap, deRhamCoactAlgHom_extDeriv, deRhamCoactAlgHom_algebraMap]

/-- Counit `(id ⊗ ε) ∘ deRhamCoactAlgHom = (· ⊗ 1)` on the entire de Rham algebra. -/
theorem lTensor_counit_deRhamCoactAlgHom (x : Ω) :
    (Coalgebra.counit (R := k) (A := A)).lTensor Ω (deRhamCoactAlgHom k A x) =
      x ⊗ₜ[k] (1 : k) := by
  apply (TensorProduct.rid k Ω).injective
  rw [TensorProduct.rid_tmul, one_smul]
  let f : Ω →+* Ω :=
    ((Algebra.TensorProduct.rid k k Ω).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id k Ω) (Bialgebra.counitAlgHom k A))).toRingHom.comp
      (deRhamCoactAlgHom k A).toRingHom
  have hf_eq : ∀ z : Ω, f z =
      TensorProduct.rid k Ω ((Coalgebra.counit (R := k) (A := A)).lTensor Ω
        (deRhamCoactAlgHom k A z)) := by
    intro z
    have hl : ((Algebra.TensorProduct.rid k k Ω).toAlgHom.toLinearMap.comp
        (Algebra.TensorProduct.map (AlgHom.id k Ω) (Bialgebra.counitAlgHom k A)).toLinearMap) =
        (TensorProduct.rid k Ω).toLinearMap.comp
          ((Coalgebra.counit (R := k) (A := A)).lTensor Ω) :=
      TensorProduct.ext' fun ω c ↦ by simp [Algebra.smul_def]
    exact LinearMap.congr_fun hl (deRhamCoactAlgHom k A z)
  rw [← hf_eq x]
  suffices f = RingHom.id Ω from RingHom.congr_fun this x
  have h0 : ∀ a : A, f (algebraMap A Ω a) = algebraMap A Ω a := by
    intro a
    rw [hf_eq, deRhamCoactAlgHom_algebraMap]
    have hl : ((TensorProduct.rid k Ω).toLinearMap.comp
        (((Coalgebra.counit (R := k) (A := A)).lTensor Ω).comp
          (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k A Ω) (AlgHom.id k A)).toLinearMap)) =
        (Algebra.linearMap A Ω).restrictScalars k ∘ₗ
          ((TensorProduct.rid k A).toLinearMap.comp
            ((Coalgebra.counit (R := k) (A := A)).lTensor A)) :=
      TensorProduct.ext' fun u v ↦ by simp [Algebra.smul_def, IsScalarTower.algebraMap_apply k A Ω]
    have hval := LinearMap.congr_fun hl (Coalgebra.comul (R := k) a)
    change (TensorProduct.rid k Ω)
        ((Coalgebra.counit (R := k) (A := A)).lTensor Ω
          ((Algebra.TensorProduct.map (IsScalarTower.toAlgHom k A Ω) (AlgHom.id k A))
            (Coalgebra.comul (R := k) a))) =
      algebraMap A Ω ((TensorProduct.rid k A)
        ((Coalgebra.counit (R := k) (A := A)).lTensor A (Coalgebra.comul (R := k) a))) at hval
    rw [Coalgebra.lTensor_counit_comul, TensorProduct.rid_tmul, one_smul] at hval
    exact hval
  refine TauCeti.KaehlerDeRham.ringHom_ext h0 fun b ↦ ?_
  change f (ExteriorAlgebra.ι A (KaehlerDifferential.D k A b)) =
    ExteriorAlgebra.ι A (KaehlerDifferential.D k A b)
  rw [hf_eq, ← extDeriv_algebraMap, deRhamCoactAlgHom_extDeriv]
  have hl : ((TensorProduct.rid k Ω).toLinearMap.comp
      (((Coalgebra.counit (R := k) (A := A)).lTensor Ω).comp ((extDeriv k A).rTensor A))) =
      (extDeriv k A).comp ((TensorProduct.rid k Ω).toLinearMap.comp
        ((Coalgebra.counit (R := k) (A := A)).lTensor Ω)) :=
    TensorProduct.ext' fun ω c ↦ by simp
  have hval := LinearMap.congr_fun hl (deRhamCoactAlgHom k A (algebraMap A Ω b))
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, ← hf_eq, h0 b] using hval

/-- Coassociativity `(deRhamCoact ⊗ id) ∘ deRhamCoact = assoc⁻¹ ∘ (id ⊗ Δ) ∘ deRhamCoact`. -/
theorem deRhamCoactAlgHom_coassoc (x : Ω) :
    (deRhamCoactAlgHom k A).toLinearMap.rTensor A (deRhamCoactAlgHom k A x) =
      (TensorProduct.assoc k Ω A A).symm
        ((Coalgebra.comul (R := k) (A := A)).lTensor Ω (deRhamCoactAlgHom k A x)) := by
  let lhs : Ω →+* (Ω ⊗[k] A) ⊗[k] A :=
    ((Algebra.TensorProduct.map (deRhamCoactAlgHom k A) (AlgHom.id k A)).comp
      (deRhamCoactAlgHom k A)).toRingHom
  let rhs : Ω →+* (Ω ⊗[k] A) ⊗[k] A :=
    (((Algebra.TensorProduct.assoc k k k Ω A A).symm.toAlgHom).comp
      ((Algebra.TensorProduct.map (AlgHom.id k Ω) (Bialgebra.comulAlgHom k A)).comp
        (deRhamCoactAlgHom k A))).toRingHom
  have hlhs_eq : ∀ z : Ω, lhs z =
      (deRhamCoactAlgHom k A).toLinearMap.rTensor A (deRhamCoactAlgHom k A z) := by
    intro z
    have hl : (Algebra.TensorProduct.map (deRhamCoactAlgHom k A) (AlgHom.id k A)).toLinearMap =
        (deRhamCoactAlgHom k A).toLinearMap.rTensor A :=
      TensorProduct.ext' fun _ _ ↦ rfl
    exact LinearMap.congr_fun hl (deRhamCoactAlgHom k A z)
  have hrhs_eq : ∀ z : Ω, rhs z =
      (TensorProduct.assoc k Ω A A).symm
        ((Coalgebra.comul (R := k) (A := A)).lTensor Ω (deRhamCoactAlgHom k A z)) := by
    intro z
    have hr : (Algebra.TensorProduct.map (AlgHom.id k Ω) (Bialgebra.comulAlgHom k A)).toLinearMap =
        (Coalgebra.comul (R := k) (A := A)).lTensor Ω :=
      TensorProduct.ext' fun _ _ ↦ rfl
    exact congrArg (TensorProduct.assoc k Ω A A).symm
      (LinearMap.congr_fun hr (deRhamCoactAlgHom k A z))
  rw [← hlhs_eq x, ← hrhs_eq x]
  suffices lhs = rhs from RingHom.congr_fun this x
  have h0 : ∀ a : A, lhs (algebraMap A Ω a) = rhs (algebraMap A Ω a) := by
    intro a
    rw [hlhs_eq, hrhs_eq, deRhamCoactAlgHom_algebraMap]
    have hL : ((deRhamCoactAlgHom k A).toLinearMap.rTensor A).comp
        (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k A Ω) (AlgHom.id k A)).toLinearMap =
        (((Algebra.linearMap A Ω).restrictScalars k).rTensor A).rTensor A ∘ₗ
          ((Coalgebra.comul (R := k) (A := A)).rTensor A) :=
      TensorProduct.ext' fun u v ↦ by
        change deRhamCoactAlgHom k A (algebraMap A Ω u) ⊗ₜ[k] v =
          (((Algebra.linearMap A Ω).restrictScalars k).rTensor A)
            (Coalgebra.comul (R := k) u) ⊗ₜ[k] v
        rw [deRhamCoactAlgHom_algebraMap]
        have hinner : (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k A Ω)
            (AlgHom.id k A)).toLinearMap = ((Algebra.linearMap A Ω).restrictScalars k).rTensor A :=
          TensorProduct.ext' fun _ _ ↦ rfl
        exact congrArg (· ⊗ₜ[k] v) (LinearMap.congr_fun hinner (Coalgebra.comul (R := k) u))
    have hR : ((TensorProduct.assoc k Ω A A).symm.toLinearMap.comp
        (((Coalgebra.comul (R := k) (A := A)).lTensor Ω).comp
          (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k A Ω)
            (AlgHom.id k A)).toLinearMap)) =
        (((Algebra.linearMap A Ω).restrictScalars k).rTensor A).rTensor A ∘ₗ
          ((TensorProduct.assoc k A A A).symm.toLinearMap.comp
            ((Coalgebra.comul (R := k) (A := A)).lTensor A)) :=
      TensorProduct.ext' fun u v ↦ by
        change (TensorProduct.assoc k Ω A A).symm
            (algebraMap A Ω u ⊗ₜ[k] Coalgebra.comul (R := k) v) =
          ((((Algebra.linearMap A Ω).restrictScalars k).rTensor A).rTensor A)
            ((TensorProduct.assoc k A A A).symm (u ⊗ₜ[k] Coalgebra.comul (R := k) v))
        have hinner : ((TensorProduct.assoc k Ω A A).symm.toLinearMap.comp
            (TensorProduct.mk k Ω (A ⊗[k] A) (algebraMap A Ω u))) =
            ((((Algebra.linearMap A Ω).restrictScalars k).rTensor A).rTensor A).comp
              ((TensorProduct.assoc k A A A).symm.toLinearMap.comp
                (TensorProduct.mk k A (A ⊗[k] A) u)) :=
          TensorProduct.ext' fun _ _ ↦ rfl
        exact LinearMap.congr_fun hinner (Coalgebra.comul (R := k) v)
    have hvL := LinearMap.congr_fun hL (Coalgebra.comul (R := k) a)
    have hvR := LinearMap.congr_fun hR (Coalgebra.comul (R := k) a)
    exact hvL.trans (by
      simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, AlgHom.toLinearMap_apply,
        Coalgebra.coassoc_symm_apply] using hvR.symm)
  refine TauCeti.KaehlerDeRham.ringHom_ext h0 fun b ↦ ?_
  change lhs (ExteriorAlgebra.ι A (KaehlerDifferential.D k A b)) =
    rhs (ExteriorAlgebra.ι A (KaehlerDifferential.D k A b))
  rw [← extDeriv_algebraMap, hlhs_eq, hrhs_eq, deRhamCoactAlgHom_extDeriv]
  have hdL : ((deRhamCoactAlgHom k A).toLinearMap.rTensor A).comp ((extDeriv k A).rTensor A) =
      (((extDeriv k A).rTensor A).rTensor A).comp
        ((deRhamCoactAlgHom k A).toLinearMap.rTensor A) :=
    TensorProduct.ext' fun ω c ↦ by
      change deRhamCoactAlgHom k A (extDeriv k A ω) ⊗ₜ[k] c =
        (extDeriv k A).rTensor A (deRhamCoactAlgHom k A ω) ⊗ₜ[k] c
      rw [deRhamCoactAlgHom_extDeriv]
  have hdR : ((TensorProduct.assoc k Ω A A).symm.toLinearMap.comp
      (((Coalgebra.comul (R := k) (A := A)).lTensor Ω).comp ((extDeriv k A).rTensor A))) =
      (((extDeriv k A).rTensor A).rTensor A).comp
        ((TensorProduct.assoc k Ω A A).symm.toLinearMap.comp
          ((Coalgebra.comul (R := k) (A := A)).lTensor Ω)) :=
    TensorProduct.ext' fun ω c ↦ by
      change (TensorProduct.assoc k Ω A A).symm
          (extDeriv k A ω ⊗ₜ[k] Coalgebra.comul (R := k) c) =
        (((extDeriv k A).rTensor A).rTensor A)
          ((TensorProduct.assoc k Ω A A).symm (ω ⊗ₜ[k] Coalgebra.comul (R := k) c))
      have hinner : ((TensorProduct.assoc k Ω A A).symm.toLinearMap.comp
          (TensorProduct.mk k Ω (A ⊗[k] A) (extDeriv k A ω))) =
          (((extDeriv k A).rTensor A).rTensor A).comp
            ((TensorProduct.assoc k Ω A A).symm.toLinearMap.comp
              (TensorProduct.mk k Ω (A ⊗[k] A) ω)) :=
        TensorProduct.ext' fun _ _ ↦ rfl
      exact LinearMap.congr_fun hinner (Coalgebra.comul (R := k) c)
  have hvL := LinearMap.congr_fun hdL (deRhamCoactAlgHom k A (algebraMap A Ω b))
  have hvR := LinearMap.congr_fun hdR (deRhamCoactAlgHom k A (algebraMap A Ω b))
  exact hvL.trans ((congrArg (((extDeriv k A).rTensor A).rTensor A)
    ((hlhs_eq _).symm.trans ((h0 b).trans (hrhs_eq _)))).trans hvR.symm)

/-- Naturality of `deRhamCoactAlgHom` along any bialgebra morphism `f : A →ₐc[k] B`. -/
theorem deRhamCoactAlgHom_naturality {B : Type u} [CommRing B] [Bialgebra k B] (f : A →ₐc[k] B)
    (x : Ω) :
    (Algebra.TensorProduct.map (TauCeti.KaehlerDeRham.map f.toAlgHom).toGradedAlgHom.toAlgHom
        f.toAlgHom) (deRhamCoactAlgHom k A x) =
      deRhamCoactAlgHom k B (TauCeti.KaehlerDeRham.map f.toAlgHom x) := by
  let mapF := (TauCeti.KaehlerDeRham.map f.toAlgHom).toGradedAlgHom.toAlgHom
  let lhs : Ω →+* ExteriorAlgebra B Ω[B⁄k] ⊗[k] B :=
    ((Algebra.TensorProduct.map mapF f.toAlgHom).comp (deRhamCoactAlgHom k A)).toRingHom
  let rhs : Ω →+* ExteriorAlgebra B Ω[B⁄k] ⊗[k] B :=
    ((deRhamCoactAlgHom k B).comp mapF).toRingHom
  suffices lhs = rhs from RingHom.congr_fun this x
  have h0 : ∀ a : A, lhs (algebraMap A Ω a) = rhs (algebraMap A Ω a) := by
    intro a
    change (Algebra.TensorProduct.map mapF f.toAlgHom)
        (deRhamCoactAlgHom k A (algebraMap A Ω a)) =
      deRhamCoactAlgHom k B (TauCeti.KaehlerDeRham.map f.toAlgHom (algebraMap A Ω a))
    rw [map_algebraMap, deRhamCoactAlgHom_algebraMap, deRhamCoactAlgHom_algebraMap]
    have hL : ((Algebra.TensorProduct.map mapF f.toAlgHom).toLinearMap.comp
        (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k A Ω) (AlgHom.id k A)).toLinearMap) =
        (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k B (ExteriorAlgebra B Ω[B⁄k]))
          (AlgHom.id k B)).toLinearMap.comp (TensorProduct.map f.toLinearMap f.toLinearMap) :=
      TensorProduct.ext' fun u v ↦ by
        change mapF (algebraMap A Ω u) ⊗ₜ[k] f v =
          algebraMap B (ExteriorAlgebra B Ω[B⁄k]) (f u) ⊗ₜ[k] f v
        have hu : mapF (algebraMap A Ω u) =
            algebraMap B (ExteriorAlgebra B Ω[B⁄k]) (f u) :=
          map_algebraMap f.toAlgHom u
        rw [hu]
    have hv := LinearMap.congr_fun hL (Coalgebra.comul (R := k) a)
    have hcomul : TensorProduct.map f.toLinearMap f.toLinearMap (Coalgebra.comul (R := k) a) =
        Coalgebra.comul (R := k) (f a) := LinearMap.congr_fun f.map_comp_comul a
    exact hv.trans (congrArg
      (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k B (ExteriorAlgebra B Ω[B⁄k]))
        (AlgHom.id k B)) hcomul)
  refine TauCeti.KaehlerDeRham.ringHom_ext h0 fun b ↦ ?_
  rw [← extDeriv_algebraMap]
  change (Algebra.TensorProduct.map mapF f.toAlgHom)
      (deRhamCoactAlgHom k A (extDeriv k A (algebraMap A Ω b))) =
    deRhamCoactAlgHom k B (TauCeti.KaehlerDeRham.map f.toAlgHom
      (extDeriv k A (algebraMap A Ω b)))
  rw [deRhamCoactAlgHom_extDeriv, ← (TauCeti.KaehlerDeRham.map f.toAlgHom).map_d,
    deRhamCoactAlgHom_extDeriv]
  have hd : ((Algebra.TensorProduct.map mapF f.toAlgHom).toLinearMap.comp
      ((extDeriv k A).rTensor A)) =
      ((extDeriv k B).rTensor B).comp (Algebra.TensorProduct.map mapF f.toAlgHom).toLinearMap :=
    TensorProduct.ext' fun ω c ↦ by
      change mapF (extDeriv k A ω) ⊗ₜ[k] f c = extDeriv k B (mapF ω) ⊗ₜ[k] f c
      exact congrArg (· ⊗ₜ[k] f c) ((TauCeti.KaehlerDeRham.map f.toAlgHom).map_d ω).symm
  exact (LinearMap.congr_fun hd (deRhamCoactAlgHom k A (algebraMap A Ω b))).trans
    (congrArg ((extDeriv k B).rTensor B) (h0 b))

/-- Projection from `Ω` onto its integer form-degree piece `restrictScalarsIntegerGrading k A Ω[A⁄k] p`. -/
def deRhamGradingProj (p : ℤ) : Ω →ₗ[k] ↥(restrictScalarsIntegerGrading k A Ω[A⁄k] p) :=
  (DirectSum.component k ℤ (fun q ↦ ↥(restrictScalarsIntegerGrading k A Ω[A⁄k] q)) p).comp
    (DirectSum.decomposeLinearEquiv (restrictScalarsIntegerGrading k A Ω[A⁄k])).toLinearMap

@[simp]
theorem deRhamGradingProj_subtype (p : ℤ) (x : ↥(restrictScalarsIntegerGrading k A Ω[A⁄k] p)) :
    deRhamGradingProj k A p x.val = x := by
  apply Subtype.ext
  exact DirectSum.decompose_of_mem_same (restrictScalarsIntegerGrading k A Ω[A⁄k]) x.property

theorem deRhamGradingProj_comp_subtype (p : ℤ) :
    (deRhamGradingProj k A p).comp (restrictScalarsIntegerGrading k A Ω[A⁄k] p).subtype = LinearMap.id :=
  LinearMap.ext (deRhamGradingProj_subtype k A p)

theorem subtype_rTensor_injective (p : ℤ) (M : Type u) [AddCommGroup M] [Module k M] :
    Function.Injective ((restrictScalarsIntegerGrading k A Ω[A⁄k] p).subtype.rTensor M) := by
  intro x y h
  have hret : ((deRhamGradingProj k A p).rTensor M).comp ((restrictScalarsIntegerGrading k A Ω[A⁄k] p).subtype.rTensor M) =
      LinearMap.id := by
    rw [← LinearMap.rTensor_comp, deRhamGradingProj_comp_subtype, LinearMap.rTensor_id]
  have hx := LinearMap.congr_fun hret x
  have hy := LinearMap.congr_fun hret y
  exact hx.symm.trans ((congrArg ((deRhamGradingProj k A p).rTensor M) h).trans hy)

/-- Degreewise right coaction on `restrictScalarsIntegerGrading k A Ω[A⁄k] p`. -/
def deRhamGradingCoact (p : ℤ) : ↥(restrictScalarsIntegerGrading k A Ω[A⁄k] p) →ₗ[k] ↥(restrictScalarsIntegerGrading k A Ω[A⁄k] p) ⊗[k] A :=
  ((deRhamGradingProj k A p).rTensor A).comp
    ((deRhamCoactAlgHom k A).toLinearMap.comp (restrictScalarsIntegerGrading k A Ω[A⁄k] p).subtype)

/-- Pushing `deRhamGradingCoact` back into `Ω ⊗[k] A` recovers `deRhamCoactAlgHom`. -/
@[simp]
theorem subtype_rTensor_deRhamGradingCoact (p : ℤ) (x : ↥(restrictScalarsIntegerGrading k A Ω[A⁄k] p)) :
    (restrictScalarsIntegerGrading k A Ω[A⁄k] p).subtype.rTensor A (deRhamGradingCoact k A p x) =
      deRhamCoactAlgHom k A x.val := by
  have hmem : deRhamCoactSwapDG k A x.val ∈ (restrictScalarsIntegerGrading k A Ω[A⁄k] p).baseChange A :=
    (deRhamCoactSwapDG k A).map_mem x.property
  obtain ⟨w, hw⟩ := Submodule.toBaseChange_surjective' _ _ hmem
  change (restrictScalarsIntegerGrading k A Ω[A⁄k] p).subtype.rTensor A
    ((deRhamGradingProj k A p).rTensor A
      ((Algebra.TensorProduct.comm k A Ω) (deRhamCoactSwapDG k A x.val))) =
    (Algebra.TensorProduct.comm k A Ω) (deRhamCoactSwapDG k A x.val)
  rw [← hw]
  let inc : A ⊗[k] ↥(restrictScalarsIntegerGrading k A Ω[A⁄k] p) →ₗ[k] A ⊗[k] Ω :=
    ((restrictScalarsIntegerGrading k A Ω[A⁄k] p).baseChange A).subtype.restrictScalars k ∘ₗ
      (Submodule.toBaseChange A (restrictScalarsIntegerGrading k A Ω[A⁄k] p)).restrictScalars k
  have hlin : (((restrictScalarsIntegerGrading k A Ω[A⁄k] p).subtype.rTensor A).comp
      (((deRhamGradingProj k A p).rTensor A).comp
        ((Algebra.TensorProduct.comm k A Ω).toLinearMap.comp inc))) =
      (Algebra.TensorProduct.comm k A Ω).toLinearMap.comp inc :=
    TensorProduct.ext' fun a y ↦ by
      simp [inc, Submodule.coe_toBaseChange_tmul, deRhamGradingProj_subtype]
  exact LinearMap.congr_fun hlin w

/-- Each homogeneous form space `restrictScalarsIntegerGrading k A Ω[A⁄k] p` is a right `A`-comodule. -/
instance deRhamGradingComodule (p : ℤ) : Comodule k A ↥(restrictScalarsIntegerGrading k A Ω[A⁄k] p) where
  coact := deRhamGradingCoact k A p
  lTensor_counit_comp_coact := by
    ext x
    apply subtype_rTensor_injective k A p k
    change (restrictScalarsIntegerGrading k A Ω[A⁄k] p).subtype.rTensor k
        ((Coalgebra.counit (R := k) (A := A)).lTensor _ (deRhamGradingCoact k A p x)) =
      x.val ⊗ₜ[k] (1 : k)
    rw [← LinearMap.lTensor_rTensor_comm, subtype_rTensor_deRhamGradingCoact,
      lTensor_counit_deRhamCoactAlgHom]
  coassoc := by
    ext x
    apply subtype_rTensor_injective k A p (A ⊗[k] A)
    have hcomp : ((restrictScalarsIntegerGrading k A Ω[A⁄k] p).subtype.rTensor A).comp (deRhamGradingCoact k A p) =
        (deRhamCoactAlgHom k A).toLinearMap.comp (restrictScalarsIntegerGrading k A Ω[A⁄k] p).subtype :=
      LinearMap.ext (subtype_rTensor_deRhamGradingCoact k A p)
    have hassoc : (((restrictScalarsIntegerGrading k A Ω[A⁄k] p).subtype.rTensor (A ⊗[k] A)).comp
        (TensorProduct.assoc k ↥(restrictScalarsIntegerGrading k A Ω[A⁄k] p) A A).toLinearMap) =
        (TensorProduct.assoc k Ω A A).toLinearMap.comp
          (((restrictScalarsIntegerGrading k A Ω[A⁄k] p).subtype.rTensor A).rTensor A) :=
      TensorProduct.ext' fun uv c ↦ by
        have hinner : (((restrictScalarsIntegerGrading k A Ω[A⁄k] p).subtype.rTensor (A ⊗[k] A)).comp
            ((TensorProduct.assoc k ↥(restrictScalarsIntegerGrading k A Ω[A⁄k] p) A A).toLinearMap.comp
              ((TensorProduct.mk k (↥(restrictScalarsIntegerGrading k A Ω[A⁄k] p) ⊗[k] A) A).flip c))) =
            (TensorProduct.assoc k Ω A A).toLinearMap.comp
              ((((restrictScalarsIntegerGrading k A Ω[A⁄k] p).subtype.rTensor A).rTensor A).comp
                ((TensorProduct.mk k (↥(restrictScalarsIntegerGrading k A Ω[A⁄k] p) ⊗[k] A) A).flip c)) :=
          TensorProduct.ext' fun u v ↦ by simp
        exact LinearMap.congr_fun hinner uv
    have hL := LinearMap.congr_fun hassoc
      ((deRhamGradingCoact k A p).rTensor A (deRhamGradingCoact k A p x))
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.coe_toLinearMap, ← LinearMap.rTensor_comp_apply, hcomp,
      LinearMap.rTensor_comp_apply, subtype_rTensor_deRhamGradingCoact] at hL
    have hR : (restrictScalarsIntegerGrading k A Ω[A⁄k] p).subtype.rTensor (A ⊗[k] A)
        ((Coalgebra.comul (R := k) (A := A)).lTensor _ (deRhamGradingCoact k A p x)) =
        (Coalgebra.comul (R := k) (A := A)).lTensor Ω (deRhamCoactAlgHom k A x.val) := by
      rw [← LinearMap.lTensor_rTensor_comm, subtype_rTensor_deRhamGradingCoact]
    change (restrictScalarsIntegerGrading k A Ω[A⁄k] p).subtype.rTensor (A ⊗[k] A)
        ((TensorProduct.assoc k _ A A) ((deRhamGradingCoact k A p).rTensor A
          (deRhamGradingCoact k A p x))) =
      (restrictScalarsIntegerGrading k A Ω[A⁄k] p).subtype.rTensor (A ⊗[k] A)
        ((Coalgebra.comul (R := k) (A := A)).lTensor _ (deRhamGradingCoact k A p x))
    rw [hL, hR, deRhamCoactAlgHom_coassoc, LinearEquiv.apply_symm_apply]

@[simp]
theorem deRhamGradingComodule_coact (p : ℤ) (x : ↥(restrictScalarsIntegerGrading k A Ω[A⁄k] p)) :
    Comodule.coact (R := k) (C := A) x = deRhamGradingCoact k A p x := rfl

/-- `A`-module structure on `restrictScalarsIntegerGrading k A Ω[A⁄k] n` via `⋀[A]^n Ω[A⁄k]`. -/
@[implicit_reducible]
def deRhamNatModule (n : ℕ) : Module A ↥(restrictScalarsIntegerGrading k A Ω[A⁄k] (n : ℕ)) where
  smul a x := ⟨a • x.val, by
    rw [mem_restrictScalarsIntegerGrading_natCast]
    exact Submodule.smul_mem _ a (mem_restrictScalarsIntegerGrading_natCast.mp x.property)⟩
  one_smul x := Subtype.ext (one_smul A x.val)
  mul_smul a b x := Subtype.ext (mul_smul a b x.val)
  smul_zero a := Subtype.ext (smul_zero a)
  smul_add a x y := Subtype.ext (smul_add a x.val y.val)
  add_smul a b x := Subtype.ext (add_smul a b x.val)
  zero_smul x := Subtype.ext (zero_smul A x.val)

attribute [local instance] deRhamNatModule

/-- Scalar tower `k → A → restrictScalarsIntegerGrading k A Ω[A⁄k] n`. -/
local instance deRhamNatIsScalarTower (n : ℕ) :
    IsScalarTower k A ↥(restrictScalarsIntegerGrading k A Ω[A⁄k] (n : ℕ)) where
  smul_assoc c a x := Subtype.ext (smul_assoc c a x.val)

/-- Each `restrictScalarsIntegerGrading k A Ω[A⁄k] n` is a relative `(A, A)`-Hopf module. -/
instance deRhamNatIsRelativeHopfModule (n : ℕ) :
    IsRelativeHopfModule k A A ↥(restrictScalarsIntegerGrading k A Ω[A⁄k] (n : ℕ)) where
  coact_smul a x := by
    apply subtype_rTensor_injective k A (n : ℕ) A
    rw [deRhamGradingComodule_coact, subtype_rTensor_deRhamGradingCoact]
    change deRhamCoactAlgHom k A (a • x.val) = _
    rw [Algebra.smul_def, map_mul, deRhamCoactAlgHom_algebraMap, Comodule.tensorCoact_tmul,
      Comodule.instSelf_coact, deRhamGradingComodule_coact]
    let lhsMap : (A ⊗[k] A) ⊗[k] (↥(restrictScalarsIntegerGrading k A Ω[A⁄k] (n : ℕ)) ⊗[k] A) →ₗ[k] Ω ⊗[k] A :=
      (LinearMap.mul' k (Ω ⊗[k] A)).comp
        (TensorProduct.map
          (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k A Ω) (AlgHom.id k A)).toLinearMap
          ((restrictScalarsIntegerGrading k A Ω[A⁄k] (n : ℕ)).subtype.rTensor A))
    let rhsMap : (A ⊗[k] A) ⊗[k] (↥(restrictScalarsIntegerGrading k A Ω[A⁄k] (n : ℕ)) ⊗[k] A) →ₗ[k] Ω ⊗[k] A :=
      ((restrictScalarsIntegerGrading k A Ω[A⁄k] (n : ℕ)).subtype.rTensor A).comp
        (((TensorProduct.lift
          (Algebra.lsmul k k ↥(restrictScalarsIntegerGrading k A Ω[A⁄k] (n : ℕ))).toLinearMap).rTensor A).comp
          (Comodule.tensorCombine (R := k) (C := A) (M := A) (N := ↥(restrictScalarsIntegerGrading k A Ω[A⁄k] (n : ℕ)))))
    have hbilin : lhsMap = rhsMap :=
      TensorProduct.ext' fun u z ↦ by
        have hinner : (lhsMap.comp (TensorProduct.mk k (A ⊗[k] A) _ u)) =
            rhsMap.comp (TensorProduct.mk k (A ⊗[k] A) _ u) :=
          TensorProduct.ext' fun y b ↦ by
            have hinner2 : (lhsMap.comp ((TensorProduct.mk k (A ⊗[k] A) _).flip (y ⊗ₜ[k] b))) =
                rhsMap.comp ((TensorProduct.mk k (A ⊗[k] A) _).flip (y ⊗ₜ[k] b)) :=
              TensorProduct.ext' fun a₁ a₂ ↦ by
                change (algebraMap A Ω a₁ ⊗ₜ[k] a₂) * (y.val ⊗ₜ[k] b) =
                  (restrictScalarsIntegerGrading k A Ω[A⁄k] (n : ℕ)).subtype.rTensor A
                    ((TensorProduct.lift
                      (Algebra.lsmul k k ↥(restrictScalarsIntegerGrading k A Ω[A⁄k] (n : ℕ))).toLinearMap).rTensor A
                        (Comodule.tensorCombine ((a₁ ⊗ₜ[k] a₂) ⊗ₜ[k] (y ⊗ₜ[k] b))))
                simp only [Algebra.TensorProduct.tmul_mul_tmul, Comodule.tensorCombine_tmul_tmul,
                  LinearMap.rTensor_tmul, TensorProduct.lift.tmul, AlgHom.toLinearMap_apply,
                  Algebra.lsmul_coe, Submodule.coe_subtype]
                change (algebraMap A Ω a₁ * y.val) ⊗ₜ[k] (a₂ * b) = (a₁ • y.val) ⊗ₜ[k] (a₂ * b)
                rw [Algebra.smul_def]
            exact LinearMap.congr_fun hinner2 u
        exact LinearMap.congr_fun hinner z
    have hmul := LinearMap.congr_fun hbilin
      (Coalgebra.comul (R := k) a ⊗ₜ[k] deRhamGradingCoact k A (n : ℕ) x)
    change (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k A Ω) (AlgHom.id k A))
        (Coalgebra.comul (R := k) a) *
        ((restrictScalarsIntegerGrading k A Ω[A⁄k] (n : ℕ)).subtype.rTensor A (deRhamGradingCoact k A (n : ℕ) x)) = _ at hmul
    rw [← subtype_rTensor_deRhamGradingCoact k A (n : ℕ) x]
    exact hmul

/-- Degreewise exterior derivative `restrictScalarsIntegerGrading k A Ω[A⁄k] p →ₗ[k] restrictScalarsIntegerGrading k A Ω[A⁄k] (p + 1)`. -/
def deRhamGradingDiff (p : ℤ) : ↥(restrictScalarsIntegerGrading k A Ω[A⁄k] p) →ₗ[k] ↥(restrictScalarsIntegerGrading k A Ω[A⁄k] (p + 1)) :=
  ((extDeriv k A).comp (restrictScalarsIntegerGrading k A Ω[A⁄k] p).subtype).codRestrict
    (restrictScalarsIntegerGrading k A Ω[A⁄k] (p + 1)) fun x ↦ extDeriv_mem_grading x.property

/-- The exterior derivative between homogeneous pieces as a morphism of `A`-comodules. -/
def deRhamDiffComoduleHom (p : ℤ) :
    Comodule.Hom k A ↥(restrictScalarsIntegerGrading k A Ω[A⁄k] p) ↥(restrictScalarsIntegerGrading k A Ω[A⁄k] (p + 1)) where
  toLinearMap := deRhamGradingDiff k A p
  map_coact := by
    ext x
    apply subtype_rTensor_injective k A (p + 1) A
    simp only [LinearMap.comp_apply, deRhamGradingComodule_coact,
      subtype_rTensor_deRhamGradingCoact]
    have hlin : ((restrictScalarsIntegerGrading k A Ω[A⁄k] (p + 1)).subtype.rTensor A).comp
        (TensorProduct.map (deRhamGradingDiff k A p) (LinearMap.id : A →ₗ[k] A)) =
        ((extDeriv k A).rTensor A).comp ((restrictScalarsIntegerGrading k A Ω[A⁄k] p).subtype.rTensor A) :=
      TensorProduct.ext' fun _ _ ↦ rfl
    exact (LinearMap.congr_fun hlin (deRhamGradingCoact k A p x)).trans
      (by
        rw [LinearMap.comp_apply, subtype_rTensor_deRhamGradingCoact, ← deRhamCoactAlgHom_extDeriv]
        rfl)

/-- Counit DG-algebra morphism `Ω → k` vanishing on positive degrees and applying `ε` on `A`. -/
def deRhamCounitDG : DGAlgHom (isDGAlgebra k A) (isDGAlgebra_trivialGrading k) :=
  liftDGAlgHom (isDGAlgebra_trivialGrading k) (Bialgebra.counitAlgHom k A)
    (fun _ ↦ by simp)
    (fun _ _ ↦ by simp)
    (fun _ ↦ by simp)

@[simp]
theorem deRhamCounitDG_algebraMap (a : A) :
    deRhamCounitDG k A (algebraMap A Ω a) = Coalgebra.counit (R := k) a :=
  liftDGAlgHom_algebraMap _ _ _ _ _ a

@[simp]
theorem deRhamCounitDG_ι_D (a : A) :
    deRhamCounitDG k A (ExteriorAlgebra.ι A (KaehlerDifferential.D k A a)) = 0 :=
  liftDGAlgHom_ι_D _ _ _ _ _ a

/-- Every right-invariant `0`-form is a constant scalar equal to its counit value. -/
theorem mem_fixedSubcomodule_grading_zero_eq {x : ↥(restrictScalarsIntegerGrading k A Ω[A⁄k] 0)}
    (hx : x ∈ Comodule.fixedSubcomodule k A ↥(restrictScalarsIntegerGrading k A Ω[A⁄k] 0)) :
    x.val = algebraMap k Ω (deRhamCounitDG k A x.val) := by
  have hcoact : deRhamCoactAlgHom k A x.val = x.val ⊗ₜ[k] (1 : A) := by
    have h := Comodule.mem_fixedSubcomodule.mp hx
    have hsub := congrArg ((restrictScalarsIntegerGrading k A Ω[A⁄k] 0).subtype.rTensor A) h
    rw [deRhamGradingComodule_coact, subtype_rTensor_deRhamGradingCoact] at hsub
    exact hsub
  have hx0 : x.val ∈ ⋀[A]^0 Ω[A⁄k] := by
    simpa using mem_restrictScalarsIntegerGrading_natCast (n := 0).mp x.property
  rw [_root_.ExteriorAlgebra.exteriorPower, pow_zero] at hx0
  obtain ⟨a, ha⟩ := Submodule.mem_one.mp hx0
  rw [← ha] at hcoact ⊢
  rw [deRhamCounitDG_algebraMap]
  let φ : Ω →ₗ[k] k := (deRhamCounitDG k A).toGradedAlgHom.toAlgHom.toLinearMap
  have hφ : ∀ b : A, φ (algebraMap A Ω b) = Coalgebra.counit (R := k) b :=
    deRhamCounitDG_algebraMap k A
  have happ := congrArg (TensorProduct.lid k A ∘ φ.rTensor A) hcoact
  simp only [Function.comp_apply, LinearMap.rTensor_tmul, hφ, TensorProduct.lid_tmul,
    Algebra.smul_def, mul_one] at happ
  have hL : ((TensorProduct.lid k A).toLinearMap.comp
      ((φ.rTensor A).comp
        (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k A Ω) (AlgHom.id k A)).toLinearMap)) =
      (TensorProduct.lid k A).toLinearMap.comp ((Coalgebra.counit (R := k) (A := A)).rTensor A) :=
    TensorProduct.ext' fun u v ↦ by simp [hφ]
  have hv := LinearMap.congr_fun hL (Coalgebra.comul (R := k) a)
  rw [deRhamCoactAlgHom_algebraMap] at happ
  have ha_eq : a = algebraMap k A (Coalgebra.counit (R := k) a) := by
    have hc := congrArg (TensorProduct.lid k A) (Coalgebra.rTensor_counit_comul (R := k) a)
    rw [TensorProduct.lid_tmul, one_smul] at hc
    exact hc.symm.trans (hv.symm.trans happ)
  conv_lhs => rw [ha_eq]
  rw [← IsScalarTower.algebraMap_apply k A Ω]

/-- Right-invariant `n`-forms as a `k`-submodule of `ExteriorAlgebra A Ω[A⁄k]`.
Defined over any commutative bialgebra `A` without antipode or flatness assumptions. -/
def invariantForms (n : ℕ) : Submodule k Ω :=
  restrictScalarsIntegerGrading k A Ω[A⁄k] (n : ℕ) ⊓
    LinearMap.eqLocus (deRhamCoactAlgHom k A).toLinearMap ((TensorProduct.mk k Ω A).flip 1)

@[simp]
theorem mem_invariantForms {n : ℕ} {ω : Ω} :
    ω ∈ invariantForms k A n ↔
      ω ∈ restrictScalarsIntegerGrading k A Ω[A⁄k] (n : ℕ) ∧ deRhamCoactAlgHom k A ω = ω ⊗ₜ[k] (1 : A) :=
  Iff.rfl

@[simp]
theorem invariantForms_coact (n : ℕ) (ω : ↥(invariantForms k A n)) :
    deRhamCoactAlgHom k A ω.val = ω.val ⊗ₜ[k] (1 : A) :=
  ω.property.2

/-- Equivalence between `invariantForms k A n` and the fixed subcomodule of `restrictScalarsIntegerGrading k A Ω[A⁄k] n`. -/
def invariantFormsEquivFixed (n : ℕ) :
    ↥(invariantForms k A n) ≃ₗ[k]
      ↥(Comodule.fixedSubcomodule k A ↥(restrictScalarsIntegerGrading k A Ω[A⁄k] (n : ℕ))).toSubmodule where
  toFun ω := ⟨⟨ω.val, ω.property.1⟩, by
    rw [Subcomodule.mem_toSubmodule, Comodule.mem_fixedSubcomodule]
    apply subtype_rTensor_injective k A (n : ℕ) A
    rw [deRhamGradingComodule_coact, subtype_rTensor_deRhamGradingCoact]
    exact ω.property.2⟩
  invFun x := ⟨x.val.val, x.val.property, by
    have h := congrArg ((restrictScalarsIntegerGrading k A Ω[A⁄k] (n : ℕ)).subtype.rTensor A)
      (Comodule.mem_fixedSubcomodule.mp x.property)
    rwa [deRhamGradingComodule_coact, subtype_rTensor_deRhamGradingCoact] at h⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem invariantFormsEquivFixed_val (n : ℕ) (ω : ↥(invariantForms k A n)) :
    ((invariantFormsEquivFixed k A n ω : ↥(restrictScalarsIntegerGrading k A Ω[A⁄k] (n : ℕ))) : Ω) = ω.val := rfl

/-- Every right-invariant `0`-form is a constant scalar equal to its counit value. -/
theorem mem_invariantForms_zero_eq {ω : Ω} (hω : ω ∈ invariantForms k A 0) :
    ω = algebraMap k Ω (deRhamCounitDG k A ω) :=
  mem_fixedSubcomodule_grading_zero_eq k A
    (invariantFormsEquivFixed k A 0 ⟨ω, hω⟩).property

/-- Exterior derivative restricted to right-invariant forms. -/
def invariantFormsDiff (n : ℕ) :
    ↥(invariantForms k A n) →ₗ[k] ↥(invariantForms k A (n + 1)) where
  toFun ω := ⟨extDeriv k A ω.val, by
    rw [mem_invariantForms]
    refine ⟨?_, ?_⟩
    · simpa only [Nat.cast_add, Nat.cast_one] using extDeriv_mem_grading ω.property.1
    · rw [deRhamCoactAlgHom_extDeriv, invariantForms_coact, LinearMap.rTensor_tmul]⟩
  map_add' ω η := Subtype.ext (map_add (extDeriv k A) ω.val η.val)
  map_smul' c ω := Subtype.ext ((extDeriv k A).map_smul c ω.val)

@[simp]
theorem invariantFormsDiff_val (n : ℕ) (ω : ↥(invariantForms k A n)) :
    (invariantFormsDiff k A n ω).val = extDeriv k A ω.val := rfl

@[simp]
theorem invariantFormsDiff_comp_invariantFormsDiff (n : ℕ) :
    (invariantFormsDiff k A (n + 1)).comp (invariantFormsDiff k A n) = 0 := by
  ext ω
  exact extDeriv_extDeriv ω.val

/-- Covariant functoriality of right-invariant forms along a bialgebra morphism `f : A →ₐc[k] B`. -/
def invariantFormsMap {B : Type u} [CommRing B] [Bialgebra k B] (f : A →ₐc[k] B) (n : ℕ) :
    ↥(invariantForms k A n) →ₗ[k] ↥(invariantForms k B n) where
  toFun ω := ⟨TauCeti.KaehlerDeRham.map f.toAlgHom ω.val, by
    rw [mem_invariantForms]
    refine ⟨(TauCeti.KaehlerDeRham.map f.toAlgHom).map_mem ω.property.1, ?_⟩
    rw [← deRhamCoactAlgHom_naturality k A f ω.val, invariantForms_coact]
    simp⟩
  map_add' ω η := Subtype.ext (map_add (TauCeti.KaehlerDeRham.map f.toAlgHom) ω.val η.val)
  map_smul' c ω := Subtype.ext
    ((TauCeti.KaehlerDeRham.map f.toAlgHom).toGradedAlgHom.toAlgHom.toLinearMap.map_smul c ω.val)

@[simp]
theorem invariantFormsMap_val {B : Type u} [CommRing B] [Bialgebra k B] (f : A →ₐc[k] B)
    (n : ℕ) (ω : ↥(invariantForms k A n)) :
    (invariantFormsMap k A f n ω).val = TauCeti.KaehlerDeRham.map f.toAlgHom ω.val := rfl

@[simp]
theorem invariantFormsMap_diff {B : Type u} [CommRing B] [Bialgebra k B] (f : A →ₐc[k] B)
    (n : ℕ) (ω : ↥(invariantForms k A n)) :
    invariantFormsMap k A f (n + 1) (invariantFormsDiff k A n ω) =
      invariantFormsDiff k B n (invariantFormsMap k A f n ω) :=
  Subtype.ext ((TauCeti.KaehlerDeRham.map f.toAlgHom).map_d ω.val).symm

end BialgebraCoaction

section HopfCofree

universe u

variable (k A : Type u) [CommRing k] [CommRing A] [HopfAlgebra k A] [Module.Flat k A]

attribute [local instance] deRhamNatModule deRhamNatIsScalarTower Comodule.cofree

/-- Identification of `invariantForms` with Hopf-module coinvariants of `restrictScalarsIntegerGrading k A Ω[A⁄k] n`. -/
def invariantFormsEquivCoinvariants (n : ℕ) :
    ↥(invariantForms k A n) ≃ₗ[k]
      ↥(IsRelativeHopfModule.coinvariants k ↥(restrictScalarsIntegerGrading k A Ω[A⁄k] (n : ℕ))
        (fun r ↦ (ComoduleAlgebra.coinvariants k A A).algebraMap_mem r)) :=
  (invariantFormsEquivFixed k A n).trans <|
    LinearEquiv.ofEq _
      (IsRelativeHopfModule.coinvariants k ↥(restrictScalarsIntegerGrading k A Ω[A⁄k] (n : ℕ))
        (fun r ↦ (ComoduleAlgebra.coinvariants k A A).algebraMap_mem r))
      (SetLike.coe_injective (IsRelativeHopfModule.coe_coinvariants
        (hB := fun r ↦ (ComoduleAlgebra.coinvariants k A A).algebraMap_mem r)).symm)

/-- Cofree comodule isomorphism `Ω^n^{co A} ⊗[k] A ≃ Ω^n` via Hopf–Galois descent. -/
def deRhamCofreeLinearEquiv (n : ℕ) :
    (↥(invariantForms k A n) ⊗[k] A) ≃ₗ[k] ↥(restrictScalarsIntegerGrading k A Ω[A⁄k] (n : ℕ)) :=
  (TensorProduct.congr (invariantFormsEquivCoinvariants k A n) (LinearEquiv.refl k A)).trans <|
    (TensorProduct.comm k _ A).trans
      ((IsRelativeHopfModule.baseChangeCoinvariantsEquiv
        (R := k) (H := A) (A := A) (B := k) (N := ↥(restrictScalarsIntegerGrading k A Ω[A⁄k] (n : ℕ)))
        (hB := fun r ↦ (ComoduleAlgebra.coinvariants k A A).algebraMap_mem r)
        ComoduleAlgebra.galoisMap_self_bijective).restrictScalars k)

@[simp]
theorem deRhamCofreeLinearEquiv_tmul (n : ℕ)
    (ω : ↥(invariantForms k A n)) (a : A) :
    deRhamCofreeLinearEquiv k A n (ω ⊗ₜ[k] a) = a • ⟨ω.val, ω.property.1⟩ := by
  simp [deRhamCofreeLinearEquiv, invariantFormsEquivCoinvariants]
  rfl

/-- `deRhamCofreeLinearEquiv` is an isomorphism of right `A`-comodules from the cofree comodule. -/
def deRhamCofreeComoduleHom (n : ℕ) :
    Comodule.Hom k A (↥(invariantForms k A n) ⊗[k] A) ↥(restrictScalarsIntegerGrading k A Ω[A⁄k] (n : ℕ)) where
  toLinearMap := (deRhamCofreeLinearEquiv k A n).toLinearMap
  map_coact := by
    refine TensorProduct.ext' fun ω a ↦ ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, deRhamCofreeLinearEquiv_tmul,
      Comodule.cofree_coact_tmul]
    have hω : Comodule.coact (R := k) (C := A) (⟨ω.val, ω.property.1⟩ : ↥(restrictScalarsIntegerGrading k A Ω[A⁄k] (n : ℕ))) =
        (⟨ω.val, ω.property.1⟩ : ↥(restrictScalarsIntegerGrading k A Ω[A⁄k] (n : ℕ))) ⊗ₜ[k] 1 :=
      Comodule.mem_fixedSubcomodule.mp (invariantFormsEquivFixed k A n ω).property
    rw [IsRelativeHopfModule.coact_smul (R := k) (H := A) (A := A), Comodule.tensorCoact_tmul,
      Comodule.instSelf_coact, hω]
    let lhsMap : A ⊗[k] A →ₗ[k] ↥(restrictScalarsIntegerGrading k A Ω[A⁄k] (n : ℕ)) ⊗[k] A :=
      (TensorProduct.map (deRhamCofreeLinearEquiv k A n).toLinearMap
          (LinearMap.id : A →ₗ[k] A)).comp
        ((TensorProduct.assoc k _ A A).symm.toLinearMap.comp
          (TensorProduct.mk k _ (A ⊗[k] A) ω))
    let rhsMap : A ⊗[k] A →ₗ[k] ↥(restrictScalarsIntegerGrading k A Ω[A⁄k] (n : ℕ)) ⊗[k] A :=
      ((TensorProduct.lift (Algebra.lsmul k k ↥(restrictScalarsIntegerGrading k A Ω[A⁄k] (n : ℕ))).toLinearMap).rTensor
        A).comp ((Comodule.tensorCombine (R := k) (C := A) (M := A)
          (N := ↥(restrictScalarsIntegerGrading k A Ω[A⁄k] (n : ℕ)))).comp
            ((TensorProduct.mk k (A ⊗[k] A) _).flip
              ((⟨ω.val, ω.property.1⟩ : ↥(restrictScalarsIntegerGrading k A Ω[A⁄k] (n : ℕ))) ⊗ₜ[k] (1 : A))))
    have hlin : lhsMap = rhsMap :=
      TensorProduct.ext' fun a₁ a₂ ↦ by simp [lhsMap, rhsMap]
    exact LinearMap.congr_fun hlin (Coalgebra.comul (R := k) a)

/-- Inverse `A`-comodule morphism to `deRhamCofreeComoduleHom`. -/
def deRhamCofreeComoduleInv (n : ℕ) :
    Comodule.Hom k A ↥(restrictScalarsIntegerGrading k A Ω[A⁄k] (n : ℕ)) (↥(invariantForms k A n) ⊗[k] A) where
  toLinearMap := (deRhamCofreeLinearEquiv k A n).symm.toLinearMap
  map_coact := by
    ext x
    obtain ⟨z, rfl⟩ := (deRhamCofreeLinearEquiv k A n).surjective x
    have hmap := LinearMap.congr_fun (deRhamCofreeComoduleHom k A n).map_coact z
    simp only [LinearMap.comp_apply] at hmap ⊢
    change TensorProduct.map (deRhamCofreeLinearEquiv k A n).symm.toLinearMap LinearMap.id
        (Comodule.coact ((deRhamCofreeComoduleHom k A n).toLinearMap z)) =
      Comodule.coact ((deRhamCofreeLinearEquiv k A n).symm (deRhamCofreeLinearEquiv k A n z))
    rw [← hmap, LinearEquiv.symm_apply_apply, ← LinearMap.comp_apply, ← TensorProduct.map_comp]
    have hid : (deRhamCofreeLinearEquiv k A n).symm.toLinearMap.comp
        (deRhamCofreeComoduleHom k A n).toLinearMap = LinearMap.id :=
      LinearMap.ext (deRhamCofreeLinearEquiv k A n).symm_apply_apply
    rw [hid, LinearMap.comp_id, TensorProduct.map_id, LinearMap.id_apply]

/-- Every homogeneous de Rham module `restrictScalarsIntegerGrading k A Ω[A⁄k] n` of a flat commutative Hopf algebra
is Hochschild-acyclic in all positive degrees. -/
theorem exactAt_deRhamGrading (n m : ℕ) :
    (Comodule.hochschildComplex k A ↥(restrictScalarsIntegerGrading k A Ω[A⁄k] (n : ℕ))).ExactAt (m + 1) := by
  let iso : Comodule.hochschildComplex k A (↥(invariantForms k A n) ⊗[k] A) ≅
      Comodule.hochschildComplex k A ↥(restrictScalarsIntegerGrading k A Ω[A⁄k] (n : ℕ)) :=
    { hom := Comodule.Cohomology.cochainComplexMap (deRhamCofreeComoduleHom k A n)
      inv := Comodule.Cohomology.cochainComplexMap (deRhamCofreeComoduleInv k A n)
      hom_inv_id := by
        rw [← Comodule.Cohomology.cochainComplexMap_comp]
        have hcomp : (deRhamCofreeComoduleInv k A n).comp (deRhamCofreeComoduleHom k A n) =
            Comodule.Hom.id _ _ _ :=
          DFunLike.ext _ _ fun z ↦ (deRhamCofreeLinearEquiv k A n).symm_apply_apply z
        rw [hcomp, Comodule.Cohomology.cochainComplexMap_id]
      inv_hom_id := by
        rw [← Comodule.Cohomology.cochainComplexMap_comp]
        have hcomp : (deRhamCofreeComoduleHom k A n).comp (deRhamCofreeComoduleInv k A n) =
            Comodule.Hom.id _ _ _ :=
          DFunLike.ext _ _ fun x ↦ (deRhamCofreeLinearEquiv k A n).apply_symm_apply x
        rw [hcomp, Comodule.Cohomology.cochainComplexMap_id] }
  exact (ExoticS4.ArcGroup.Reduction.exactAt_cofree k A _ m).of_iso iso

/-- Positive rational cohomology with coefficients in `restrictScalarsIntegerGrading k A Ω[A⁄k] n` vanishes. -/
theorem isZero_cohomology_deRhamGrading (n m : ℕ) :
    Limits.IsZero (Comodule.Cohomology.cohomology k A ↥(restrictScalarsIntegerGrading k A Ω[A⁄k] (n : ℕ)) (m + 1)) :=
  (exactAt_deRhamGrading k A n m).isZero_homology

end HopfCofree

end ExoticS4.ArcGroup.Unipotent
