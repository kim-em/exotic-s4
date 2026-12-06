/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ExoticS4.Lib.ArcGroup.Reduction.SplitRelativeCochains
public import ExoticS4.Lib.ArcGroup.Unipotent.CurrentJetTangent
public import ExoticS4.Lib.ArcGroup.RelativeVanishing

/-!
# The constant splitting of truncated currents

In the characteristic-zero proof of X Lemma 7.9 (lines 4830–4913), the relative
Chevalley–Eilenberg complex of a current jet and its constants identifies with
the constant-invariant complex of its positive ideal.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti
open scoped TensorProduct Polynomial

namespace ExoticS4.ArcGroup.Reduction

open ExoticS4.ArcGroup.Unipotent LieAlgebra.SpecialLinear
open TauCeti.LieModule.Cohomology

variable (k : Type) [Field k]

local notation "𝔤" => sl (Fin 2) k

/-- The Lie algebra inclusion into its scalar extension along the identity map. -/
def scalarCurrentIncl : 𝔤 →ₗ⁅k⁆ k ⊗[k] 𝔤 :=
  { TensorProduct.mk k k 𝔤 1 with
    map_lie' := by
      intro x y
      change (1 : k) ⊗ₜ[k] ⁅x, y⁆ = ⁅(1 : k) ⊗ₜ[k] x, (1 : k) ⊗ₜ[k] y⁆
      rw [LieAlgebra.ExtendScalars.bracket_tmul, one_mul] }

/-- Evaluation identifies the scalar extension of the Lie algebra along the identity map. -/
def scalarCurrentLieEquiv : k ⊗[k] 𝔤 ≃ₗ⁅k⁆ 𝔤 :=
  (LieEquiv.ofBijective (scalarCurrentIncl k) (TensorProduct.lid k 𝔤).symm.bijective).symm

@[simp]
theorem scalarCurrentLieEquiv_one_tmul (z : 𝔤) :
    scalarCurrentLieEquiv k ((1 : k) ⊗ₜ[k] z) = z := by
  rw [scalarCurrentLieEquiv]
  exact LieEquiv.symm_apply_apply _ z

/-- The degree-zero current quotient is the original rank-two Lie algebra. -/
def firstCurrentLieEquiv : CurrentJet k 1 ≃ₗ⁅k⁆ 𝔤 :=
  (currentJetTruncatedEquiv k 0).trans <|
    (LieEquiv.ofBijective
      (LieAlgebra.ExtendScalars.map (firstJetConstantCoeffEquiv k).toAlgHom LieHom.id)
      (TensorProduct.congr (firstJetConstantCoeffEquiv k).toLinearEquiv
        (LinearEquiv.refl k 𝔤)).bijective).trans (scalarCurrentLieEquiv k)

/-- The constant-mode inclusion into the current quotient through degree `N`. -/
def currentJetConstantMode (N : ℕ) : 𝔤 →ₗ⁅k⁆ CurrentJet k (N + 1) :=
  (currentJetProjection k (N + 1)).comp
    { TensorProduct.mk k (Polynomial k) 𝔤 1 with
      map_lie' := by
        intro x y
        change (1 : k[X]) ⊗ₜ[k] ⁅x, y⁆ = ⁅(1 : k[X]) ⊗ₜ[k] x, (1 : k[X]) ⊗ₜ[k] y⁆
        rw [LieAlgebra.ExtendScalars.bracket_tmul, one_mul] }

@[simp]
theorem currentJetConstantMode_apply (N : ℕ) (z : 𝔤) :
    currentJetConstantMode k N z = currentJetProjection k (N + 1) (1 ⊗ₜ[k] z) :=
  rfl

/-- A constant mode is unchanged by the first-current equivalence. -/
theorem firstCurrentLieEquiv_constant (z : 𝔤) :
    firstCurrentLieEquiv k (currentJetConstantMode k 0 z) = z := by
  rw [firstCurrentLieEquiv, LieEquiv.trans_apply, currentJetConstantMode_apply,
    currentJetTruncatedEquiv_mkQ, reduceCurrentCoefficients_tmul]
  change scalarCurrentLieEquiv k
    (LieAlgebra.ExtendScalars.map (firstJetConstantCoeffEquiv k).toAlgHom
      (LieHom.id : 𝔤 →ₗ⁅k⁆ 𝔤) (1 ⊗ₜ[k] z)) = z
  simp

/-- The canonical section of reduction to the constant current quotient. -/
def currentJetConstantSection (N : ℕ) :
    CurrentJet k 1 →ₗ⁅k⁆ CurrentJet k (N + 1) :=
  (currentJetConstantMode k N).comp (firstCurrentLieEquiv k).toLieHom

theorem currentJetTruncation_constantSection (N : ℕ) :
    (currentJetTruncation k (Nat.succ_le_succ (Nat.zero_le N))).comp
      (currentJetConstantSection k N) = LieHom.id := by
  apply LieHom.ext
  intro x
  apply (firstCurrentLieEquiv k).injective
  change firstCurrentLieEquiv k (currentJetTruncation k _
    (currentJetConstantMode k N (firstCurrentLieEquiv k x))) = firstCurrentLieEquiv k x
  rw [currentJetConstantMode_apply, ← LieHom.comp_apply, currentJetTruncation_projection,
    ← currentJetConstantMode_apply k 0, firstCurrentLieEquiv_constant]

/-- The constant projection splits the current quotient into constant and positive modes. -/
def currentJetRelativeProjection (N : ℕ) :
    SplitRelative.Projection (currentJetConstantSection k N).range (PositiveCurrentJet k N) :=
  .ofSplit _ _ (currentJetTruncation_constantSection k N)

local notation "Coeff" => TrivialLieModule k (PolyCurrents k) k

/-- Relative cochains of the current jets identify as a complex with the
constant-Lie-invariant cochains of the positive current jets. -/
def currentJetRelativeComplexIso (N : ℕ) :
    relativeCochainComplex k Coeff (currentJetConstantSection k N).range ≅
      SplitRelative.invariantIdealComplex (M := Coeff)
        (currentJetConstantSection k N).range (PositiveCurrentJet k N)
        (currentJetRelativeProjection k N) :=
  SplitRelative.relativeComplexIso _ _ (currentJetRelativeProjection k N)

/-- The constant Lie subalgebra of a current jet is the image of polynomial constants. -/
theorem constCurrents_map_currentJet (N : ℕ) :
    (constCurrents k).map (currentJetProjection k (N + 1)) =
      (currentJetConstantSection k N).range := by
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := ((constCurrents k).mem_map _ x).mp hx
    obtain ⟨z, rfl⟩ := mem_constCurrents.mp hy
    refine ((currentJetConstantSection k N).mem_range _).mpr
      ⟨(firstCurrentLieEquiv k).symm z, ?_⟩
    simp [currentJetConstantSection]
  · intro hx
    obtain ⟨z, rfl⟩ := ((currentJetConstantSection k N).mem_range x).mp hx
    refine ((constCurrents k).mem_map _ _).mpr ⟨1 ⊗ₜ[k] firstCurrentLieEquiv k z,
      mem_constCurrents.mpr ⟨_, rfl⟩, ?_⟩
    rfl

/-- A relative condition tested after actual jet pullback is exactly the
relative condition for the finite constant subalgebra. -/
theorem jetCochainPullback_mem_relative_iff (N n : ℕ)
    (β : CurrentJet k (N + 1) [⋀^Fin n]→ₗ[k] Coeff) :
    jetCochainPullback k (N + 1) n β ∈ relativeCochains k Coeff (constCurrents k) n ↔
      β ∈ relativeCochains k Coeff (currentJetConstantSection k N).range n := by
  let φ := currentJetProjection k (N + 1)
  let C := constCurrents k
  let J := (currentJetConstantSection k N).range
  have hCJ : C.map φ = J := constCurrents_map_currentJet k N
  have hφ (y : PolyCurrents k) (hy : y ∈ C) : φ y ∈ J := by
    rw [← hCJ]
    exact (C.mem_map φ _).mpr ⟨y, hy, rfl⟩
  have hpre (y : CurrentJet k (N + 1)) (hy : y ∈ J) : ∃ z ∈ C, φ z = y := by
    rw [← hCJ] at hy
    exact (C.mem_map φ y).mp hy
  have he (y : PolyCurrents k) (c : Coeff) :
      (LinearMap.id : Coeff →ₗ[k] Coeff) ⁅φ y, c⁆ = ⁅y, (LinearMap.id : Coeff →ₗ[k] Coeff) c⁆ := by
    simp only [LieModule.IsTrivial.trivial, LinearMap.id_apply]
  refine ⟨fun h ↦ ?_, cochainMap_mem_relativeCochains he hφ⟩
  obtain ⟨horiz, inv⟩ := mem_relativeCochains_iff.mp h
  refine mem_relativeCochains_iff.mpr ⟨fun v i hi ↦ ?_, fun y hy ↦ ?_⟩
  · obtain ⟨z, hz, hz'⟩ := hpre (v i) hi
    choose u hu using fun j ↦ (currentJetIdeal k (N + 1)).surjective_mkQ (v j)
    let t := Function.update u i z
    have ht : ∀ j, φ (t j) = v j := by
      intro j
      rcases eq_or_ne j i with rfl | hj
      · simpa only [t, Function.update_self] using hz'
      · simpa only [t, Function.update_of_ne hj] using hu j
    have h0 := horiz t i (by simpa only [t, Function.update_self] using hz)
    rw [jetCochainPullback_eq, AlternatingMap.compLinearMap_apply] at h0
    change β (fun j ↦ φ (t j)) = 0 at h0
    rwa [funext ht] at h0
  · obtain ⟨z, hz, hz'⟩ := hpre y hy
    apply jetCochainPullback_injective k (N + 1) n
    rw [map_zero, ← hz']
    exact (cochainMap_lie LinearMap.id φ he n z β).trans (inv z hz)

/-- The Step C finite weight complex imposes ordinary relative Lie invariance
at the jet level and the specified rotation weight. -/
theorem mem_jetWeightRelativeCochains_iff (N w n : ℕ)
    (β : CurrentJet k (N + 1) [⋀^Fin n]→ₗ[k] Coeff) :
    β ∈ jetWeightRelativeCochains k (N + 1) w n ↔
      β ∈ relativeCochains k Coeff (currentJetConstantSection k N).range n ∧
      β ∈ jetWeightCochains k (N + 1) w n := by
  change (_ ∈ relativeCochains k Coeff (constCurrents k) n ∧ _) ↔ _
  rw [jetCochainPullback_mem_relative_iff]
  rfl

end ExoticS4.ArcGroup.Reduction
