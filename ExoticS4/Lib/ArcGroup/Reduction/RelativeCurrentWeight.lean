/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ExoticS4.Lib.ArcGroup.Reduction.CurrentRelativeCochains
public import ExoticS4.Lib.ArcGroup.Reduction.CurrentRotation
public import ExoticS4.Lib.ArcGroup.Reduction.JetWeightRetraction

/-!
# Weight of the split relative extension

In Step B of X Lemma 7.9 (lines 4898–4909), extending a constant-invariant
cochain from the positive current ideal preserves its rotation weight.
-/

@[expose] public noncomputable section

open TauCeti LieAlgebra.SpecialLinear
open TauCeti.LieModule.Cohomology
open scoped TensorProduct Polynomial

namespace ExoticS4.ArcGroup.Reduction

open Unipotent

variable (k : Type) [Field k] (N : ℕ)

local notation "I" => PositiveCurrentJet k N
local notation "H" => LieHom.range (currentJetConstantSection k N)
local notation "Scalar" => Coeff k
local notation "p" => currentJetRelativeProjection k N
local notation "proj" => currentJetProjection k (N + 1)

private theorem currentJetRelativeProjection_mode_zero (z : sl (Fin 2) k) :
    (p).proj (proj (Polynomial.monomial 0 (1 : k) ⊗ₜ[k] z)) = 0 := by
  have h : proj (Polynomial.monomial 0 (1 : k) ⊗ₜ[k] z) ∈ H := by
    rw [Polynomial.monomial_zero_left, map_one, ← currentJetConstantMode_apply]
    exact ((currentJetConstantSection k N).mem_range _).mpr
      ⟨(firstCurrentLieEquiv k).symm z, by simp [currentJetConstantSection]⟩
  exact (p).proj_subalgebra ⟨_, h⟩

private theorem currentJetRelativeProjection_mode_pos (m : ℕ) (hm : m ≠ 0) (z : sl (Fin 2) k) :
    (p).proj (proj (Polynomial.monomial m (1 : k) ⊗ₜ[k] z)) =
      ⟨_, currentJetMode_mem_positive k N m hm z⟩ :=
  (p).proj_ideal ⟨_, currentJetMode_mem_positive k N m hm z⟩

variable [CharZero k]

/-- Extension along the positive projection lands in the finite relative
weight complex if the cochain has the specified eigenvalue on positive modes. -/
theorem extend_mem_jetWeightRelativeCochains (w n : ℕ)
    (ω : LieModule.maxTrivSubmodule k H (I [⋀^Fin n]→ₗ[k] Scalar))
    (h : ∀ (m : Fin n → ℕ) (z : Fin n → sl (Fin 2) k) (hm : ∀ j, m j ≠ 0),
      let v : Fin n → I := fun j ↦
        ⟨proj (Polynomial.monomial (m j) (1 : k) ⊗ₜ[k] z j),
          currentJetMode_mem_positive k N (m j) (hm j) (z j)⟩
      ω.val (fun j ↦ (2 : k) ^ m j • v j) = (2 : k) ^ w • ω.val v) :
    (SplitRelative.extend (M := Scalar) H I p n ω).val ∈
      jetWeightRelativeCochains k (N + 1) w n := by
  let β := SplitRelative.extend (M := Scalar) H I p n ω
  refine (mem_jetWeightRelativeCochains_iff k N w n β.val).mpr ⟨β.property, ?_⟩
  change jetCochainPullback k (N + 1) n β.val ∈ weightCochains k w n
  apply weightCochain_of_modeRotation
  intro m z
  simp only [jetCochainPullback_eq, AlternatingMap.compLinearMap_apply]
  change ω.val (fun j ↦ (p).proj (proj ((2 : k) ^ m j •
      (Polynomial.monomial (m j) (1 : k) ⊗ₜ[k] z j)))) =
    (2 : k) ^ w • ω.val (fun j ↦ (p).proj (proj (Polynomial.monomial (m j) (1 : k) ⊗ₜ[k] z j)))
  simp only [map_smul]
  by_cases hm : ∀ j, m j ≠ 0
  · simpa only [currentJetRelativeProjection_mode_pos k N _ (hm _)] using h m z hm
  · obtain ⟨j, hj⟩ := not_forall.mp hm
    have hj' : m j = 0 := not_not.mp hj
    have hzero : (p).proj (proj (Polynomial.monomial (m j) (1 : k) ⊗ₜ[k] z j)) = 0 := by
      rw [hj', currentJetRelativeProjection_mode_zero]
    rw [ω.val.map_coord_zero j (smul_eq_zero_of_right _ hzero),
      ω.val.map_coord_zero j hzero, smul_zero]

end ExoticS4.ArcGroup.Reduction
