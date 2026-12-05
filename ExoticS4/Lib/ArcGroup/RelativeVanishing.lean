/-
Vanishing of the relative cohomology of `𝔰𝔩₂[u]` in positive degrees.
-/
module

public import ExoticS4.Lib.ArcGroup.WeightInverse

/-!
# `H^{>0}(𝔰𝔩₂[u], 𝔰𝔩₂; k) = 0` in characteristic zero

Step C of the plan for X Lemma 7.9 (`ExoticS4/Lib/ArcGroup/STATUS.md`). Let `ω` be a relative
cocycle of degree `n + 1` and `η = weightInv 0 ω`, so that `L_E η = ω`. Then `η` is again a
relative cocycle, so `Ω η = 0` and the Laplacian identity `d ∂ + ∂ d = 2 L_E - ½ Ω` gives
`d ∂ η = 2 ω`. The codifferential `∂` preserves relative cochains because the cobracket is
equivariant for, and vanishes on, constant currents. Hence `ω = d (½ ∂ η)` is a relative
coboundary.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct
open Polynomial LieAlgebra.SpecialLinear AlternatingMap TauCeti.LieModule.Cohomology

namespace ExoticS4.ArcGroup

section Generic

variable {R L N : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup N] [Module R N]

/-- The codifferential of the zero cobracket vanishes. -/
theorem codiff_zero_cobracket :
    ∀ (n : ℕ) (ω : L [⋀^Fin (n + 1)]→ₗ[R] N), codiff (0 : L →ₗ[R] L ⊗[R] L) n ω = 0 := by
  intro n
  induction n with
  | zero => intro ω; exact codiff_zero _ ω
  | succ n ih =>
    intro ω
    refine curryLeft_injective (LinearMap.ext fun x ↦ ?_)
    rw [curryLeft_codiff_succ, ih, LinearMap.zero_apply, _root_.map_zero, LinearMap.zero_apply,
      sub_zero, curryLeft_zero, LinearMap.zero_apply]

end Generic

variable (k : Type) [Field k]

local notation "𝔤" => sl (Fin 2) k

variable {k} in
theorem mem_constCurrents {y : PolyCurrents k} :
    y ∈ constCurrents k ↔ ∃ z : 𝔤, (1 : k[X]) ⊗ₜ[k] z = y :=
  Iff.rfl

variable {k}

/-- Forms invariant under constant currents are killed by the Casimir. -/
theorem casimirOp_eq_zero_of_invariant {n : ℕ} (c : k)
    {η : PolyCurrents k [⋀^Fin n]→ₗ[k] Coeff k}
    (h : ∀ y ∈ constCurrents k, ⁅y, η⁆ = 0) :
    casimirOp (constE k) (constF k) (constH k) c n η = 0 := by
  rw [casimirOp_apply, h (constF k) ⟨_, rfl⟩, h (constE k) ⟨_, rfl⟩, h (constH k) ⟨_, rfl⟩,
    lie_zero, lie_zero, lie_zero, smul_zero, add_zero, add_zero]

/-- Relative cochains vanish on constant currents. -/
theorem mem_vanishOnConst_of_mem_relativeCochains {n : ℕ}
    {ω : PolyCurrents k [⋀^Fin n]→ₗ[k] Coeff k}
    (h : ω ∈ relativeCochains k (Coeff k) (constCurrents k) n) : ω ∈ vanishOnConst k n := by
  rw [vanishOnConst, Submodule.mem_conormalForms]
  exact fun v j hv ↦ (mem_relativeCochains_iff.mp h).1 v j hv

variable [CharZero k]

/-- The codifferential of the cobracket preserves cochains relative to the constant currents. -/
theorem codiff_mem_relativeCochains {n : ℕ} {η : PolyCurrents k [⋀^Fin (n + 1)]→ₗ[k] Coeff k}
    (hη : η ∈ relativeCochains k (Coeff k) (constCurrents k) (n + 1)) :
    codiff (cobracket k) n η ∈ relativeCochains k (Coeff k) (constCurrents k) n := by
  obtain ⟨hv, hinv⟩ := mem_relativeCochains_succ_iff.mp hη
  have hinv' : ∀ y ∈ constCurrents k, ⁅y, codiff (cobracket k) n η⁆ = 0 := by
    intro y hy
    obtain ⟨z, rfl⟩ := mem_constCurrents.mp hy
    have h0 : cocycleDefect (cobracket k) ((1 : k[X]) ⊗ₜ[k] z) = 0 :=
      LinearMap.ext fun y ↦ cocycleDefect_const k z y
    rw [lie_codiff, hinv _ hy, _root_.map_zero, h0, codiff_zero_cobracket, add_zero]
  cases n with
  | zero => exact mem_relativeCochains_iff.mpr ⟨fun v i ↦ i.elim0, hinv'⟩
  | succ n =>
    refine mem_relativeCochains_succ_iff.mpr ⟨fun y hy ↦ ?_, hinv'⟩
    obtain ⟨z, rfl⟩ := mem_constCurrents.mp hy
    rw [curryLeft_codiff_succ, hv _ hy, _root_.map_zero, cobracket_const, _root_.map_zero,
      LinearMap.zero_apply, sub_zero]

omit [CharZero k] in
/-- Division by the total weight preserves cochains relative to the constant currents. -/
theorem weightInv_mem_relativeCochains {n : ℕ} {ω : PolyCurrents k [⋀^Fin (n + 1)]→ₗ[k] Coeff k}
    (hω : ω ∈ relativeCochains k (Coeff k) (constCurrents k) (n + 1)) :
    weightInv k 0 (n + 1) ω ∈ relativeCochains k (Coeff k) (constCurrents k) (n + 1) := by
  obtain ⟨hv, hinv⟩ := mem_relativeCochains_succ_iff.mp hω
  refine mem_relativeCochains_succ_iff.mpr ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · obtain ⟨z, rfl⟩ := mem_constCurrents.mp hy
    have h := curryLeft_weightInv k 0 n 0 z ω
    rw [monomial_zero_one] at h
    rw [h, hv _ hy, weightInv_zero]
  · obtain ⟨z, rfl⟩ := mem_constCurrents.mp hy
    have h := lie_weightInv k 0 z (n + 1) 0 ω
    rw [monomial_zero_one] at h
    rw [h, hinv _ hy, weightInv_zero]

/-- Every relative cocycle of positive degree on `𝔰𝔩₂[u]` is the differential of a relative
cochain. -/
theorem exists_relativeCochain_d_eq (n : ℕ) (ω : PolyCurrents k [⋀^Fin (n + 1)]→ₗ[k] Coeff k)
    (hω : ω ∈ relativeCochains k (Coeff k) (constCurrents k) (n + 1))
    (hd : d k (PolyCurrents k) (Coeff k) (n + 1) ω = 0) :
    ∃ θ ∈ relativeCochains k (Coeff k) (constCurrents k) n,
      d k (PolyCurrents k) (Coeff k) n θ = ω := by
  have hηrel := weightInv_mem_relativeCochains hω
  have hηd : d k (PolyCurrents k) (Coeff k) (n + 1) (weightInv k 0 (n + 1) ω) = 0 := by
    rw [d_weightInv, hd, weightInv_zero]
  have hlap := currentLaplacian_eq k (n + 1) _ (mem_vanishOnConst_of_mem_relativeCochains hηrel)
  rw [show laplacian (cobracket k) (n + 1) = d k (PolyCurrents k) (Coeff k) n ∘ₗ
      codiff (cobracket k) n + codiff (cobracket k) (n + 1) ∘ₗ
        d k (PolyCurrents k) (Coeff k) (n + 1) from rfl,
    LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, hηd, _root_.map_zero, add_zero,
    currentRHS, laplacianRHS, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    euler_weightInv k n ω (mem_vanishOnConst_of_mem_relativeCochains hω),
    casimirOp_eq_zero_of_invariant _ (mem_relativeCochains_iff.mp hηrel).2, smul_zero,
    sub_zero] at hlap
  refine ⟨(2 : k)⁻¹ • codiff (cobracket k) n (weightInv k 0 (n + 1) ω),
    Submodule.smul_mem _ _ (codiff_mem_relativeCochains hηrel), ?_⟩
  rw [map_smul, hlap, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

variable (k) in
/-- **`H^{>0}(𝔰𝔩₂[u], 𝔰𝔩₂; k) = 0`** over a field of characteristic zero: step C of the plan for
X Lemma 7.9. -/
theorem relativeCurrentCohomologyVanishes : RelativeCurrentCohomologyVanishes k := by
  intro n
  refine (HomologicalComplex.exactAt_iff_isZero_homology _ _).mp ?_
  rw [HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 2) (by simp) (by simp),
    CategoryTheory.ShortComplex.moduleCat_exact_iff]
  intro ω hω
  let ω' : relativeCochains k (Coeff k) (constCurrents k) (n + 1) := ω
  change ((relativeCochainComplex k (Coeff k) (constCurrents k)).d (n + 1) (n + 2)) ω' = 0 at hω
  rw [cochainSubcomplex_d_succ] at hω
  have hd : d k (PolyCurrents k) (Coeff k) (n + 1) ω'.val = 0 := by
    rw [← coe_cochainSubcomplexD (relativeCochains k (Coeff k) (constCurrents k))
      (fun _ _ ↦ d_mem_relativeCochains) ω']
    exact congrArg Subtype.val hω
  obtain ⟨θ, hθ, hθd⟩ := exists_relativeCochain_d_eq n ω'.val ω'.property hd
  refine ⟨(⟨θ, hθ⟩ : relativeCochains k (Coeff k) (constCurrents k) n), ?_⟩
  change ((relativeCochainComplex k (Coeff k) (constCurrents k)).d n (n + 1))
    (⟨θ, hθ⟩ : relativeCochains k (Coeff k) (constCurrents k) n) = ω'
  rw [cochainSubcomplex_d_succ]
  exact Subtype.ext ((coe_cochainSubcomplexD (relativeCochains k (Coeff k) (constCurrents k))
    (fun _ _ ↦ d_mem_relativeCochains) _).trans hθd)

end ExoticS4.ArcGroup
