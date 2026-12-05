/-
Finite-jet factorization of fixed-weight current cochains for X Lemma 7.9.
-/
module

public import ExoticS4.Lib.ArcGroup.Unipotent.Weights

/-!
# Fixed-weight cochains factor through current jets

For X lines 4892–4901, weight `w` must stabilize before passing to an infinite object.
On the Lie side the cutoff is explicit: a weight-`w` form vanishes whenever one
argument is divisible by `u^N`, for `N > w`. This file constructs the Lie ideals and
quotients and proves factorization, rather than identifying a full dual with a
restricted dual. Identifying these quotients with tangent algebras of the coordinate
Hopf algebras of congruence kernels remains a separate group-side obligation.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct
open Polynomial LieAlgebra.SpecialLinear AlternatingMap TauCeti.LieModule.Cohomology

namespace ExoticS4.ArcGroup.Unipotent

variable (k : Type) [Field k]

local notation "𝔤" => sl (Fin 2) k

/-- The modes divisible by `u^N`. -/
def highModes (N : ℕ) : Set (PolyCurrents k) :=
  {x | ∃ (m : ℕ) (z : 𝔤), N ≤ m ∧ monomial m (1 : k) ⊗ₜ[k] z = x}

/-- The submodule `u^N 𝔰𝔩₂[u]`. -/
def highCurrents (N : ℕ) : Submodule k (PolyCurrents k) :=
  Submodule.span k (highModes k N)

/-- High currents form a Lie ideal: mode brackets add their degrees. -/
theorem lie_mem_highCurrents (N : ℕ) (x y : PolyCurrents k) (hy : y ∈ highCurrents k N) :
    ⁅x, y⁆ ∈ highCurrents k N := by
  have hx : x ∈ Submodule.span k (Set.range fun p : ℕ × 𝔤 ↦
      (monomial p.1 (1 : k) ⊗ₜ[k] p.2 : PolyCurrents k)) := by
    rw [span_modes k]
    trivial
  refine Submodule.span_induction₂ (p := fun (x y : PolyCurrents k) _ _ ↦ ⁅x, y⁆ ∈ highCurrents k N)
    ?_ (fun y _ ↦ by simpa only [zero_lie y] using (highCurrents k N).zero_mem)
    (fun x _ ↦ by simpa only [lie_zero x] using (highCurrents k N).zero_mem)
    (fun x y z _ _ _ hx hy ↦ by simpa only [add_lie x y z] using add_mem hx hy)
    (fun x y z _ _ _ hy hz ↦ by simpa only [lie_add x y z] using add_mem hy hz)
    (fun r x y _ _ h ↦ by simpa only [smul_lie r x y] using Submodule.smul_mem _ r h)
    (fun r x y _ _ h ↦ by simpa only [lie_smul r x y] using Submodule.smul_mem _ r h) hx hy
  rintro _ _ ⟨⟨a, z⟩, rfl⟩ ⟨b, z', hb, rfl⟩
  rw [LieAlgebra.ExtendScalars.bracket_tmul, monomial_mul_monomial, mul_one]
  exact Submodule.subset_span ⟨a + b, ⁅z, z'⁆, by omega, rfl⟩

/-- The ideal of currents divisible by `u^N`. -/
def currentJetIdeal (N : ℕ) : LieIdeal k (PolyCurrents k) where
  __ := highCurrents k N
  lie_mem := fun {x y} hy ↦ lie_mem_highCurrents k N x y hy

/-- The finite-level polynomial current Lie algebra `𝔰𝔩₂[u]/u^N`. -/
abbrev CurrentJet (N : ℕ) : Type := PolyCurrents k ⧸ currentJetIdeal k N

/-- The quotient map to the current jet algebra. -/
abbrev currentJetProjection (N : ℕ) : PolyCurrents k →ₗ⁅k⁆ CurrentJet k N :=
  (currentJetIdeal k N).mkQ

/-- Weight `w` forms kill every mode of degree at least `N > w`, in the first slot. -/
theorem curryLeft_highMode_eq_zero {w n N m : ℕ}
    {ω : PolyCurrents k [⋀^Fin (n + 1)]→ₗ[k] Coeff k}
    (hω : ω ∈ weightCochains k w (n + 1)) (hN : w < N) (hm : N ≤ m) (z : 𝔤) :
    ω.curryLeft (monomial m (1 : k) ⊗ₜ[k] z) = 0 := by
  refine ext_modes fun a z' ↦ ?_
  rw [curryLeft_apply_apply, vecCons_modes, zero_apply]
  exact hω (Fin.cons m a) (Fin.cons z z')
    (by simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]; omega)

/-- A fixed-weight form is conormal to the high-current ideal once `N > w`. -/
theorem weightCochain_mem_conormal {w n N : ℕ}
    {ω : PolyCurrents k [⋀^Fin n]→ₗ[k] Coeff k}
    (hω : ω ∈ weightCochains k w n) (hN : w < N) :
    ω ∈ (highCurrents k N).conormalForms (Fin n) (Coeff k) := by
  cases n with
  | zero => exact Submodule.mem_conormalForms.mpr fun v i ↦ i.elim0
  | succ n =>
    have hker : highCurrents k N ≤ LinearMap.ker ω.curryLeft := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨m, z, hm, rfl⟩
      exact curryLeft_highMode_eq_zero k hω hN hm z
    exact Submodule.mem_conormalForms.mpr fun v i hv ↦
      map_eq_zero_of_curryLeft_eq_zero (hker hv) rfl

/-- Every fixed-weight cochain descends to the current jet quotient, in every degree. -/
theorem exists_currentJetCochain {w n N : ℕ}
    (ω : PolyCurrents k [⋀^Fin n]→ₗ[k] Coeff k)
    (hω : ω ∈ weightCochains k w n) (hN : w < N) :
    ∃ β : CurrentJet k N [⋀^Fin n]→ₗ[k] Coeff k,
      β.compLinearMap (currentJetProjection k N).toLinearMap = ω :=
  Submodule.exists_compLinearMap_mkQ_eq (weightCochain_mem_conormal k hω hN)

/-- Pullback from the current jet quotient is injective on all cochains. -/
theorem currentJetPullback_injective (N n : ℕ) :
    Function.Injective (fun β : CurrentJet k N [⋀^Fin n]→ₗ[k] Coeff k ↦
      β.compLinearMap (currentJetProjection k N).toLinearMap) :=
  AlternatingMap.compLinearMap_injective (currentJetProjection k N).toLinearMap
    (currentJetIdeal k N).surjective_mkQ

/-- The coefficients remain trivial after quotienting the current Lie algebra. -/
instance (N : ℕ) : LieRingModule (CurrentJet k N) (Coeff k) :=
  inferInstanceAs (LieRingModule (CurrentJet k N) (TrivialLieModule k (CurrentJet k N) k))

instance (N : ℕ) : LieModule k (CurrentJet k N) (Coeff k) :=
  inferInstanceAs (LieModule k (CurrentJet k N) (TrivialLieModule k (CurrentJet k N) k))

instance (N : ℕ) : LieModule.IsTrivial (CurrentJet k N) (Coeff k) :=
  inferInstanceAs (LieModule.IsTrivial (CurrentJet k N) (TrivialLieModule k (CurrentJet k N) k))

/-- The actual CE pullback along the current quotient, with trivial coefficients. -/
def jetCochainPullback (N n : ℕ) :
    (CurrentJet k N [⋀^Fin n]→ₗ[k] Coeff k) →ₗ[k]
      (PolyCurrents k [⋀^Fin n]→ₗ[k] Coeff k) :=
  cochainMap LinearMap.id (currentJetProjection k N) n

theorem jetCochainPullback_eq (N n : ℕ) (β : CurrentJet k N [⋀^Fin n]→ₗ[k] Coeff k) :
    jetCochainPullback k N n β = β.compLinearMap (currentJetProjection k N).toLinearMap := by
  ext v
  exact cochainMap_apply LinearMap.id (currentJetProjection k N) β v

theorem jetCochainPullback_injective (N n : ℕ) :
    Function.Injective (jetCochainPullback k N n) :=
  fun β γ h ↦ currentJetPullback_injective k N n
    ((jetCochainPullback_eq k N n β).symm.trans (h.trans (jetCochainPullback_eq k N n γ)))

/-- Current-jet pullback commutes with the genuine CE differential in every degree. -/
theorem jetCochainPullback_d (N n : ℕ) (β : CurrentJet k N [⋀^Fin n]→ₗ[k] Coeff k) :
    jetCochainPullback k N (n + 1) (d k (CurrentJet k N) (Coeff k) n β) =
      d k (PolyCurrents k) (Coeff k) n (jetCochainPullback k N n β) :=
  cochainMap_d LinearMap.id (currentJetProjection k N)
    (fun x m ↦ by simp only [LieModule.IsTrivial.trivial, LinearMap.id_apply]) n β

/-- Jet cochains of weight `w`, defined using the surjective homogeneous quotient map. -/
def jetWeightCochains (N w n : ℕ) :
    Submodule k (CurrentJet k N [⋀^Fin n]→ₗ[k] Coeff k) :=
  (weightCochains k w n).comap (jetCochainPullback k N n)

/-- Pullback restricted to the specified rotation weight. -/
def jetWeightPullback (N w n : ℕ) : jetWeightCochains k N w n →ₗ[k] weightCochains k w n :=
  ((jetCochainPullback k N n).comp (jetWeightCochains k N w n).subtype).codRestrict _
    fun β ↦ β.property

theorem jetWeightPullback_bijective {N w : ℕ} (hN : w < N) (n : ℕ) :
    Function.Bijective (jetWeightPullback k N w n) := by
  refine ⟨?_, ?_⟩
  · intro β γ h
    apply Subtype.ext
    apply currentJetPullback_injective k N n
    have h' : jetCochainPullback k N n β.val = jetCochainPullback k N n γ.val :=
      congrArg Subtype.val h
    simpa only [jetCochainPullback_eq] using h'
  · rintro ⟨ω, hω⟩
    obtain ⟨β, hβ⟩ := exists_currentJetCochain k ω hω hN
    have hβ' : jetCochainPullback k N n β = ω := (jetCochainPullback_eq k N n β).trans hβ
    refine ⟨⟨β, ?_⟩, ?_⟩
    · change jetCochainPullback k N n β ∈ weightCochains k w n
      rwa [hβ']
    · exact Subtype.ext hβ'

/-- **Fixed-weight stabilization in all cochain degrees.** Once `N > w`, pullback from
`𝔰𝔩₂[u]/u^N` is a linear equivalence on weight-`w` CE cochains. -/
def jetWeightEquiv {N w : ℕ} (hN : w < N) (n : ℕ) :
    jetWeightCochains k N w n ≃ₗ[k] weightCochains k w n :=
  LinearEquiv.ofBijective (jetWeightPullback k N w n) (jetWeightPullback_bijective k hN n)

/-- The fixed-weight jet spaces are subcomplexes for the actual CE differential. -/
theorem d_mem_jetWeightCochains {N w n : ℕ}
    {β : CurrentJet k N [⋀^Fin n]→ₗ[k] Coeff k} (hβ : β ∈ jetWeightCochains k N w n) :
    d k (CurrentJet k N) (Coeff k) n β ∈ jetWeightCochains k N w (n + 1) := by
  change jetCochainPullback k N (n + 1) (d k (CurrentJet k N) (Coeff k) n β) ∈
    weightCochains k w (n + 1)
  rw [jetCochainPullback_d]
  exact d_mem_weightCochains k hβ

/-- Fixed-weight jet cochains relative to constant currents. The relative condition
is tested after surjective pullback, so it includes horizontality and invariance. -/
def jetWeightRelativeCochains (N w n : ℕ) :
    Submodule k (CurrentJet k N [⋀^Fin n]→ₗ[k] Coeff k) :=
  (weightRelativeCochains k w n).comap (jetCochainPullback k N n)

/-- The pulled-back relative condition is preserved by the CE differential. -/
theorem d_mem_jetWeightRelativeCochains {N w n : ℕ}
    {β : CurrentJet k N [⋀^Fin n]→ₗ[k] Coeff k}
    (hβ : β ∈ jetWeightRelativeCochains k N w n) :
    d k (CurrentJet k N) (Coeff k) n β ∈ jetWeightRelativeCochains k N w (n + 1) := by
  change jetCochainPullback k N (n + 1) (d k (CurrentJet k N) (Coeff k) n β) ∈
    weightRelativeCochains k w (n + 1)
  rw [jetCochainPullback_d]
  exact d_mem_weightRelativeCochains k hβ

/-- The high-current ideals decrease with the jet cutoff. -/
theorem highCurrents_antitone {N M : ℕ} (hNM : N ≤ M) :
    highCurrents k M ≤ highCurrents k N :=
  Submodule.span_le.mpr fun _ ⟨m, z, hm, hx⟩ ↦
    Submodule.subset_span ⟨m, z, hNM.trans hm, hx⟩

/-- Truncation between current jet Lie algebras. -/
def currentJetTruncation {N M : ℕ} (hNM : N ≤ M) : CurrentJet k M →ₗ⁅k⁆ CurrentJet k N :=
  LieIdeal.factor (show currentJetIdeal k M ≤ currentJetIdeal k N from highCurrents_antitone k hNM)

/-- Truncation is compatible with projection from polynomial currents. -/
theorem currentJetTruncation_projection {N M : ℕ} (hNM : N ≤ M) :
    (currentJetTruncation k hNM).comp (currentJetProjection k M) = currentJetProjection k N :=
  LieIdeal.factor_mkQ (show currentJetIdeal k M ≤ currentJetIdeal k N from
    highCurrents_antitone k hNM)

/-- The all-degree finite-jet factorization is compatible with actual truncations. -/
theorem currentJetTruncation_cochain {N M n : ℕ} (hNM : N ≤ M)
    (β : CurrentJet k N [⋀^Fin n]→ₗ[k] Coeff k) :
    (β.compLinearMap (currentJetTruncation k hNM).toLinearMap).compLinearMap
        (currentJetProjection k M).toLinearMap =
      β.compLinearMap (currentJetProjection k N).toLinearMap := by
  ext v
  exact congrArg β (funext fun i ↦
    DFunLike.congr_fun (currentJetTruncation_projection k hNM) (v i))

variable [CharZero k]

/-- Each relative cocycle of fixed weight has a primitive at the same jet level
once `N > w`. Finite jet cohomology is not asserted to vanish in other weights. -/
theorem exists_jetWeightRelativeCochain_d_eq {N w : ℕ} (hN : w < N) (n : ℕ)
    (β : CurrentJet k N [⋀^Fin (n + 1)]→ₗ[k] Coeff k)
    (hβ : β ∈ jetWeightRelativeCochains k N w (n + 1))
    (hd : d k (CurrentJet k N) (Coeff k) (n + 1) β = 0) :
    ∃ γ ∈ jetWeightRelativeCochains k N w n, d k (CurrentJet k N) (Coeff k) n γ = β := by
  have hd' : d k (PolyCurrents k) (Coeff k) (n + 1) (jetCochainPullback k N (n + 1) β) = 0 := by
    rw [← jetCochainPullback_d, hd, _root_.map_zero]
  obtain ⟨θ, hθ, hθd⟩ := exists_weightRelativeCochain_d_eq k w n _ hβ hd'
  obtain ⟨γ, hγ⟩ := exists_currentJetCochain k θ hθ.2 hN
  have hγ' : jetCochainPullback k N n γ = θ := (jetCochainPullback_eq k N n γ).trans hγ
  refine ⟨γ, ?_, ?_⟩
  · change jetCochainPullback k N n γ ∈ weightRelativeCochains k w n
    rwa [hγ']
  · apply jetCochainPullback_injective k N (n + 1)
    rw [jetCochainPullback_d, hγ', hθd]

end ExoticS4.ArcGroup.Unipotent
