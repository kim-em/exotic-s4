/-
Fixed rotation weights in the Chevalley–Eilenberg complex for X Lemma 7.9.
-/
module

public import ExoticS4.Lib.ArcGroup.RelativeVanishing

/-!
# Rotation weight projectors on current cochains

For X lines 4892–4901, cohomology must be computed weight by weight before taking a
restricted direct sum. Step C was proved on full duals. Here we construct actual split
weight projectors on those duals, commuting with the differential, and use them to
choose primitives of the same weight. This does not assume a rational/Lie comparison.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct
open Polynomial LieAlgebra.SpecialLinear AlternatingMap TauCeti.LieModule.Cohomology

namespace ExoticS4.ArcGroup.Unipotent

variable (k : Type) [Field k]

local notation "𝔤" => sl (Fin 2) k
local notation "C" n => PolyCurrents k [⋀^Fin n]→ₗ[k] Coeff k

/-- Extract weight `w` after shifting the total input weight by `s`. -/
def weightSelector (w s : ℕ) : k[X] →ₗ[k] k :=
  Polynomial.lsum fun m ↦ (if s + m = w then (1 : k) else 0) • LinearMap.id

/-- The functional on scalar-extended coefficients selecting the shifted weight. -/
def weightSelectorTensor (w s : ℕ) : k[X] ⊗[k] Coeff k →ₗ[k] Coeff k :=
  TensorProduct.lift ((LinearMap.lsmul k (Coeff k)).comp (weightSelector k w s))

/-- Projection onto total rotation weight `w - s`, or zero if `s > w`.
The shift lets interior products be handled without truncated subtraction. -/
def weightProject (w s n : ℕ) (ω : C n) : C n :=
  ((weightSelectorTensor k w s).compAlternatingMap
    ((baseChangeAlt k[X] ω).restrictScalars k)).compLinearMap (scaling k)

theorem weightSelector_monomial (w s m : ℕ) :
    weightSelector k w s (monomial m 1) = if s + m = w then 1 else 0 := by
  by_cases h : s + m = w
  all_goals simp [weightSelector, lsum_apply, sum_monomial_index, h]

private theorem prod_monomial_one {n : ℕ} (m : Fin n → ℕ) :
    ∏ j, (monomial (m j) (1 : k)) = monomial (∑ j, m j) 1 := by
  simp_rw [← X_pow_eq_monomial, Finset.prod_pow_eq_pow_sum]

theorem weightProject_modes (w s n : ℕ) (ω : C n) (m : Fin n → ℕ) (z : Fin n → 𝔤) :
    weightProject k w s n ω (fun j ↦ monomial (m j) (1 : k) ⊗ₜ[k] z j) =
      if s + ∑ j, m j = w then ω (fun j ↦ monomial (m j) (1 : k) ⊗ₜ[k] z j) else 0 := by
  simp only [weightProject, compLinearMap_apply, scaling_mode,
    LinearMap.compAlternatingMap_apply, AlternatingMap.coe_restrictScalars,
    baseChangeAlt_tmul, prod_monomial_one, weightSelectorTensor,
    TensorProduct.lift.tmul, LinearMap.comp_apply, weightSelector_monomial,
    LinearMap.lsmul_apply]
  simp only [ite_smul, one_smul, zero_smul]

@[simp]
theorem weightProject_zero (w s n : ℕ) : weightProject k w s n 0 = 0 :=
  ext_modes fun m z ↦ by simp [weightProject_modes]

theorem weightProject_sub (w s n : ℕ) (ω η : C n) :
    weightProject k w s n (ω - η) = weightProject k w s n ω - weightProject k w s n η :=
  ext_modes fun m z ↦ by
    by_cases h : s + ∑ j, m j = w
    all_goals simp [weightProject_modes, h]

/-- Inserting a mode shifts the selected weight. -/
theorem curryLeft_weightProject (w s n a : ℕ) (z : 𝔤) (ω : C(n + 1)) :
    (weightProject k w s (n + 1) ω).curryLeft (monomial a (1 : k) ⊗ₜ[k] z) =
      weightProject k w (s + a) n (ω.curryLeft (monomial a (1 : k) ⊗ₜ[k] z)) :=
  ext_modes fun m z' ↦ by
    simp only [curryLeft_apply_apply, vecCons_modes, weightProject_modes,
      Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, add_assoc]

/-- Lie derivatives along a mode shift the selected weight. -/
theorem lie_weightProject (a : ℕ) (z : 𝔤) :
    ∀ (n w s : ℕ) (ω : C n),
      ⁅(monomial a (1 : k) ⊗ₜ[k] z : PolyCurrents k), weightProject k w s n ω⁆ =
        weightProject k w (s + a) n ⁅(monomial a (1 : k) ⊗ₜ[k] z : PolyCurrents k), ω⁆ := by
  intro n
  induction n with
  | zero => intro w s ω; rw [lie_zeroForm, lie_zeroForm, weightProject_zero]
  | succ n ih =>
    intro w s ω
    refine ext_curryLeft_modes fun b z' ↦ ?_
    have hbr : ⁅(monomial a (1 : k) ⊗ₜ[k] z : PolyCurrents k), monomial b (1 : k) ⊗ₜ[k] z'⁆ =
        monomial (a + b) (1 : k) ⊗ₜ[k] ⁅z, z'⁆ := by
      rw [LieAlgebra.ExtendScalars.bracket_tmul, monomial_mul_monomial, mul_one]
    rw [curryLeft_lie, curryLeft_weightProject, ih, hbr, curryLeft_weightProject,
      curryLeft_weightProject, curryLeft_lie, weightProject_sub, hbr,
      add_right_comm s b a, add_assoc s a b]

/-- Rotation weight projection commutes with the actual CE differential in every degree. -/
theorem d_weightProject :
    ∀ (n w s : ℕ) (ω : C n),
      d k (PolyCurrents k) (Coeff k) n (weightProject k w s n ω) =
        weightProject k w s (n + 1) (d k (PolyCurrents k) (Coeff k) n ω) := by
  intro n
  induction n with
  | zero =>
    intro w s ω
    refine ext_curryLeft_modes fun b z' ↦ ?_
    rw [curryLeft_weightProject, curryLeft_d_zero,
      curryLeft_d_zero, lie_zeroForm, lie_zeroForm, weightProject_zero]
  | succ n ih =>
    intro w s ω
    refine ext_curryLeft_modes fun b z' ↦ ?_
    rw [curryLeft_weightProject, curryLeft_d_succ,
      curryLeft_d_succ, lie_weightProject, curryLeft_weightProject, ih,
      weightProject_sub]

/-- Cochains supported in one rotation weight; this definition is on the full dual. -/
def weightCochains (w n : ℕ) : Submodule k (C n) where
  carrier := {ω | ∀ (m : Fin n → ℕ) (z : Fin n → 𝔤), ∑ j, m j ≠ w →
    ω (fun j ↦ monomial (m j) (1 : k) ⊗ₜ[k] z j) = 0}
  zero_mem' := fun _ _ _ ↦ rfl
  add_mem' := fun hω hη m z hm ↦ by simp [hω m z hm, hη m z hm]
  smul_mem' := fun c ω hω m z hm ↦ by simp [hω m z hm]

/-- Projecting gives a cochain of the selected weight. -/
theorem weightProject_mem (w n : ℕ) (ω : C n) :
    weightProject k w 0 n ω ∈ weightCochains k w n :=
  fun m z hm ↦ by simp [weightProject_modes, hm]

/-- Weight projection fixes every cochain supported in that weight. -/
theorem weightProject_eq_self {w n : ℕ} {ω : C n} (hω : ω ∈ weightCochains k w n) :
    weightProject k w 0 n ω = ω :=
  ext_modes fun m z ↦ by
    by_cases hm : ∑ j, m j = w
    all_goals simp [weightProject_modes, hm, hω m z]

/-- The projectors are idempotent on the full dual. -/
theorem weightProject_idempotent (w n : ℕ) (ω : C n) :
    weightProject k w 0 n (weightProject k w 0 n ω) = weightProject k w 0 n ω :=
  weightProject_eq_self k (weightProject_mem k w n ω)

/-- The weight spaces are subcomplexes. -/
theorem d_mem_weightCochains {w n : ℕ} {ω : C n} (hω : ω ∈ weightCochains k w n) :
    d k (PolyCurrents k) (Coeff k) n ω ∈ weightCochains k w (n + 1) := by
  rw [← weightProject_eq_self k hω, d_weightProject]
  exact weightProject_mem k w (n + 1) _

/-- Weight projection preserves the relative condition in every degree. -/
theorem weightProject_mem_relativeCochains (w : ℕ) :
    ∀ {n : ℕ} {ω : C n},
      ω ∈ relativeCochains k (Coeff k) (constCurrents k) n →
      weightProject k w 0 n ω ∈ relativeCochains k (Coeff k) (constCurrents k) n := by
  intro n
  cases n with
  | zero =>
    intro ω _
    exact mem_relativeCochains_iff.mpr ⟨fun v i ↦ i.elim0, fun _ _ ↦ lie_zeroForm _ _⟩
  | succ n =>
    intro ω hω
    obtain ⟨hv, hinv⟩ := mem_relativeCochains_succ_iff.mp hω
    refine mem_relativeCochains_succ_iff.mpr ⟨?_, ?_⟩
    · intro y hy
      obtain ⟨z, rfl⟩ := mem_constCurrents.mp hy
      have h := curryLeft_weightProject k w 0 n 0 z ω
      rw [monomial_zero_one] at h
      rw [h, hv _ hy, weightProject_zero]
    · intro y hy
      obtain ⟨z, rfl⟩ := mem_constCurrents.mp hy
      have h := lie_weightProject k 0 z (n + 1) w 0 ω
      rw [monomial_zero_one] at h
      rw [h, hinv _ hy, weightProject_zero]

/-- Relative cochains supported in one weight. -/
def weightRelativeCochains (w n : ℕ) : Submodule k (C n) :=
  relativeCochains k (Coeff k) (constCurrents k) n ⊓ weightCochains k w n

/-- The relative fixed-weight spaces form subcomplexes. -/
theorem d_mem_weightRelativeCochains {w n : ℕ} {ω : C n}
    (hω : ω ∈ weightRelativeCochains k w n) :
    d k (PolyCurrents k) (Coeff k) n ω ∈ weightRelativeCochains k w (n + 1) :=
  ⟨d_mem_relativeCochains hω.1, d_mem_weightCochains k hω.2⟩

/-- The actual fixed-weight relative CE complex. -/
def weightRelativeComplex (w : ℕ) : CochainComplex (ModuleCat k) ℕ :=
  cochainSubcomplex (weightRelativeCochains k w) (fun _ _ ↦ d_mem_weightRelativeCochains k)

variable [CharZero k]

/-- Step C supplies a primitive in the same rotation weight, not merely in the full dual.
This is the Lie side of the weight-by-weight passage in X lines 4892–4901. -/
theorem exists_weightRelativeCochain_d_eq (w n : ℕ) (ω : C(n + 1))
    (hω : ω ∈ weightRelativeCochains k w (n + 1))
    (hd : d k (PolyCurrents k) (Coeff k) (n + 1) ω = 0) :
    ∃ θ ∈ weightRelativeCochains k w n, d k (PolyCurrents k) (Coeff k) n θ = ω := by
  obtain ⟨θ, hθ, hθd⟩ := exists_relativeCochain_d_eq n ω hω.1 hd
  refine ⟨weightProject k w 0 n θ,
    ⟨weightProject_mem_relativeCochains k w hθ, weightProject_mem k w n θ⟩, ?_⟩
  rw [d_weightProject, hθd, weightProject_eq_self k hω.2]

/-- The categorical cohomology of each relative weight complex vanishes in positive degrees.
No identification of full duals with rational cochains is used. -/
theorem weightRelativeCohomologyVanishes (w n : ℕ) :
    CategoryTheory.Limits.IsZero ((weightRelativeComplex k w).homology (n + 1)) := by
  refine (HomologicalComplex.exactAt_iff_isZero_homology _ _).mp ?_
  rw [HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 2) (by simp) (by simp),
    CategoryTheory.ShortComplex.moduleCat_exact_iff]
  intro ω hω
  let ω' : weightRelativeCochains k w (n + 1) := ω
  change ((weightRelativeComplex k w).d (n + 1) (n + 2)) ω' = 0 at hω
  simp only [weightRelativeComplex, cochainSubcomplex_d_succ] at hω
  have hd : d k (PolyCurrents k) (Coeff k) (n + 1) ω'.val = 0 := by
    rw [← coe_cochainSubcomplexD (weightRelativeCochains k w)
      (fun _ _ ↦ d_mem_weightRelativeCochains k) ω']
    exact congrArg Subtype.val hω
  obtain ⟨θ, hθ, hθd⟩ := exists_weightRelativeCochain_d_eq k w n ω'.val ω'.property hd
  refine ⟨(⟨θ, hθ⟩ : weightRelativeCochains k w n), ?_⟩
  change ((weightRelativeComplex k w).d n (n + 1)) (⟨θ, hθ⟩ : weightRelativeCochains k w n) = ω'
  simp only [weightRelativeComplex, cochainSubcomplex_d_succ]
  exact Subtype.ext ((coe_cochainSubcomplexD (weightRelativeCochains k w)
    (fun _ _ ↦ d_mem_weightRelativeCochains k) _).trans hθd)

end ExoticS4.ArcGroup.Unipotent
