/-
Radial shrinking of balls about their centres.
-/
module

public import ExoticS4.Lib.Topology.PositiveInputJetFibreLocal
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.ManifoldFamily

/-!
# Radial shrinking of balls

Precomposing a ball `e : D₃ → N` with two successive radial contractions of `D₃` about its centre
(`ExoticS4.Annular.shrinkMap`) keeps it a smooth embedding with the same jet at the origin. The
contractions depend smoothly on their parameters, so scaling the parameters to `0` gives a
continuous path of such maps from the identity.
-/

@[expose] public noncomputable section

open Set Filter Function Topology TauCeti Manifold
open scoped ContDiff Manifold TauCeti.ManifoldWeakWhitney

namespace ExoticS4.Annular

local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "D₃" => Metric.closedBall (0 : E₃) 1

local instance : Fact (Module.finrank ℝ E₃ = 3) := ⟨finrank_euclideanSpace_fin⟩

/-- A radial contraction about `0` multiplies by a factor in `(0, 1]`. -/
theorem radialContraction_zero_eq_smul (κ : ℝ) (z : E₃) :
    radialContraction 0 κ z = (√(1 + κ * ‖toEuclidean z‖ ^ 2))⁻¹ • z := by
  apply toEuclidean.injective
  rw [toEuclidean_radialContraction, map_smul]
  simp

/-- A radial contraction about `0` with nonnegative parameter does not increase norms. -/
theorem norm_radialContraction_zero_le {κ : ℝ} (hκ : 0 ≤ κ) (z : E₃) :
    ‖radialContraction 0 κ z‖ ≤ ‖z‖ := by
  have h1 : 1 ≤ √(1 + κ * ‖toEuclidean z‖ ^ 2) :=
    Real.one_le_sqrt.mpr (le_add_of_nonneg_right (by positivity))
  rw [radialContraction_zero_eq_smul, norm_smul, norm_inv, Real.norm_eq_abs,
    abs_of_pos (zero_lt_one.trans_le h1)]
  exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ h1)

/-- A radial contraction about `0` with positive parameter strictly decreases nonzero norms. -/
theorem norm_radialContraction_zero_lt {κ : ℝ} (hκ : 0 < κ) {z : E₃} (hz : z ≠ 0) :
    ‖radialContraction 0 κ z‖ < ‖z‖ := by
  have hT : 0 < ‖toEuclidean z‖ := norm_pos_iff.2 ((map_ne_zero_iff _ toEuclidean.injective).2 hz)
  have h1 : 1 < √(1 + κ * ‖toEuclidean z‖ ^ 2) :=
    Real.lt_sqrt_of_sq_lt (by nlinarith [mul_pos hκ (pow_pos hT 2)])
  rw [radialContraction_zero_eq_smul, norm_smul, norm_inv, Real.norm_eq_abs,
    abs_of_pos (zero_lt_one.trans h1)]
  exact mul_lt_of_lt_one_left (norm_pos_iff.2 hz) (inv_lt_one_of_one_lt₀ h1)

/-- Two successive radial contractions about `0`, read in `E₃`. -/
def shrinkFun (a b : ℝ) (z : E₃) : E₃ :=
  radialContraction 0 (a ^ 2) (radialContraction 0 (b ^ 2) z)

/-- Two successive radial contractions do not increase norms. -/
theorem norm_shrinkFun_le (a b : ℝ) (z : E₃) : ‖shrinkFun a b z‖ ≤ ‖z‖ :=
  (norm_radialContraction_zero_le (sq_nonneg a) _).trans
    (norm_radialContraction_zero_le (sq_nonneg b) _)

/-- Two successive radial contractions of `D₃` about its centre. -/
def shrinkMap (a b : ℝ) (y : D₃) : D₃ :=
  ⟨shrinkFun a b y, mem_closedBall_zero_iff.2
    ((norm_shrinkFun_le a b _).trans (mem_closedBall_zero_iff.1 y.property))⟩

/-- The shrinking of `D₃` read in `E₃`. -/
@[simp] theorem shrinkMap_val (a b : ℝ) (y : D₃) : (shrinkMap a b y : E₃) = shrinkFun a b y :=
  rfl

/-- Shrinking with both parameters `0` is the identity. -/
theorem shrinkMap_zero : shrinkMap 0 0 = id := by
  funext y
  ext1
  simp [shrinkFun]

/-- The shrinking fixes the centre. -/
theorem shrinkMap_origin (a b : ℝ) : shrinkMap a b inputDiscOrigin = inputDiscOrigin := by
  ext1
  simp [shrinkFun, inputDiscOrigin]

/-- Two successive radial contractions form a local diffeomorphism. -/
theorem isLocalDiffeomorph_shrinkFun (a b : ℝ) :
    IsLocalDiffeomorph 𝓘(ℝ, E₃) 𝓘(ℝ, E₃) ∞ (shrinkFun a b) := fun z ↦
  IsLocalDiffeomorphAt.comp (hf := isLocalDiffeomorph_radialContraction 0 le_rfl (sq_nonneg b) z)
    (hg := isLocalDiffeomorph_radialContraction 0 le_rfl (sq_nonneg a) _)

/-- Two successive radial contractions form an injective map. -/
theorem injective_shrinkFun (a b : ℝ) : Injective (shrinkFun a b) :=
  (isEmbedding_radialContraction 0 (sq_nonneg a)).injective.comp
    (isEmbedding_radialContraction 0 (sq_nonneg b)).injective

/-- The derivative of the shrinking at the centre is the identity. -/
theorem hasFDerivAt_shrinkFun (a b : ℝ) :
    HasFDerivAt (shrinkFun a b) (ContinuousLinearMap.id ℝ E₃) 0 := by
  have ha : HasFDerivAt (radialContraction 0 (a ^ 2)) (ContinuousLinearMap.id ℝ E₃)
      (radialContraction (0 : E₃) (b ^ 2) 0) := by
    rw [radialContraction_self]
    exact hasFDerivAt_radialContraction_self 0 (a ^ 2)
  exact ha.comp (0 : E₃) (hasFDerivAt_radialContraction_self (0 : E₃) (b ^ 2))

/-- The shrinking is jointly smooth in a scaling of its parameters and the point. -/
theorem contMDiff_shrinkMap_smul (a b : ℝ) :
    ContMDiff (𝓘(ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) ∞ fun q : ℝ × D₃ ↦ shrinkMap (q.1 * a) (q.1 * b) q.2 := by
  rw [contMDiff_iff_comp_subtypeVal_closedBall]
  have hval : ContMDiff (𝓘(ℝ).prod (𝓡∂ 3)) 𝓘(ℝ, E₃) ∞ fun q : ℝ × D₃ ↦ (q.2 : E₃) :=
    isImmersion_closedBall_val.contMDiff.comp contMDiff_snd
  have hs : ContMDiff (𝓘(ℝ).prod (𝓡∂ 3)) 𝓘(ℝ) ∞ fun q : ℝ × D₃ ↦ q.1 :=
    contMDiff_fst
  have hb : ContMDiff (𝓘(ℝ).prod (𝓡∂ 3)) 𝓘(ℝ, E₃) ∞ fun q : ℝ × D₃ ↦
      radialContraction 0 ((q.1 * b) ^ 2) (q.2 : E₃) :=
    contMDiff_radialContraction 0 le_rfl ((hs.mul contMDiff_const).pow 2)
      (fun _ ↦ sq_nonneg _) hval
  exact contMDiff_radialContraction 0 le_rfl ((hs.mul contMDiff_const).pow 2)
    (fun _ ↦ sq_nonneg _) hb

/-- The shrinking as a smooth self-map of `D₃`. -/
def shrinkCM (a b : ℝ) : C^∞⟮𝓡∂ 3, D₃; 𝓡∂ 3, D₃⟯ :=
  ⟨shrinkMap a b, by
    have h := (contMDiff_shrinkMap_smul a b).comp
      ((contMDiff_const (c := (1 : ℝ))).prodMk contMDiff_id)
    simp only [one_mul, Function.comp_def] at h
    exact h⟩

/-- The shrinkings with scaled parameters form a continuous path of smooth self-maps of `D₃`. -/
theorem continuous_shrinkCM_smul (a b : ℝ) : Continuous fun s : ℝ ↦ shrinkCM (s * a) (s * b) :=
  ContMDiff.continuous_manifoldWeakWhitney (contMDiff_shrinkMap_smul a b)

/-- The shrinking maps `D₃` into the open unit ball when its inner parameter is nonzero. -/
theorem norm_shrinkFun_lt_one (a : ℝ) {b : ℝ} (hb : b ≠ 0) (y : D₃) :
    ‖shrinkFun a b y‖ < 1 := by
  by_cases hy : (y : E₃) = 0
  · simp [shrinkFun, hy]
  · calc ‖shrinkFun a b y‖ ≤ ‖radialContraction 0 (b ^ 2) (y : E₃)‖ :=
          norm_radialContraction_zero_le (sq_nonneg a) _
      _ < ‖(y : E₃)‖ := norm_radialContraction_zero_lt (by positivity) hy
      _ ≤ 1 := mem_closedBall_zero_iff.1 y.property

variable {K N : Type*} [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N]
  {I : ModelWithCorners ℝ E₃ K} [IsManifold I ∞ N]

/-- Shrinking a ball with interior values keeps it a smooth embedding. -/
theorem isSmoothEmbedding_comp_shrinkMap [T2Space N] {e : D₃ → N}
    (he : IsSmoothEmbedding (𝓡∂ 3) I ∞ e) (hint : ∀ y, I.IsInteriorPoint (e y)) {a b : ℝ}
    (hab : a = 0 ∧ b = 0 ∨ b ≠ 0) : IsSmoothEmbedding (𝓡∂ 3) I ∞ (e ∘ shrinkMap a b) := by
  rcases hab with ⟨rfl, rfl⟩ | hb
  · rw [shrinkMap_zero]
    exact he
  · exact isSmoothEmbedding_comp_of_norm_lt_one he hint (ρ' := shrinkFun a b) (fun y ↦ rfl)
      (fun y ↦ isLocalDiffeomorph_shrinkFun a b y) (norm_shrinkFun_lt_one a hb)
      fun y₁ y₂ h ↦ Subtype.ext (injective_shrinkFun a b (congrArg Subtype.val h))

omit [IsManifold I ∞ N] in
/-- Shrinking a ball does not change its derivative at the origin. -/
theorem mfderiv_comp_shrinkMap_origin {e : D₃ → N}
    (he : MDifferentiableAt (𝓡∂ 3) I e inputDiscOrigin) (a b : ℝ)
    (v : TangentSpace (𝓡∂ 3) inputDiscOrigin) :
    mfderiv (𝓡∂ 3) I (e ∘ shrinkMap a b) inputDiscOrigin v =
      mfderiv (𝓡∂ 3) I e inputDiscOrigin v := by
  have hS : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3) (shrinkMap a b) inputDiscOrigin :=
    ((shrinkCM a b).contMDiff _).mdifferentiableAt (by simp)
  have he' : MDifferentiableAt (𝓡∂ 3) I e (shrinkMap a b inputDiscOrigin) := by
    rw [shrinkMap_origin]
    exact he
  have hval : ∀ y : D₃, MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, E₃) (Subtype.val : D₃ → E₃) y :=
    fun y ↦ (isImmersion_closedBall_val.contMDiff _).mdifferentiableAt (by simp)
  -- The derivative of the shrinking at the origin is the identity.
  have hid : mfderiv (𝓡∂ 3) (𝓡∂ 3) (shrinkMap a b) inputDiscOrigin v = v := by
    apply injective_mfderiv_subtypeVal_closedBall (n := 3) inputDiscOrigin
    have h₁ : mfderiv (𝓡∂ 3) 𝓘(ℝ, E₃) (Subtype.val ∘ shrinkMap a b) inputDiscOrigin v =
        mfderiv (𝓡∂ 3) 𝓘(ℝ, E₃) Subtype.val (shrinkMap a b inputDiscOrigin)
          (mfderiv (𝓡∂ 3) (𝓡∂ 3) (shrinkMap a b) inputDiscOrigin v) := by
      rw [mfderiv_comp inputDiscOrigin (hval _) hS]
      rfl
    have h₂ : mfderiv (𝓡∂ 3) 𝓘(ℝ, E₃) (Subtype.val ∘ shrinkMap a b) inputDiscOrigin v =
        mfderiv (𝓡∂ 3) 𝓘(ℝ, E₃) Subtype.val inputDiscOrigin v := by
      have hf : Subtype.val ∘ shrinkMap a b = shrinkFun a b ∘ (Subtype.val : D₃ → E₃) := rfl
      have hd : MDifferentiableAt 𝓘(ℝ, E₃) 𝓘(ℝ, E₃) (shrinkFun a b)
          ((inputDiscOrigin : D₃) : E₃) :=
        (hasFDerivAt_shrinkFun a b).differentiableAt.mdifferentiableAt
      rw [hf, mfderiv_comp inputDiscOrigin hd (hval _), mfderiv_eq_fderiv]
      change fderiv ℝ (shrinkFun a b) 0 _ = _
      rw [(hasFDerivAt_shrinkFun a b).fderiv]
      rfl
    rw [shrinkMap_origin] at h₁
    exact h₁.symm.trans h₂
  rw [mfderiv_comp inputDiscOrigin he' hS]
  change mfderiv (𝓡∂ 3) I e (shrinkMap a b inputDiscOrigin)
    (mfderiv (𝓡∂ 3) (𝓡∂ 3) (shrinkMap a b) inputDiscOrigin v) = _
  rw [hid, shrinkMap_origin]

end ExoticS4.Annular
