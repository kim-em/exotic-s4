/-
Supported local isotopy sections for interior linear frames.
-/
module

public import ExoticS4.Lib.Annular.FramedExterior

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Comp
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.ManifoldFamily
import TauCeti.Geometry.Manifold.Diffeomorph.Extend
import TauCeti.Geometry.Manifold.Diffeomorph.Family
import TauCeti.Geometry.Manifold.Diffeomorph.Perturbation
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Supported local isotopy sections for interior linear frames

Let `N` be a Hausdorff smooth manifold (possibly with corners) modelled on a finite-dimensional
real normed space `E`, and let `U` be an open subset of its interior. Given finitely many distinct
points in `U` equipped with linear frames of `TN`, nearby frame configurations are reached by a
continuous family of ambient diffeomorphisms from the identity, supported in a fixed compact
subset of `U`, stationary at the reference configuration, and with inverses varying continuously
in the weak Whitney topology.

The construction proceeds in three steps:

1. **Euclidean 1-jet motions** (`ExoticS4.exists_diffeomorph_family_apply_and_fderiv`):
   around a point `c : E` in a ball `B(c, r)`, smoothly cut off the affine perturbation
   `p ↦ p + t · ρ(p) · (d + A(p - c))` in `(d, A, t) ∈ E × (E →L[ℝ] E) × ℝ` so that its spatial
   derivative stays strictly within `1/2` of the identity everywhere. By
   `LipschitzWith.idAddDiffeomorph` and `Diffeomorph.contMDiff_symm_family`, both the forward maps
   and their inverses depend jointly `C^∞`-smoothly on `(d, A, t, p)`.
2. **Single-point chart extension** (`ExoticS4.exists_singleFrameMotion`):
   extend the Euclidean family through `extChartAt I y` by `Diffeomorph.chartExtend`. Since
   `y ∈ I.interior N`, a closed ball around `extChartAt I y y` lies in
   `interior (extChartAt I y).target`, so the extended family and its inverse are jointly `C^∞` on
   the manifold, hence continuous into `C^∞⟮I, N; I, N⟯` with the weak Whitney topology by
   `ContMDiff.continuous_manifoldWeakWhitney`. Reading nearby frames in the canonical tangent
   trivialization at `y` supplies the continuous map into `(d, A)`.
3. **Finite disjoint assembly** (`ExoticS4.hasSupportedLinearSections_of_subset_interior`):
   separate the `m` distinct centres by pairwise disjoint open subsets of `U`, apply the
   single-point construction in each, and compose the resulting diffeomorphisms. Continuity of
   composition in the weak Whitney topology (`ContMDiffMap.continuous_comp_manifoldWeakWhitney`)
   yields continuity of both the composite family and its inverse, while disjointness ensures that
   near each centre the composite agrees identically with that centre's local motion.
-/

@[expose] public noncomputable section

open Set Metric Filter Topology Bundle TauCeti
open scoped ContDiff Manifold NNReal TauCeti.ManifoldWeakWhitney

namespace ExoticS4

section EuclideanOneJet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Compactly supported 1-jet motions on a Euclidean space.**
Given `c : E` and `r > 0`, there exist thresholds `δ_d, δ_A > 0` and a family
`τ : (E × (E →L[ℝ] E) × ℝ) → E ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E` such that:
* both `τ` and `τ.symm` are jointly `C^∞` in parameter and point;
* every `τ q` fixes all points outside `closedBall c r`;
* `τ (d, A, 0) = id` and `τ (0, 0, t) = id`;
* for `‖d‖ < δ_d`, `‖A‖ < δ_A`, `τ (d, A, 1)` sends `c` to `c + d` with Fréchet derivative
  `id + A` at `c`. -/
theorem exists_diffeomorph_family_apply_and_fderiv (c : E) {r : ℝ} (hr : 0 < r) :
    ∃ (δd δA : ℝ), 0 < δd ∧ 0 < δA ∧
      ∃ τ : (E × (E →L[ℝ] E) × ℝ) → E ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E,
        ContDiff ℝ ∞ (fun q : (E × (E →L[ℝ] E) × ℝ) × E ↦ τ q.1 q.2) ∧
        ContDiff ℝ ∞ (fun q : (E × (E →L[ℝ] E) × ℝ) × E ↦ (τ q.1).symm q.2) ∧
        (∀ q, ∀ p ∉ closedBall c r, τ q p = p) ∧
        (∀ d A, τ (d, A, 0) = Diffeomorph.refl 𝓘(ℝ, E) E ∞) ∧
        (∀ t, τ (0, 0, t) = Diffeomorph.refl 𝓘(ℝ, E) E ∞) ∧
        (∀ d A, ‖d‖ < δd → ‖A‖ < δA →
          τ (d, A, 1) c = c + d ∧
          HasFDerivAt (τ (d, A, 1)) (ContinuousLinearMap.id ℝ E + A) c) := by
  let ρ : ContDiffBump c := ⟨r / 2, r, by positivity, by linarith⟩
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport ρ.hasCompactSupport
    (ρ.contDiff (n := 1)) one_ne_zero
  -- Smoothly cut off `t`, `d`, and `A` so the perturbation derivative stays bounded by `1/2`.
  let χt : ContDiffBump (0 : ℝ) := ⟨1, 2, by positivity, by norm_num⟩
  let κt : ℝ → ℝ := fun t ↦ χt t * t
  have hκt_bound (t : ℝ) : |κt t| ≤ 2 := by
    by_cases ht : |t| < 2
    · rw [abs_mul, abs_of_nonneg χt.nonneg]
      calc χt t * |t| ≤ 1 * |t| := mul_le_mul_of_nonneg_right χt.le_one (abs_nonneg t)
        _ ≤ 2 := by linarith
    · have h0 : χt t = 0 := χt.zero_of_le_dist (by simpa [Real.dist_eq] using not_lt.mp ht)
      simp [κt, h0]
  have hκt_zero : κt 0 = 0 := by simp [κt]
  have hκt_one : κt 1 = 1 := by
    have h1 : (1 : ℝ) ∈ closedBall (0 : ℝ) 1 := by simp [mem_closedBall]
    simp [κt, χt.one_of_mem_closedBall h1]
  set Bd : ℝ := 1 / (8 * ((L : ℝ) + 1)) with hBd_def
  set BA : ℝ := 1 / (8 * ((L : ℝ) * r + 2)) with hBA_def
  have hBd : 0 < Bd := by positivity
  have hBA : 0 < BA := by positivity
  let χd : ContDiffBump (0 : E) := ⟨Bd / 2, Bd, by positivity, by linarith⟩
  let κd : E → E := fun d ↦ χd d • d
  have hκd_bound (d : E) : ‖κd d‖ ≤ Bd := by
    by_cases hd : ‖d‖ < Bd
    · rw [norm_smul, Real.norm_of_nonneg χd.nonneg]
      calc χd d * ‖d‖ ≤ 1 * ‖d‖ := mul_le_mul_of_nonneg_right χd.le_one (norm_nonneg d)
        _ ≤ Bd := by linarith
    · have h0 : χd d = 0 := χd.zero_of_le_dist (by simpa [dist_zero_right] using not_lt.mp hd)
      simp [κd, h0, hBd.le]
  let χA : ContDiffBump (0 : E →L[ℝ] E) := ⟨BA / 2, BA, by positivity, by linarith⟩
  let κA : (E →L[ℝ] E) → (E →L[ℝ] E) := fun A ↦ χA A • A
  have hκA_bound (A : E →L[ℝ] E) : ‖κA A‖ ≤ BA := by
    by_cases hA : ‖A‖ < BA
    · rw [norm_smul, Real.norm_of_nonneg χA.nonneg]
      calc χA A * ‖A‖ ≤ 1 * ‖A‖ := mul_le_mul_of_nonneg_right χA.le_one (norm_nonneg A)
        _ ≤ BA := by linarith
    · have h0 : χA A = 0 := χA.zero_of_le_dist (by simpa [dist_zero_right] using not_lt.mp hA)
      simp [κA, h0, hBA.le]
  -- Define the perturbation `u q p = ρ p • (κt t • (κd d + κA A (p - c)))`.
  let u : (E × (E →L[ℝ] E) × ℝ) → E → E := fun q p ↦
    ρ p • (κt q.2.2 • (κd q.1 + κA q.2.1 (p - c)))
  have hu_contDiff : ContDiff ℝ ∞ (fun z : (E × (E →L[ℝ] E) × ℝ) × E ↦ u z.1 z.2) := by
    have hρ : ContDiff ℝ ∞ (fun z : (E × (E →L[ℝ] E) × ℝ) × E ↦ ρ z.2) :=
      ρ.contDiff.comp contDiff_snd
    have ht : ContDiff ℝ ∞ (fun z : (E × (E →L[ℝ] E) × ℝ) × E ↦ κt z.1.2.2) :=
      (χt.contDiff.mul contDiff_id).comp (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))
    have hd : ContDiff ℝ ∞ (fun z : (E × (E →L[ℝ] E) × ℝ) × E ↦ κd z.1.1) :=
      (χd.contDiff.smul contDiff_id).comp (contDiff_fst.comp contDiff_fst)
    have hA : ContDiff ℝ ∞ (fun z : (E × (E →L[ℝ] E) × ℝ) × E ↦ κA z.1.2.1) :=
      (χA.contDiff.smul contDiff_id).comp (contDiff_fst.comp (contDiff_snd.comp contDiff_fst))
    have hsub : ContDiff ℝ ∞ (fun z : (E × (E →L[ℝ] E) × ℝ) × E ↦ z.2 - c) :=
      contDiff_snd.sub contDiff_const
    exact hρ.smul (ht.smul (hd.add (hA.clm_apply hsub)))
  have hu_slice (q : E × (E →L[ℝ] E) × ℝ) : ContDiff ℝ ∞ (u q) :=
    hu_contDiff.comp (contDiff_const.prodMk contDiff_id)
  -- Bound `‖fderiv ℝ (u q) p‖ ≤ 1/2` everywhere, giving a uniform `1/2`-Lipschitz constant.
  have hlip (q : E × (E →L[ℝ] E) × ℝ) : LipschitzWith (1 / 2 : ℝ≥0) (u q) := by
    have hdiff : Differentiable ℝ (u q) := (hu_slice q).differentiable (by simp)
    refine lipschitzWith_of_nnNorm_fderiv_le hdiff fun p ↦ ?_
    change ‖fderiv ℝ (u q) p‖ ≤ (1 / 2 : ℝ)
    by_cases hp : p ∈ closedBall c r
    · set v : E := κt q.2.2 • κd q.1
      set M : E →L[ℝ] E := κt q.2.2 • κA q.2.1
      have hu_eq : u q = fun x ↦ ρ x • (v + M (x - c)) := by
        ext x
        simp [u, v, M, smul_add]
      have haff : HasFDerivAt (fun x ↦ v + M (x - c)) M p := by
        have h1 : HasFDerivAt (fun x ↦ x - c) (ContinuousLinearMap.id ℝ E) p :=
          (hasFDerivAt_id p).sub_const c
        have h2 : HasFDerivAt (fun x ↦ M (x - c)) M p := by
          simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using M.hasFDerivAt.comp p h1
        exact h2.const_add v
      have hρd : HasFDerivAt ρ (fderiv ℝ ρ p) p :=
        ((ρ.contDiff (n := 1)).differentiable one_ne_zero p).hasFDerivAt
      have hderiv : HasFDerivAt (u q)
          (ρ p • M + (fderiv ℝ ρ p).smulRight (v + M (p - c))) p := by
        rw [hu_eq]
        exact hρd.smul haff
      rw [hderiv.fderiv]
      have hρ_fderiv : ‖fderiv ℝ ρ p‖ ≤ (L : ℝ) := norm_fderiv_le_of_lipschitz ℝ hL
      have hpc : ‖p - c‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hp
      have hv : ‖v‖ ≤ 2 * Bd := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hκt_bound q.2.2) (hκd_bound q.1) (norm_nonneg _) (by positivity)
      have hM : ‖M‖ ≤ 2 * BA := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hκt_bound q.2.2) (hκA_bound q.2.1) (norm_nonneg _) (by positivity)
      have h1 : ‖(fderiv ℝ ρ p).smulRight (v + M (p - c))‖ ≤
          (L : ℝ) * (2 * Bd + (2 * BA) * r) := by
        rw [ContinuousLinearMap.norm_smulRight_apply]
        have hsum : ‖v + M (p - c)‖ ≤ 2 * Bd + (2 * BA) * r := by
          calc ‖v + M (p - c)‖ ≤ ‖v‖ + ‖M (p - c)‖ := norm_add_le _ _
            _ ≤ ‖v‖ + ‖M‖ * ‖p - c‖ := by gcongr; exact M.le_opNorm (p - c)
            _ ≤ 2 * Bd + (2 * BA) * r := by gcongr
        exact mul_le_mul hρ_fderiv hsum (norm_nonneg _) (by positivity)
      have h2 : ‖ρ p • M‖ ≤ 2 * BA := by
        rw [norm_smul, Real.norm_of_nonneg ρ.nonneg]
        calc ρ p * ‖M‖ ≤ 1 * (2 * BA) :=
              mul_le_mul ρ.le_one hM (norm_nonneg _) zero_le_one
          _ = 2 * BA := one_mul _
      have hterm1 : (L : ℝ) * (2 * Bd) ≤ 1 / 4 := by
        rw [hBd_def]
        have hpos : (0 : ℝ) < 8 * ((L : ℝ) + 1) := by positivity
        rw [show (L : ℝ) * (2 * (1 / (8 * ((L : ℝ) + 1)))) =
            (2 * (L : ℝ)) / (8 * ((L : ℝ) + 1)) by ring, div_le_iff₀ hpos]
        linarith [L.coe_nonneg]
      have hterm2 : ((L : ℝ) * r + 1) * (2 * BA) ≤ 1 / 4 := by
        rw [hBA_def]
        have hpos : (0 : ℝ) < 8 * ((L : ℝ) * r + 2) := by positivity
        rw [show ((L : ℝ) * r + 1) * (2 * (1 / (8 * ((L : ℝ) * r + 2)))) =
            (2 * ((L : ℝ) * r + 1)) / (8 * ((L : ℝ) * r + 2)) by ring, div_le_iff₀ hpos]
        nlinarith [L.coe_nonneg, hr]
      calc ‖ρ p • M + (fderiv ℝ ρ p).smulRight (v + M (p - c))‖
          ≤ ‖ρ p • M‖ + ‖(fderiv ℝ ρ p).smulRight (v + M (p - c))‖ := norm_add_le _ _
        _ ≤ 2 * BA + (L : ℝ) * (2 * Bd + (2 * BA) * r) := add_le_add h2 h1
        _ = (L : ℝ) * (2 * Bd) + ((L : ℝ) * r + 1) * (2 * BA) := by ring
        _ ≤ 1 / 4 + 1 / 4 := add_le_add hterm1 hterm2
        _ = 1 / 2 := by norm_num
    · have hzero : u q =ᶠ[𝓝 p] fun _ ↦ (0 : E) := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hp] with x hx
        have hx' : r ≤ dist x c := by
          have : ¬ dist x c ≤ r := by simpa [mem_closedBall] using hx
          linarith
        simp [u, ρ.zero_of_le_dist hx']
      rw [hzero.fderiv_eq, fderiv_const_apply, norm_zero]
      norm_num
  let τ : (E × (E →L[ℝ] E) × ℝ) → E ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E := fun q ↦
    (hlip q).idAddDiffeomorph (by norm_num : (1 / 2 : ℝ≥0) < 1) (hu_slice q) (by simp)
  have hτ_apply (q : E × (E →L[ℝ] E) × ℝ) (p : E) : τ q p = p + u q p :=
    congrFun (LipschitzWith.coe_idAddDiffeomorph (hlip q) (by norm_num : (1 / 2 : ℝ≥0) < 1)
      (hu_slice q) (by simp)) p
  have hτ_contDiff : ContDiff ℝ ∞ (fun z : (E × (E →L[ℝ] E) × ℝ) × E ↦ τ z.1 z.2) := by
    have heq : (fun z : (E × (E →L[ℝ] E) × ℝ) × E ↦ τ z.1 z.2) = fun z ↦ z.2 + u z.1 z.2 :=
      funext fun z ↦ hτ_apply z.1 z.2
    rw [heq]
    exact contDiff_snd.add hu_contDiff
  have hτ_contMDiff :
      ContMDiff (𝓘(ℝ, E × (E →L[ℝ] E) × ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
        (fun z : (E × (E →L[ℝ] E) × ℝ) × E ↦ τ z.1 z.2) := by
    have h := contMDiff_iff_contDiff.2 hτ_contDiff
    rwa [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h
  have hτ_symm_contDiff : ContDiff ℝ ∞ (fun z : (E × (E →L[ℝ] E) × ℝ) × E ↦ (τ z.1).symm z.2) := by
    have h := Diffeomorph.contMDiff_symm_family (f := τ) hτ_contMDiff (by simp)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact contMDiff_iff_contDiff.1 h
  refine ⟨Bd / 2, BA / 2, by positivity, by positivity, τ, hτ_contDiff, hτ_symm_contDiff,
    fun q p hp ↦ ?_, fun d A ↦ ?_, fun t ↦ ?_, fun d A hd hA ↦ ?_⟩
  · have hp' : r ≤ dist p c := by
      have : ¬ dist p c ≤ r := by simpa [mem_closedBall] using hp
      linarith
    simp [hτ_apply, u, ρ.zero_of_le_dist hp']
  · ext p
    simp [hτ_apply, u, hκt_zero]
  · ext p
    simp [hτ_apply, u, κd, κA]
  · have hκd_eq : κd d = d := by
      have hmem : d ∈ closedBall (0 : E) (Bd / 2) := mem_closedBall_zero_iff.2 hd.le
      simp [κd, χd.one_of_mem_closedBall hmem]
    have hκA_eq : κA A = A := by
      have hmem : A ∈ closedBall (0 : E →L[ℝ] E) (BA / 2) := mem_closedBall_zero_iff.2 hA.le
      simp [κA, χA.one_of_mem_closedBall hmem]
    have hloc : (τ (d, A, 1) : E → E) =ᶠ[𝓝 c] fun p ↦ p + (d + A (p - c)) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (by positivity : 0 < r / 2))] with p hp
      have hp' : p ∈ closedBall c (r / 2) := ball_subset_closedBall hp
      simp [hτ_apply, u, ρ.one_of_mem_closedBall hp', hκt_one, hκd_eq, hκA_eq]
    refine ⟨?_, ?_⟩
    · have h0 := hloc.self_of_nhds
      simpa using h0
    · have haff : HasFDerivAt (fun p ↦ p + (d + A (p - c)))
          (ContinuousLinearMap.id ℝ E + A) c := by
        have h1 : HasFDerivAt (fun p ↦ A (p - c)) A c := by
          simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using
            A.hasFDerivAt.comp c ((hasFDerivAt_id c).sub_const c)
        exact (hasFDerivAt_id c).add (h1.const_add d)
      exact haff.congr_of_eventuallyEq hloc

end EuclideanOneJet

section SingleFrameMotion

variable {K N : Type*} [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) K}
  [IsManifold I ∞ N] [T2Space N]

local notation "E₃" => EuclideanSpace ℝ (Fin 3)

/-- The manifold derivative of `chartExtend` at its chart centre `y` reads as the inverse of the
canonical tangent trivialization at `y` composed with the model-space Fréchet derivative. -/
private theorem mfderiv_chartExtend_at_center
    {y : N} (hy : I.IsInteriorPoint y) {K₀ : Set E₃} (hK₀ : IsCompact K₀)
    (hK₀t : K₀ ⊆ interior (extChartAt I y).target)
    (φ : E₃ ≃ₘ⟮𝓘(ℝ, E₃), 𝓘(ℝ, E₃)⟯ E₃) (hφ : ∀ p ∉ K₀, φ p = p)
    (hφy : φ (extChartAt I y y) ∈ interior (extChartAt I y).target) (v : TangentSpace I y) :
    let Φ := φ.chartExtend y hK₀ hK₀t hφ
    (mfderiv I I Φ y v : E₃) =
      ((trivializationAt E₃ (TangentSpace I (M := N)) y).symmL ℝ (Φ y)
        (fderiv ℝ φ (extChartAt I y y) v) : E₃) := by
  intro Φ
  set e := extChartAt I y with he
  set z := Φ y with hz_def
  have hz_eq : z = e.symm (φ (e y)) := by
    change φ.chartExtend y hK₀ hK₀t hφ y = e.symm (φ (e y))
    rw [Diffeomorph.coe_chartExtend, chartExtend_of_mem (mem_extChartAt_source y)]
  have hz_src : z ∈ e.source := by
    rw [hz_eq]
    exact e.map_target (interior_subset hφy)
  have hze : e z = φ (e y) := by
    rw [hz_eq, e.right_inv (interior_subset hφy)]
  have hdiff : MDifferentiableAt I I Φ y := Φ.contMDiff.mdifferentiable (by simp) y
  rw [hdiff.mfderiv]
  -- On a neighbourhood of `e y`, `extChartAt I z ∘ Φ ∘ e.symm = (extChartAt I z ∘ e.symm) ∘ φ`.
  have hcomp_eq : writtenInExtChartAt I I y Φ =ᶠ[𝓝 (e y)]
      (extChartAt I z ∘ e.symm) ∘ φ := by
    have hmem1 : interior e.target ∈ 𝓝 (e y) :=
      isOpen_interior.mem_nhds ((I.isInteriorPoint_iff).1 hy)
    filter_upwards [hmem1] with p hp
    have hpt : p ∈ e.target := interior_subset hp
    simp only [writtenInExtChartAt, Function.comp_apply, Φ, he, hz_def,
      Diffeomorph.chartExtend_extChartAt_symm hpt]
  have hrange_nhds : range I ∈ 𝓝 (e y) := by
    have hsub : interior e.target ⊆ range I :=
      interior_subset.trans (extChartAt_target_subset_range y)
    exact Filter.mem_of_superset (isOpen_interior.mem_nhds ((I.isInteriorPoint_iff).1 hy)) hsub
  have hrange_nhds' : range I ∈ 𝓝 (e z) := by
    have hsub : interior e.target ⊆ range I :=
      interior_subset.trans (extChartAt_target_subset_range y)
    rw [hze]
    exact Filter.mem_of_superset (isOpen_interior.mem_nhds hφy) hsub
  have hφ_diff : DifferentiableAt ℝ φ (e y) :=
    (contMDiff_iff_contDiff.1 φ.contMDiff).differentiable (by simp) (e y)
  have hcc_diff : DifferentiableWithinAt ℝ (extChartAt I z ∘ e.symm) (range I) (φ (e y)) := by
    rw [← hze]
    have hsymm : ContMDiffWithinAt 𝓘(ℝ, E₃) I ∞ e.symm e.target (e z) :=
      contMDiffOn_extChartAt_symm (I := I) y (e z) (e.map_source hz_src)
    have hchart : ContMDiffAt I 𝓘(ℝ, E₃) ∞ (extChartAt I z) (e.symm (e z)) := by
      rw [e.left_inv hz_src]
      exact contMDiffAt_extChartAt' (I := I) (x := z) (mem_chart_source K z)
    have hcm : ContMDiffWithinAt 𝓘(ℝ, E₃) 𝓘(ℝ, E₃) ∞ (extChartAt I z ∘ e.symm) e.target (e z) :=
      hchart.comp_contMDiffWithinAt (e z) hsymm
    have hmd : MDifferentiableWithinAt 𝓘(ℝ, E₃) 𝓘(ℝ, E₃) (extChartAt I z ∘ e.symm) e.target (e z) :=
      hcm.mdifferentiableWithinAt (by simp)
    have hd : DifferentiableWithinAt ℝ (extChartAt I z ∘ e.symm) e.target (e z) :=
      (mdifferentiableWithinAt_iff_differentiableWithinAt.1 hmd)
    have he_nhds : e.target ∈ 𝓝 (e z) :=
      Filter.mem_of_superset (isOpen_interior.mem_nhds (by rwa [hze])) interior_subset
    exact (hd.differentiableAt he_nhds).differentiableWithinAt
  have hcc_diffAt : DifferentiableAt ℝ (extChartAt I z ∘ e.symm) (φ (e y)) := by
    rw [← hze] at hcc_diff ⊢
    exact hcc_diff.differentiableAt hrange_nhds'
  have hderiv_comp :
      fderivWithin ℝ (writtenInExtChartAt I I y Φ) (range I) (e y) =
        (fderivWithin ℝ (extChartAt I z ∘ e.symm) (range I) (e z)).comp
          (fderiv ℝ φ (e y)) := by
    rw [fderivWithin_of_mem_nhds hrange_nhds, hcomp_eq.fderiv_eq,
      fderiv_comp (e y) hcc_diffAt hφ_diff, ← hze, fderivWithin_of_mem_nhds hrange_nhds']
  have hz_chart : z ∈ (chartAt K y).source := by
    have : z ∈ (extChartAt I y).source := hz_src
    rwa [extChartAt_source] at this
  let v' : E₃ := v
  have h1 : fderivWithin ℝ (writtenInExtChartAt I I y Φ) (range I) (e y) v' =
      fderivWithin ℝ (extChartAt I z ∘ e.symm) (range I) (e z) (fderiv ℝ φ (e y) v') := by
    rw [hderiv_comp, ContinuousLinearMap.comp_apply]
  have h2 : ((trivializationAt E₃ (TangentSpace I (M := N)) y).symmL ℝ z
      (fderiv ℝ φ (e y) v') : E₃) =
      fderivWithin ℝ (extChartAt I z ∘ e.symm) (range I) (e z) (fderiv ℝ φ (e y) v') := by
    rw [TangentBundle.symmL_trivializationAt_eq_core hz_chart, tangentBundleCore_coordChange_achart]
    rfl
  exact h1.trans h2.symm

/-- Single-point supported local isotopy section for frames near `f₀` inside an open interior
neighbourhood `V`. -/
theorem exists_singleFrameMotion
    {V : Set N} (hV : IsOpen V) (hVint : V ⊆ I.interior N)
    (f₀ : FrameBundle ℝ 3 E₃ (TangentSpace I (M := N))) (hf₀ : f₀.proj ∈ V) :
    ∃ (W : TopologicalSpace.Opens (FrameBundle ℝ 3 E₃ (TangentSpace I (M := N))))
      (hf₀W : f₀ ∈ W) (K₀ : Set N)
      (Ψ : W → unitInterval → N ≃ₘ⟮I, I⟯ N),
      IsCompact K₀ ∧ K₀ ⊆ V ∧
      Continuous (fun p : W × unitInterval ↦ (Ψ p.1 p.2).toContMDiffMap) ∧
      Continuous (fun p : W × unitInterval ↦ (Ψ p.1 p.2).symm.toContMDiffMap) ∧
      (∀ f y, Ψ f 0 y = y) ∧
      (∀ t y, Ψ ⟨f₀, hf₀W⟩ t y = y) ∧
      (∀ f t, ∀ y ∉ K₀, Ψ f t y = y) ∧
      (∀ f : W, ∃ h : Ψ f 1 f₀.proj = f.val.proj,
        ∀ v, (h ▸ mfderiv I I (Ψ f 1) f₀.proj (f₀.frameEquiv v)) = f.val.frameEquiv v) := by
  set y₀ := f₀.proj
  set e := extChartAt I y₀ with he
  have hy₀int : I.IsInteriorPoint y₀ := hVint hf₀
  -- Choose a closed ball `K_E = closedBall (e y₀) (r / 2)` inside
  -- `interior e.target ∩ e.symm ⁻¹' V`.
  have hVy : interior e.target ∩ e.symm ⁻¹' V ∈ 𝓝 (e y₀) :=
    Filter.inter_mem
      (isOpen_interior.mem_nhds ((I.isInteriorPoint_iff).1 hy₀int))
      ((continuousAt_extChartAt_symm y₀).preimage_mem_nhds
        (by rw [extChartAt_to_inv]; exact hV.mem_nhds hf₀))
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.1 hVy
  set K_E : Set E₃ := closedBall (e y₀) (r / 2)
  have hKr : K_E ⊆ ball (e y₀) r := closedBall_subset_ball (by linarith)
  have hKc : IsCompact K_E := isCompact_closedBall _ _
  have hKt : K_E ⊆ interior e.target := fun p hp ↦ (hrV (hKr hp)).1
  have hKV : e.symm '' K_E ⊆ V := image_subset_iff.2 fun p hp ↦ (hrV (hKr hp)).2
  have hK0_compact : IsCompact (e.symm '' K_E) :=
    isCompact_extChartAt_symm_image_closedBall fun p hp ↦ interior_subset (hKt hp)
  -- Build the Euclidean 1-jet family supported in `K_E`.
  obtain ⟨δd, δA, hδd, hδA, τ, hτ_cd, hτ_symm_cd, hτK, hτ0, hτref, hτjet⟩ :=
    exists_diffeomorph_family_apply_and_fderiv (e y₀) (by positivity : 0 < r / 2)
  let P := E₃ × (E₃ →L[ℝ] E₃) × ℝ
  let S : P → N ≃ₘ⟮I, I⟯ N := fun q ↦ (τ q).chartExtend y₀ hKc hKt (hτK q)
  have hS_contMDiff : ContMDiff (𝓘(ℝ, P).prod I) I ∞ (fun z : P × N ↦ S z.1 z.2) := by
    have h := contMDiff_iff_contDiff.2 hτ_cd
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h
    exact Diffeomorph.contMDiff_chartExtend h hτK
  have hS_symm_contMDiff : ContMDiff (𝓘(ℝ, P).prod I) I ∞ (fun z : P × N ↦ (S z.1).symm z.2) := by
    have h := contMDiff_iff_contDiff.2 hτ_symm_cd
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h
    have hτK_symm (q : P) : ∀ p ∉ K_E, (τ q).symm p = p := fun p hp ↦
      (congrArg (τ q).symm (hτK q p hp)).symm.trans ((τ q).symm_apply_apply p)
    exact (Diffeomorph.contMDiff_chartExtend (τ := fun q ↦ (τ q).symm) (hK := hKc) (hKt := hKt)
      h hτK_symm).congr fun z ↦ by
        simp [S, Diffeomorph.chartExtend_symm]
  have hS_cont : Continuous (fun q : P ↦ (S q).toContMDiffMap) :=
    hS_contMDiff.continuous_manifoldWeakWhitney
  have hS_symm_cont : Continuous (fun q : P ↦ (S q).symm.toContMDiffMap) :=
    hS_symm_contMDiff.continuous_manifoldWeakWhitney
  -- Read frames over `e.source` in the canonical tangent trivialization at `y₀`.
  let triv := trivializationAt E₃ (TangentSpace I (M := N)) y₀
  let eH := (Trivial.trivialization N (Fin 3 → ℝ)).continuousLinearMap (RingHom.id ℝ) triv
  have hbase_eq : triv.baseSet = e.source := by
    change (chartAt K y₀).source = (extChartAt I y₀).source
    exact (extChartAt_source I y₀).symm
  let L₀ : (Fin 3 → ℝ) ≃L[ℝ] E₃ := f₀.frameEquiv
  let readFrame : FrameBundle ℝ 3 E₃ (TangentSpace I (M := N)) → ((Fin 3 → ℝ) →L[ℝ] E₃) :=
    fun f ↦ (eH f.val).2
  have hread_eq (f : FrameBundle ℝ 3 E₃ (TangentSpace I (M := N))) :
      readFrame f = triv.continuousLinearMapAt ℝ f.proj ∘L f.val.snd := by
    simp [readFrame, eH, Trivialization.continuousLinearMap_apply, Trivial.symmL_trivialization]
  have hread_contOn : ContinuousOn readFrame (FrameBundle.proj ⁻¹' triv.baseSet) :=
    continuous_snd.comp_continuousOn
      ((Trivialization.continuousOn eH).comp continuous_subtypeVal.continuousOn
        triv.mapsTo_coe_source_continuousLinearMap)
  have hread_f₀ : readFrame f₀ = (L₀ : (Fin 3 → ℝ) →L[ℝ] E₃) := by
    rw [hread_eq]
    refine ContinuousLinearMap.ext fun w ↦ ?_
    simp only [L₀, triv, y₀, ContinuousLinearMap.comp_apply]
    exact (TauCeti.Manifold.continuousLinearMapAt_trivializationAt_self f₀.proj
      (f₀.val.snd w)).trans (FrameBundle.frameEquiv_apply f₀ w).symm
  let dMap : FrameBundle ℝ 3 E₃ (TangentSpace I (M := N)) → E₃ := fun f ↦ e f.proj - e y₀
  let AMap : FrameBundle ℝ 3 E₃ (TangentSpace I (M := N)) → (E₃ →L[ℝ] E₃) :=
    fun f ↦ readFrame f ∘L (L₀.symm : E₃ →L[ℝ] (Fin 3 → ℝ)) - ContinuousLinearMap.id ℝ E₃
  -- Shrink `δd` so `e f.proj` stays inside `ball (e y₀) (r / 2)` (hence `interior e.target`).
  set δ := min δd (r / 2) with hδ_def
  have hδ : 0 < δ := lt_min hδd (by positivity)
  have hd_contOn : ContinuousOn dMap (FrameBundle.proj ⁻¹' e.source) :=
    ((continuousOn_extChartAt y₀).comp FrameBundle.continuous_proj.continuousOn (fun _ h ↦ h)).sub
      continuousOn_const
  have hA_contOn : ContinuousOn AMap (FrameBundle.proj ⁻¹' e.source) := by
    rw [← hbase_eq]
    have hcomp : Continuous (fun T : (Fin 3 → ℝ) →L[ℝ] E₃ ↦
        T ∘L (L₀.symm : E₃ →L[ℝ] (Fin 3 → ℝ))) :=
      (ContinuousLinearMap.compL ℝ E₃ (Fin 3 → ℝ) E₃).flip
        (L₀.symm : E₃ →L[ℝ] (Fin 3 → ℝ)) |>.continuous
    exact (hcomp.comp_continuousOn hread_contOn).sub continuousOn_const
  -- Open neighbourhood `W` of `f₀` in the frame bundle where `‖dMap f‖ < δ` and `‖AMap f‖ < δA`.
  have hopen_src : IsOpen (FrameBundle.proj ⁻¹' e.source :
      Set (FrameBundle ℝ 3 E₃ (TangentSpace I (M := N)))) :=
    (isOpen_extChartAt_source y₀).preimage FrameBundle.continuous_proj
  have hopen_W : IsOpen
      ((FrameBundle.proj ⁻¹' e.source) ∩
        (dMap ⁻¹' ball 0 δ ∩ AMap ⁻¹' ball 0 δA)) := by
    have h1 : IsOpen ((FrameBundle.proj ⁻¹' e.source) ∩ dMap ⁻¹' ball 0 δ) :=
      hd_contOn.isOpen_inter_preimage hopen_src isOpen_ball
    have h2 : IsOpen ((FrameBundle.proj ⁻¹' e.source) ∩ AMap ⁻¹' ball 0 δA) :=
      hA_contOn.isOpen_inter_preimage hopen_src isOpen_ball
    have heq : (FrameBundle.proj ⁻¹' e.source) ∩ (dMap ⁻¹' ball 0 δ ∩ AMap ⁻¹' ball 0 δA) =
        ((FrameBundle.proj ⁻¹' e.source) ∩ dMap ⁻¹' ball 0 δ) ∩
          ((FrameBundle.proj ⁻¹' e.source) ∩ AMap ⁻¹' ball 0 δA) := by
      ext x
      simp only [mem_inter_iff, mem_preimage]
      tauto
    rw [heq]
    exact h1.inter h2
  let W : TopologicalSpace.Opens (FrameBundle ℝ 3 E₃ (TangentSpace I (M := N))) :=
    ⟨_, hopen_W⟩
  have hf₀W : f₀ ∈ W := by
    refine ⟨mem_extChartAt_source y₀, ?_, ?_⟩
    · simp [dMap, y₀, mem_ball, hδ]
    · simp [AMap, hread_f₀, mem_ball, hδA]
  let param : W × unitInterval → P := fun p ↦ (dMap p.1.val, AMap p.1.val, (p.2 : ℝ))
  have hparam_cont : Continuous param := by
    have hdW : Continuous (fun f : W ↦ dMap f.val) :=
      hd_contOn.comp_continuous continuous_subtypeVal (fun f ↦ f.property.1)
    have hAW : Continuous (fun f : W ↦ AMap f.val) :=
      hA_contOn.comp_continuous continuous_subtypeVal (fun f ↦ f.property.1)
    exact (hdW.comp continuous_fst).prodMk
      ((hAW.comp continuous_fst).prodMk (continuous_subtypeVal.comp continuous_snd))
  let Ψ : W → unitInterval → N ≃ₘ⟮I, I⟯ N := fun f t ↦ S (param (f, t))
  refine ⟨W, hf₀W, e.symm '' K_E, Ψ, hK0_compact, hKV,
    hS_cont.comp hparam_cont, hS_symm_cont.comp hparam_cont,
    fun f y ↦ ?_, fun t y ↦ ?_, fun f t y hy ↦ ?_, fun f ↦ ?_⟩
  · change S (dMap f.val, AMap f.val, (0 : ℝ)) y = y
    simp [S, hτ0, chartExtend_id]
  · change S (dMap f₀, AMap f₀, (t : ℝ)) y = y
    have hd0 : dMap f₀ = 0 := by simp [dMap, y₀]
    have hA0 : AMap f₀ = 0 := by simp [AMap, hread_f₀]
    simp [S, hd0, hA0, hτref, chartExtend_id]
  · exact Diffeomorph.chartExtend_eq_self hy
  · have hd_lt : ‖dMap f.val‖ < δd :=
      (by simpa [mem_ball, dist_zero_right] using f.property.2.1 : ‖dMap f.val‖ < δ).trans_le
        (min_le_left _ _)
    have hd_r : ‖dMap f.val‖ < r / 2 :=
      (by simpa [mem_ball, dist_zero_right] using f.property.2.1 : ‖dMap f.val‖ < δ).trans_le
        (min_le_right _ _)
    have hA_lt : ‖AMap f.val‖ < δA := by
      simpa [mem_ball, dist_zero_right] using f.property.2.2
    obtain ⟨hval_E, hderiv_E⟩ := hτjet (dMap f.val) (AMap f.val) hd_lt hA_lt
    have hval_eq : τ (dMap f.val, AMap f.val, 1) (e y₀) = e f.val.proj := by
      rw [hval_E]
      simp [dMap]
    have hproj : Ψ f 1 y₀ = f.val.proj := by
      change (τ (dMap f.val, AMap f.val, 1)).chartExtend y₀ hKc hKt (hτK _) y₀ = f.val.proj
      rw [Diffeomorph.coe_chartExtend, chartExtend_of_mem (mem_extChartAt_source y₀), hval_eq,
        e.left_inv f.property.1]
    refine ⟨hproj, fun v ↦ ?_⟩
    have hφy_int : τ (dMap f.val, AMap f.val, 1) (e y₀) ∈ interior e.target := by
      rw [hval_E]
      exact hKt (by simpa [K_E, mem_closedBall, dist_eq_norm] using hd_r.le)
    have hmf := mfderiv_chartExtend_at_center hy₀int hKc hKt
      (τ (dMap f.val, AMap f.val, 1)) (hτK _) hφy_int (f₀.frameEquiv v)
    have hcast : ∀ {z : N} (h : z = f.val.proj) (u : TangentSpace I z),
        (u : E₃) = (f.val.frameEquiv v : E₃) → (h ▸ u) = f.val.frameEquiv v := by
      rintro _ rfl u hu
      exact hu
    apply hcast hproj
    change (mfderiv I I ((τ (dMap f.val, AMap f.val, 1)).chartExtend y₀ hKc hKt (hτK _)) y₀
        (f₀.frameEquiv v) : E₃) = (f.val.frameEquiv v : E₃)
    rw [hmf, ← he, hderiv_E.fderiv]
    have hstep1 : (ContinuousLinearMap.id ℝ E₃ + AMap f.val) (f₀.frameEquiv v) =
        triv.continuousLinearMapAt ℝ f.val.proj (f.val.frameEquiv v) := by
      have h1 : (ContinuousLinearMap.id ℝ E₃ + AMap f.val) (f₀.frameEquiv v) =
          readFrame f.val (L₀.symm (L₀ v)) := by
        let w : E₃ := f₀.frameEquiv v
        change w + (readFrame f.val (L₀.symm w) - w) = readFrame f.val (L₀.symm w)
        rw [add_sub_cancel]
      rw [h1, L₀.symm_apply_apply, hread_eq]
      simp
    rw [hstep1]
    have hbase : f.val.proj ∈ triv.baseSet := by rw [hbase_eq]; exact f.property.1
    have hproj' : ((τ (dMap f.val, AMap f.val, 1)).chartExtend y₀ hKc hKt (hτK _)) y₀ =
        f.val.proj := hproj
    rw [hproj']
    exact triv.symmL_continuousLinearMapAt (R := ℝ) hbase (f.val.frameEquiv v)

end SingleFrameMotion

section DisjointAssembly

variable {K N : Type*} [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) K}
  [IsManifold I ∞ N] [T2Space N]

local notation "E₃" => EuclideanSpace ℝ (Fin 3)

/-- Separate finitely many distinct points of an open set `U` in a Hausdorff space by pairwise
disjoint open neighbourhoods contained in `U`. -/
private theorem exists_pairwise_disjoint_open_nhds {m : ℕ} {p : Fin m → N}
    (hp : Function.Injective p) {U : Set N} (hUo : IsOpen U) (hpU : ∀ i, p i ∈ U) :
    ∃ V : Fin m → Set N,
      (∀ i, IsOpen (V i)) ∧ (∀ i, p i ∈ V i) ∧ (∀ i, V i ⊆ U) ∧
      Pairwise (fun i j ↦ Disjoint (V i) (V j)) := by
  have hsep (i j : Fin m) (hij : i ≠ j) :
      ∃ A B : Set N, IsOpen A ∧ IsOpen B ∧ p i ∈ A ∧ p j ∈ B ∧ Disjoint A B :=
    t2_separation (hp.ne hij)
  let V (i : Fin m) : Set N :=
    U ∩ (⋂ (j : Fin m) (hij : i ≠ j), (hsep i j hij).choose) ∩
      (⋂ (j : Fin m) (hji : j ≠ i), (hsep j i hji).choose_spec.choose)
  refine ⟨V, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · refine (hUo.inter (isOpen_iInter_of_finite fun j ↦
        isOpen_iInter_of_finite fun hij ↦ (hsep i j hij).choose_spec.choose_spec.1)).inter
      (isOpen_iInter_of_finite fun j ↦
        isOpen_iInter_of_finite fun hji ↦ (hsep j i hji).choose_spec.choose_spec.2.1)
  · refine ⟨⟨hpU i, mem_iInter.2 fun j ↦ mem_iInter.2 fun hij ↦
        (hsep i j hij).choose_spec.choose_spec.2.2.1⟩,
      mem_iInter.2 fun j ↦ mem_iInter.2 fun hji ↦
        (hsep j i hji).choose_spec.choose_spec.2.2.2.1⟩
  · exact fun x hx ↦ hx.1.1
  · refine Set.disjoint_left.2 fun x hxi hxj ↦ ?_
    have h1 : x ∈ (hsep i j hij).choose := mem_iInter.1 (mem_iInter.1 hxi.1.2 j) hij
    have h2 : x ∈ (hsep i j hij).choose_spec.choose := mem_iInter.1 (mem_iInter.1 hxj.2 i) hij
    exact Set.disjoint_left.1 (hsep i j hij).choose_spec.choose_spec.2.2.2.2 h1 h2

/-- Compose a finite family of diffeomorphisms of `N` indexed by `Fin m`. -/
private def composeFin {m : ℕ} (f : Fin m → N ≃ₘ⟮I, I⟯ N) : N ≃ₘ⟮I, I⟯ N :=
  match m with
  | 0 => Diffeomorph.refl I N ∞
  | _ + 1 => (f 0).trans (composeFin (fun i ↦ f i.succ))

omit [IsManifold I ∞ N] [T2Space N] in
private theorem composeFin_apply_of_all_id {m : ℕ} (f : Fin m → N ≃ₘ⟮I, I⟯ N) (y : N)
    (h : ∀ i, f i y = y) : composeFin f y = y := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [composeFin, Diffeomorph.coe_trans, Function.comp_apply, h 0]
    exact ih (fun i ↦ f i.succ) (fun i ↦ h i.succ)

omit [IsManifold I ∞ N] [T2Space N] in
private theorem composeFin_eq_on_slice {m : ℕ} (f : Fin m → N ≃ₘ⟮I, I⟯ N)
    (V : Fin m → Set N) (hdisj : Pairwise (fun i j ↦ Disjoint (V i) (V j)))
    (hsupp : ∀ i, ∀ y ∉ V i, f i y = y) (i : Fin m) {y : N} (hy : y ∈ V i) :
    composeFin f y = f i y := by
  induction m with
  | zero => exact i.elim0
  | succ k ih =>
    revert hy
    refine Fin.cases ?_ ?_ i
    · intro hy
      simp only [composeFin, Diffeomorph.coe_trans, Function.comp_apply]
      have hfy : f 0 y ∈ V 0 := by
        by_contra hnot
        have heq : f 0 (f 0 y) = f 0 y := hsupp 0 (f 0 y) hnot
        have hfix : f 0 y = y := (f 0).injective heq
        exact hnot (hfix.symm ▸ hy)
      exact composeFin_apply_of_all_id _ _ fun j ↦
        hsupp j.succ (f 0 y) (Set.disjoint_left.1 (hdisj (Fin.succ_ne_zero j).symm) hfy)
    · intro j hy
      simp only [composeFin, Diffeomorph.coe_trans, Function.comp_apply]
      have hy0 : y ∉ V 0 := Set.disjoint_left.1 (hdisj (Fin.succ_ne_zero j)) hy
      rw [hsupp 0 y hy0]
      exact ih (fun r ↦ f r.succ) (fun r ↦ V r.succ)
        (fun a b hab ↦ hdisj ((Fin.succ_injective k).ne hab))
        (fun r ↦ hsupp r.succ) j hy

omit [T2Space N] in
private theorem continuous_composeFin {X : Type*} [TopologicalSpace X] {m : ℕ}
    (f : Fin m → X → N ≃ₘ⟮I, I⟯ N)
    (hf : ∀ i, Continuous (fun x : X ↦ (f i x).toContMDiffMap)) :
    Continuous (fun x : X ↦ (composeFin (fun i ↦ f i x)).toContMDiffMap) := by
  induction m with
  | zero =>
    simp only [composeFin]
    exact continuous_const
  | succ k ih =>
    have hrest := ih (fun i ↦ f i.succ) (fun i ↦ hf i.succ)
    have hcomp : Continuous (fun p : C^∞⟮I, N; I, N⟯ × C^∞⟮I, N; I, N⟯ ↦ p.1.comp p.2) :=
      ContMDiffMap.continuous_comp_manifoldWeakWhitney
    exact hcomp.comp (hrest.prodMk (hf 0))

omit [T2Space N] in
private theorem continuous_composeFin_symm {X : Type*} [TopologicalSpace X] {m : ℕ}
    (f : Fin m → X → N ≃ₘ⟮I, I⟯ N)
    (hf : ∀ i, Continuous (fun x : X ↦ (f i x).symm.toContMDiffMap)) :
    Continuous (fun x : X ↦ (composeFin (fun i ↦ f i x)).symm.toContMDiffMap) := by
  induction m with
  | zero =>
    simp only [composeFin]
    exact continuous_const
  | succ k ih =>
    have hrest := ih (fun i ↦ f i.succ) (fun i ↦ hf i.succ)
    have hcomp : Continuous (fun p : C^∞⟮I, N; I, N⟯ × C^∞⟮I, N; I, N⟯ ↦ p.1.comp p.2) :=
      ContMDiffMap.continuous_comp_manifoldWeakWhitney
    exact hcomp.comp ((hf 0).prodMk hrest)

omit [IsManifold I ∞ N] [T2Space N] in
private theorem eq_rec_mfderiv_of_eventuallyEq {f g : N → N} {x y : N}
    (hfg : f =ᶠ[𝓝 x] g) (hg : g x = y) (v : TangentSpace I x) :
    ((hfg.self_of_nhds.trans hg) ▸ mfderiv I I f x v) = (hg ▸ mfderiv I I g x v) := by
  have h : ∀ {z₁ z₂ : N} (h₁ : z₁ = z₂) (h₂ : z₂ = y)
      (u₁ : TangentSpace I z₁) (u₂ : TangentSpace I z₂),
      (u₁ : E₃) = (u₂ : E₃) → ((h₁.trans h₂) ▸ u₁) = (h₂ ▸ u₂) := by
    rintro _ _ rfl rfl u₁ u₂ hu
    exact hu
  have hmf : (mfderiv I I f x v : E₃) = (mfderiv I I g x v : E₃) :=
    congrArg (fun L ↦ (L v : E₃)) (hfg.mfderiv_eq (I := I) (I' := I))
  exact h hfg.self_of_nhds hg _ _ hmf

/-- Supported local isotopy sections for any finite number `m` of oriented linear frames in an open
interior region `U ⊆ I.interior N`. -/
theorem hasSupportedLinearSections_of_subset_interior
    {m : ℕ} {U : TopologicalSpace.Opens N} (hU : (U : Set N) ⊆ I.interior N)
    {coordinates : _root_.Orientation ℝ (Fin 3 → ℝ) (Fin 3)}
    {ambient : TauCeti.Manifold.Orientation I N (Fin 3)} :
    ExoticS4.Annular.HasSupportedLinearSections m U coordinates ambient := by
  intro b
  obtain ⟨V, hVo, hpV, hVU, hVdisj⟩ :=
    exists_pairwise_disjoint_open_nhds b.property.2 U.isOpen (fun i ↦ (b.property.1 i).1)
  have hsingle (i : Fin m) :=
    exists_singleFrameMotion (I := I) (hVo i) ((hVU i).trans hU) (b.val i) (hpV i)
  let Wi (i : Fin m) := (hsingle i).choose
  have hbi (i : Fin m) : b.val i ∈ Wi i := (hsingle i).choose_spec.choose
  let Ki (i : Fin m) := (hsingle i).choose_spec.choose_spec.choose
  let Ψi (i : Fin m) := (hsingle i).choose_spec.choose_spec.choose_spec.choose
  have hspec (i : Fin m) := (hsingle i).choose_spec.choose_spec.choose_spec.choose_spec
  -- Build the common open neighbourhood `W` of `b` in `LinearInputConfiguration`.
  have hopen_W : IsOpen
      {b' : ExoticS4.Annular.LinearInputConfiguration m U coordinates ambient |
        ∀ i : Fin m, b'.val i ∈ Wi i} := by
    have heq :
        {b' : ExoticS4.Annular.LinearInputConfiguration m U coordinates ambient |
          ∀ i : Fin m, b'.val i ∈ Wi i} =
        ⋂ i : Fin m, (fun b' : ExoticS4.Annular.LinearInputConfiguration m U coordinates ambient ↦
          b'.val i) ⁻¹' (Wi i : Set _) := by
      ext b'; simp
    rw [heq]
    exact isOpen_iInter_of_finite fun i ↦
      (Wi i).isOpen.preimage ((continuous_apply i).comp continuous_subtypeVal)
  let W : TopologicalSpace.Opens
      (ExoticS4.Annular.LinearInputConfiguration m U coordinates ambient) :=
    ⟨_, hopen_W⟩
  have hbW : b ∈ W := hbi
  let L : Set N := ⋃ i : Fin m, Ki i
  have hL_compact : IsCompact L := isCompact_iUnion fun i ↦ (hspec i).1
  have hLU : L ⊆ (U : Set N) := iUnion_subset fun i ↦ (hspec i).2.1.trans (hVU i)
  let factor (i : Fin m) : W × unitInterval → N ≃ₘ⟮I, I⟯ N :=
    fun p ↦ Ψi i ⟨p.1.val.val i, p.1.property i⟩ p.2
  have hcoord_cont (i : Fin m) : Continuous (fun p : W × unitInterval ↦
      (⟨p.1.val.val i, p.1.property i⟩, p.2) : W × unitInterval → Wi i × unitInterval) := by
    have h1 : Continuous (fun p : W × unitInterval ↦
        (⟨p.1.val.val i, p.1.property i⟩ : Wi i)) :=
      (((continuous_apply i).comp continuous_subtypeVal).comp
        (continuous_subtypeVal.comp continuous_fst)).subtype_mk _
    exact h1.prodMk continuous_snd
  have hfactor_cont (i : Fin m) :
      Continuous (fun p : W × unitInterval ↦ (factor i p).toContMDiffMap) :=
    (hspec i).2.2.1.comp (hcoord_cont i)
  have hfactor_symm_cont (i : Fin m) :
      Continuous (fun p : W × unitInterval ↦ (factor i p).symm.toContMDiffMap) :=
    (hspec i).2.2.2.1.comp (hcoord_cont i)
  let Φ : W → unitInterval → N ≃ₘ⟮I, I⟯ N :=
    fun b' t ↦ composeFin (fun i ↦ factor i (b', t))
  refine ⟨W, hbW, L, Φ, hL_compact, hLU,
    continuous_composeFin factor hfactor_cont,
    continuous_composeFin_symm factor hfactor_symm_cont,
    fun b' y ↦ ?_, fun t y ↦ ?_, fun b' t y hy ↦ ?_, fun b' i ↦ ?_⟩
  · exact composeFin_apply_of_all_id _ y fun i ↦ (hspec i).2.2.2.2.1 _ y
  · exact composeFin_apply_of_all_id _ y fun i ↦ (hspec i).2.2.2.2.2.1 t y
  · exact composeFin_apply_of_all_id _ y fun i ↦
      (hspec i).2.2.2.2.2.2.1 _ t y (fun h ↦ hy (mem_iUnion.2 ⟨i, h⟩))
  · have hagree : (Φ b' 1 : N → N) =ᶠ[𝓝 (b.val i).proj]
        (Ψi i ⟨b'.val.val i, b'.property i⟩ 1 : N → N) := by
      filter_upwards [(hVo i).mem_nhds (hpV i)] with y hy
      exact composeFin_eq_on_slice (fun j ↦ factor j (b', 1)) V hVdisj
        (fun j z hz ↦ (hspec j).2.2.2.2.2.2.1 _ 1 z (fun h ↦ hz ((hspec j).2.1 h))) i hy
    obtain ⟨hproj, hmf⟩ := (hspec i).2.2.2.2.2.2.2 ⟨b'.val.val i, b'.property i⟩
    refine ⟨hagree.self_of_nhds.trans hproj, fun v ↦ ?_⟩
    exact (eq_rec_mfderiv_of_eventuallyEq hagree hproj ((b.val i).frameEquiv v)).trans (hmf v)

end DisjointAssembly

end ExoticS4
