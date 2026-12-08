/-
Compact families of balls with a fixed jet are joined to a single linear ball.
-/
module

public import ExoticS4.Lib.Topology.PositiveInputJetFibreShrink
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Comp
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Differential
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Evaluation
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Opens
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Prod
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.WithSeminorms

/-!
# Linearizing compact families of balls

Let `g` be a continuous family, parametrized by a compact space, of balls `D₃ → N` with the same
centre `p`, an interior point, and the same derivative there. After shrinking all of them by the
same radial contractions, they are joined to a single ball by a continuous family of smooth
embeddings with the same jet, inside any prescribed neighbourhood of `p`
(`ExoticS4.Annular.exists_linearization`).

In a chart `κ : E₃ → N` centred at `p`, the shrunk balls read as maps `H x` of `E₃` with the same
derivative `B` at `0`. By compactness their derivatives stay close to `B` on a common small ball,
and on that ball the straight line from `H x` to `B` consists of injective local
diffeomorphisms.
-/

@[expose] public noncomputable section

open Set Filter Function Topology TauCeti Manifold
open scoped ContDiff Manifold TauCeti.ManifoldWeakWhitney

namespace ExoticS4.Annular

local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "D₃" => Metric.closedBall (0 : E₃) 1

local instance : Fact (Module.finrank ℝ E₃ = 3) := ⟨finrank_euclideanSpace_fin⟩

/-- The derivatives of vector-valued smooth maps of `E₃` depend continuously on the map and the
point. -/
theorem tendsto_fderiv_manifoldWeakWhitney (f₀ : C^∞⟮𝓘(ℝ, E₃), E₃; 𝓘(ℝ, E₃), E₃⟯) (w₀ : E₃) :
    Tendsto (fun q : C^∞⟮𝓘(ℝ, E₃), E₃; 𝓘(ℝ, E₃), E₃⟯ × E₃ ↦ fderiv ℝ q.1 q.2)
      (𝓝 (f₀, w₀)) (𝓝 (fderiv ℝ f₀ w₀)) := by
  have h := tendsto_fderivWithin_extChartAt (𝕜 := ℝ) (f₀ := f₀) (x := (0 : E₃)) (y := (0 : E₃))
    (w₀ := w₀) (by simp) (by simp) (by simp)
  simpa [nhds_prod_eq] using h

/-- The radial contraction of parameter `r⁻²`, as a map of `E₃` into `D₃` for `r ≤ 1`. -/
def contractionToBall {r : ℝ} (hr : 0 < r) (hr1 : Euclidean.ball (0 : E₃) r ⊆ Metric.ball 0 1)
    (z : E₃) : D₃ :=
  ⟨radialContraction 0 (r⁻¹ ^ 2) z,
    Metric.ball_subset_closedBall (hr1 (radialContraction_mem_ball 0 z hr))⟩

/-- The contraction into `D₃` is smooth. -/
theorem contMDiff_contractionToBall {r : ℝ} (hr : 0 < r)
    (hr1 : Euclidean.ball (0 : E₃) r ⊆ Metric.ball 0 1) :
    ContMDiff 𝓘(ℝ, E₃) (𝓡∂ 3) ∞ (contractionToBall hr hr1) := by
  rw [contMDiff_iff_comp_subtypeVal_closedBall]
  exact (contDiff_radialContraction 0 (sq_nonneg _)).contMDiff

variable {K N : Type*} [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N]
  {I : ModelWithCorners ℝ E₃ K} [IsManifold I ∞ N] [T2Space N]

/-- **Linearization of compact families of balls.** A continuous family, parametrized by a
compact space, of balls with a common centre `p` in the interior and a common jet there is, after
a common shrinking, joined to a single ball by a continuous family of smooth embeddings with the
same jet inside a prescribed open neighbourhood of `p`. -/
theorem exists_linearization {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {W : Set N} (hWo : IsOpen W) (hWint : W ⊆ I.interior N) {p : N} (hp : p ∈ W)
    (frame : (Fin 3 → ℝ) ≃L[ℝ] TangentSpace (𝓡∂ 3) inputDiscOrigin) (A : (Fin 3 → ℝ) ≃L[ℝ] E₃)
    (g : X → C^∞⟮𝓡∂ 3, D₃; I, N⟯) (hg : Continuous g)
    (hg0 : ∀ x, g x inputDiscOrigin = p)
    (hgA : ∀ x u, mfderiv (𝓡∂ 3) I (g x) inputDiscOrigin (frame u) = A u) :
    ∃ (a b : ℝ) (h : unitInterval × X → C^∞⟮𝓡∂ 3, D₃; I, N⟯), 0 < a ∧ 0 < b ∧
      Continuous h ∧ (∀ x, h (0, x) = (g x).comp (shrinkCM a b)) ∧
      (∀ x x', h (1, x) = h (1, x')) ∧
      ∀ t x, IsSmoothEmbedding (𝓡∂ 3) I ∞ (h (t, x)) ∧ range (h (t, x)) ⊆ W ∧
        h (t, x) inputDiscOrigin = p ∧
        ∀ u, mfderiv (𝓡∂ 3) I (h (t, x)) inputDiscOrigin (frame u) = A u := by
  -- A chart `κ = Ψ⁻¹ : E₃ → O ⊆ W` centred at `p`.
  obtain ⟨O, hpO, Ψ, hOW, hΨp⟩ :=
    exists_diffeomorph_modelSpace_of_isInteriorPoint (le_refl ∞) (hWint hp) (hWo.mem_nhds hp)
  set κ : E₃ → N := Subtype.val ∘ Ψ.symm with hκ_def
  have hκ : IsLocalDiffeomorph 𝓘(ℝ, E₃) I ∞ κ := isLocalDiffeomorph_val_comp_symm Ψ
  have hκinj : Injective κ := injective_val_comp_symm Ψ
  have hκ0 : κ 0 = p := by
    simp only [hκ_def, Function.comp_apply, ← hΨp, Diffeomorph.symm_apply_apply]
  have hκO (z : E₃) : κ z ∈ O := (Ψ.symm z).property
  have hκΨ (q : O) : κ (Ψ q) = q := by
    simp only [hκ_def, Function.comp_apply, Diffeomorph.symm_apply_apply]
  have hκd : MDifferentiableAt 𝓘(ℝ, E₃) I κ 0 := (hκ 0).mdifferentiableAt (by simp)
  let D := (hκ 0).mfderivToContinuousLinearEquiv (by simp)
  have hD (v : E₃) : mfderiv 𝓘(ℝ, E₃) I κ 0 v = D v := rfl
  let B : E₃ ≃L[ℝ] E₃ := (frameVal frame).symm.trans (A.trans D.symm)
  have hDB (u : Fin 3 → ℝ) : D (B (frameVal frame u)) = A u := by
    simp only [B, ContinuousLinearEquiv.trans_apply]
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact D.apply_symm_apply (A u)
  -- Step 1: a common neighbourhood of the centre mapped into `O` by all the balls.
  have hev : ∀ᶠ y : D₃ in 𝓝 inputDiscOrigin, ∀ x, g x y ∈ O := by
    have hc : Continuous fun q : D₃ × X ↦ g q.2 q.1 :=
      ContMDiffMap.continuous_eval_manifoldWeakWhitney.comp
        ((hg.comp continuous_snd).prodMk continuous_fst)
    have := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := inputDiscOrigin)
      (P := fun (y : D₃) (x : X) ↦ g x y ∈ O) fun x _ ↦
        hc.continuousAt.eventually_mem (O.isOpen.mem_nhds (by simpa [hg0] using hpO))
    simpa using this
  rw [nhds_subtype, eventually_comap] at hev
  obtain ⟨r₁, hr₁, hr₁O⟩ := Euclidean.nhds_basis_ball.mem_iff.1
    (hev.and (Metric.ball_mem_nhds (0 : E₃) one_pos))
  have hr₁1 : Euclidean.ball (0 : E₃) r₁ ⊆ Metric.ball 0 1 := fun z hz ↦ (hr₁O hz).2
  set a : ℝ := r₁⁻¹ with ha_def
  let σ : C^∞⟮𝓘(ℝ, E₃), E₃; 𝓡∂ 3, D₃⟯ :=
    ⟨contractionToBall hr₁ hr₁1, contMDiff_contractionToBall hr₁ hr₁1⟩
  have hσO (x : X) (z : E₃) : g x (σ z) ∈ O :=
    (hr₁O (radialContraction_mem_ball 0 z hr₁)).1 _ rfl x
  -- Step 2: the shrunk balls read in the chart.
  let ΨCM : C^∞⟮I, O; 𝓘(ℝ, E₃), E₃⟯ := ⟨Ψ, Ψ.contMDiff⟩
  have hgσ : Continuous fun x ↦ (g x).comp σ :=
    ContMDiffMap.continuous_comp_manifoldWeakWhitney.comp (hg.prodMk continuous_const)
  let H : X → C^∞⟮𝓘(ℝ, E₃), E₃; 𝓘(ℝ, E₃), E₃⟯ := fun x ↦
    ΨCM.comp (((g x).comp σ).codRestrictOpens O (hσO x))
  have hH : Continuous H :=
    (ContMDiffMap.continuous_comp_codRestrictOpens_manifoldWeakWhitney 𝓘(ℝ, E₃) E₃ O ΨCM).comp
      (hgσ.subtype_mk fun x ↦ hσO x)
  have hκH (x : X) (z : E₃) : κ (H x z) = g x (σ z) := by
    have hHz : H x z = Ψ ⟨g x (σ z), hσO x z⟩ := by
      change Ψ (((g x).comp σ).codRestrictOpens O (hσO x) z) = _
      exact congrArg Ψ (Subtype.ext (ContMDiffMap.coe_codRestrictOpens_apply _ _ _ _))
    rw [hHz]
    exact hκΨ ⟨_, hσO x z⟩
  have hH0 (x : X) : H x 0 = 0 := by
    apply hκinj
    rw [hκH, hκ0]
    have : σ 0 = inputDiscOrigin := by
      ext1
      simp [σ, contractionToBall, inputDiscOrigin]
    rw [this, hg0]
  have hHs (x : X) : ContDiff ℝ ∞ (H x) := contMDiff_iff_contDiff.1 (H x).contMDiff
  have hHd (x : X) : HasFDerivAt (H x) (B : E₃ →L[ℝ] E₃) 0 := by
    have hd : DifferentiableAt ℝ (H x) 0 := (hHs x).differentiable (by simp) 0
    convert hd.hasFDerivAt using 1
    refine ContinuousLinearMap.ext fun v ↦ ?_
    obtain ⟨u, rfl⟩ := (frameVal frame).surjective v
    apply D.injective
    rw [ContinuousLinearEquiv.coe_coe, hDB, ← hD]
    -- Both sides are the jet of the ball `g x` shrunk by `a`.
    have hshr : (g x ∘ σ) ∘ (Subtype.val : D₃ → E₃) = g x ∘ shrinkMap a 0 := by
      funext y
      refine congrArg (g x) (Subtype.ext ?_)
      simp [σ, contractionToBall, shrinkFun, a]
    have h₁ := mfderiv_comp_shrinkMap_origin (((g x).contMDiff _).mdifferentiableAt (by simp))
      a 0 (frame u)
    rw [← hshr, hgA] at h₁
    have h₂ := mfderiv_chart_comp_val_origin hκd hd.hasFDerivAt (hH0 x) frame u
    have hfun : (κ ∘ H x) = g x ∘ σ := funext (hκH x)
    rw [hfun, h₁] at h₂
    exact h₂
  -- Step 3: a common ball on which all derivatives are close to `B`.
  have hBne : ‖(B.symm : E₃ →L[ℝ] E₃)‖₊ ≠ 0 := by
    intro h0
    have hzero : (B.symm : E₃ →L[ℝ] E₃) = 0 := by
      rw [← nnNorm_eq_zero]
      exact h0
    obtain ⟨v, hv⟩ := exists_ne (0 : E₃)
    apply hv
    have := congrArg (fun L : E₃ →L[ℝ] E₃ ↦ L (B v)) hzero
    simpa using this
  set ε : NNReal := ‖(B.symm : E₃ →L[ℝ] E₃)‖₊⁻¹ / 2 with hε_def
  have hε0 : 0 < ε := by
    rw [hε_def]
    exact half_pos (inv_pos.2 (pos_iff_ne_zero.2 hBne))
  have hε : ε < ‖(B.symm : E₃ →L[ℝ] E₃)‖₊⁻¹ :=
    NNReal.half_lt_self (inv_pos.2 (pos_iff_ne_zero.2 hBne)).ne'
  have hev₂ : ∀ᶠ z : E₃ in 𝓝 0, ∀ x ∈ (univ : Set X),
      fderiv ℝ (H x) z ∈ Metric.ball (B : E₃ →L[ℝ] E₃) ε := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun x _ ↦ ?_
    have ht := (tendsto_fderiv_manifoldWeakWhitney (H x) 0).comp
      (((hH.comp continuous_snd).prodMk continuous_fst).tendsto ((0 : E₃), x))
    rw [(hHd x).fderiv] at ht
    exact ht.eventually_mem (Metric.ball_mem_nhds _ (by exact_mod_cast hε0))
  obtain ⟨δ, hδ, hδB⟩ := Metric.eventually_nhds_iff.1 hev₂
  have hHB (x : X) : ∀ z ∈ Metric.ball (0 : E₃) δ, ‖fderiv ℝ (H x) z - B‖ ≤ ε := fun z hz ↦
    (mem_ball_iff_norm.1 (hδB (Metric.mem_ball.1 hz) x (mem_univ x))).le
  -- Step 4: a second contraction into that ball.
  obtain ⟨r₂, hr₂, hr₂δ⟩ := Euclidean.nhds_basis_ball.mem_iff.1 (Metric.ball_mem_nhds (0 : E₃) hδ)
  set b : ℝ := r₂⁻¹ with hb_def
  set ρ : E₃ → E₃ := radialContraction 0 (b ^ 2) with hρ_def
  have hρδ (z : E₃) : ρ z ∈ Metric.ball (0 : E₃) δ := hr₂δ (radialContraction_mem_ball 0 z hr₂)
  have hρ0 : ρ 0 = 0 := radialContraction_self 0 _
  let m : C^∞⟮𝓡∂ 3, D₃; 𝓘(ℝ, E₃), E₃⟯ :=
    ⟨ρ ∘ Subtype.val, (contDiff_radialContraction 0 (sq_nonneg b)).contMDiff.comp
      isImmersion_closedBall_val.contMDiff⟩
  -- Step 5: the straight lines, assembled from continuous operations on smooth maps.
  let Φ : C^∞⟮𝓘(ℝ, (ℝ × E₃) × E₃), (ℝ × E₃) × E₃; I, N⟯ :=
    ⟨fun q ↦ κ ((1 - q.1.1) • q.1.2 + q.1.1 • B q.2), hκ.contMDiff.comp
      (ContDiff.contMDiff (by fun_prop))⟩
  let h : unitInterval × X → C^∞⟮𝓡∂ 3, D₃; I, N⟯ := fun q ↦
    Φ.comp (((ContMDiffMap.const (q.1 : ℝ)).prodMkSpace ((H q.2).comp m)).prodMkSpace m)
  have hcont : Continuous h := by
    refine (ContMDiffMap.continuous_postcomp_manifoldWeakWhitney Φ).comp
      ((ContMDiffMap.continuous_prodMkSpace_manifoldWeakWhitney (𝓡∂ 3) D₃).comp
        (Continuous.prodMk ?_ continuous_const))
    refine (ContMDiffMap.continuous_prodMkSpace_manifoldWeakWhitney (𝓡∂ 3) D₃).comp
      (Continuous.prodMk ?_ ?_)
    · exact ContMDiffMap.continuous_const_manifoldWeakWhitney.comp
        (continuous_subtypeVal.comp continuous_fst)
    · exact ContMDiffMap.continuous_comp_manifoldWeakWhitney.comp
        ((hH.comp continuous_snd).prodMk continuous_const)
  have hh (t : unitInterval) (x : X) :
      (h (t, x) : D₃ → N) = (κ ∘ straightLine (H x) (B : E₃ →L[ℝ] E₃) t ∘ ρ) ∘ Subtype.val := by
    funext y
    simp only [h, ContMDiffMap.comp_apply, ContMDiffMap.prodMkSpace_apply]
    rfl
  refine ⟨a, b, h, inv_pos.2 hr₁, inv_pos.2 hr₂, hcont, fun x ↦ ?_, fun x x' ↦ ?_,
    fun t x ↦ ⟨?_, ?_, ?_, fun u ↦ ?_⟩⟩
  · -- At time `0`, the straight line starts at the shrunk ball.
    refine ContMDiffMap.ext fun y ↦ ?_
    rw [hh]
    simp only [Function.comp_apply, straightLine, Set.Icc.coe_zero, sub_zero, one_smul,
      zero_smul, add_zero, hκH, ContMDiffMap.comp_apply]
    rfl
  · -- At time `1`, it ends at the linear ball.
    refine ContMDiffMap.ext fun y ↦ ?_
    rw [hh, hh]
    simp [straightLine]
  · rw [hh]
    exact isSmoothEmbedding_straightLine hκ (fun z ↦ hWint (hOW (hκO z))) hκinj B hε (hHs x)
      (hHB x) (fun z ↦ isLocalDiffeomorph_radialContraction 0 le_rfl (sq_nonneg b) z)
      (isEmbedding_radialContraction 0 (sq_nonneg b)).injective (fun y ↦ hρδ y) t.property.1
      t.property.2
  · rw [hh]
    rintro _ ⟨y, rfl⟩
    exact hOW (hκO _)
  · rw [hh]
    simp [straightLine, hρ0, hH0, hκ0, inputDiscOrigin]
  · rw [hh]
    have hL : HasFDerivAt (straightLine (H x) (B : E₃ →L[ℝ] E₃) t ∘ ρ)
        (B : E₃ →L[ℝ] E₃) 0 := by
      have h₁ : HasFDerivAt (H x) (B : E₃ →L[ℝ] E₃) (ρ 0) := by
        rw [hρ0]
        exact hHd x
      have h₂ := (hasFDerivAt_straightLine h₁ (B : E₃ →L[ℝ] E₃) t).comp (0 : E₃)
        (hasFDerivAt_radialContraction_self (0 : E₃) (b ^ 2))
      refine h₂.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, add_apply,
        smul_apply]
      module
    have hL0 : (straightLine (H x) (B : E₃ →L[ℝ] E₃) t ∘ ρ) 0 = 0 := by
      simp [straightLine, hρ0, hH0]
    have := mfderiv_chart_comp_val_origin hκd hL hL0 frame u
    rw [hD] at this
    exact this.trans (hDB u)

end ExoticS4.Annular
