module

public import ExoticS4.Lib.Gluing.SmallDiskMovies
public import ExoticS4.Lib.Lasagna.Relabel
public import TauCeti.Analysis.SpecialFunctions.SmoothTransition
public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Flow
public import TauCeti.Geometry.Manifold.Flow.Complete

/-!
# General ball normalization and one-input disk movies

Every lasagna filling of the four-ball is ambiently isotopic, via a compactly supported
purely radial contraction diffeotopy, to a filling lying in the unit ball. This removes the
unit-ball hypothesis from the nullary exterior construction. For any one-input ball filling,
aligning the single input ball chart inside the unit ball yields a spherical cobordism whose
radial collar substitution recovers the original filling up to ambient isotopy
(MWW l.1045–1076; F l.203–207, 1294–1302).
-/

@[expose] public noncomputable section

namespace ExoticS4.Filling

open Set Metric Filter TauCeti
open scoped Manifold ContDiff Topology

variable {H : FramedLink → Type}
  {W : Type} [TopologicalSpace W] [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]
  {o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)} {c : SurfaceData W}

/-- Reflexivity of ambient filling isotopy (MWW Definition 5.3, l.1757). -/
theorem Isotopic.refl (F : Filling H W o c) : F.Isotopic F :=
  ⟨Diffeotopy.refl (𝓡 4) ∞ W, Equiv.refl _,
    ⟨∅, isCompact_empty, fun _ _ _ => Diffeotopy.refl_apply _⟩,
    fun _ => rfl,
    fun _ => Eventually.of_forall fun _ => by simp [Diffeotopy.final_refl],
    by simp [Diffeotopy.final_refl],
    Eventually.of_forall fun _ => by simp [Diffeotopy.final_refl]⟩

/-- Symmetry of realized filling isotopies (MWW Definition 5.3, l.1757). -/
theorem IsotopicAlong.symm {F G : Filling H W o c} {Φ : Diffeotopy (𝓡 4) ∞ W}
    {e : Fin F.n ≃ Fin G.n} (h : F.IsotopicAlong G Φ e) :
    G.IsotopicAlong F Φ.symm e.symm := by
  obtain ⟨⟨K, hK, hfix⟩, htag, hchart, hcar, hgerm⟩ := h
  refine ⟨⟨K, hK, fun t y hy =>
    (congrArg (fun z => Φ.symm (t, z)) (hfix t y hy)).symm.trans
      (Φ.symm_apply_apply_mk t y)⟩, fun i => ?_, fun i => ?_, ?_, ?_⟩
  · simpa only [Equiv.apply_symm_apply] using (htag (e.symm i)).symm
  · refine (hchart (e.symm i)).mono fun y hy => ?_
    simpa only [Equiv.apply_symm_apply, Diffeotopy.final_symm,
      Diffeomorph.symm_apply_apply] using congrArg Φ.final.symm hy.symm
  · rw [Diffeotopy.final_symm, hcar, Set.image_image]
    simp only [Diffeomorph.symm_apply_apply, Set.image_id']
  · rw [Diffeotopy.final_symm, hcar]
    refine (eventually_nhdsSet_image_symm Φ.final.toHomeomorph hgerm).mono fun x hx => ?_
    change G.surface.f (Φ.final (Φ.final.symm x)) = F.surface.f (Φ.final.symm x) at hx
    simpa only [Diffeomorph.apply_symm_apply] using hx.symm

/-- Symmetry of ambient filling isotopy (MWW Definition 5.3, l.1757). -/
theorem Isotopic.symm {F G : Filling H W o c} (h : F.Isotopic G) : G.Isotopic F :=
  let ⟨_, _, hm⟩ := h
  ⟨_, _, hm.symm⟩

/-- Transitivity of realized filling isotopies along pointwise diffeotopy composition
(MWW Definition 5.3, l.1757). -/
theorem IsotopicAlong.trans {F G J : Filling H W o c} {Φ Ψ : Diffeotopy (𝓡 4) ∞ W}
    {e₁ : Fin F.n ≃ Fin G.n} {e₂ : Fin G.n ≃ Fin J.n}
    (h₁ : F.IsotopicAlong G Φ e₁) (h₂ : G.IsotopicAlong J Ψ e₂) :
    F.IsotopicAlong J (Φ.trans Ψ) (e₁.trans e₂) := by
  obtain ⟨⟨K₁, hK₁, hfix₁⟩, htag₁, hchart₁, hcar₁, hgerm₁⟩ := h₁
  obtain ⟨⟨K₂, hK₂, hfix₂⟩, htag₂, hchart₂, hcar₂, hgerm₂⟩ := h₂
  refine ⟨⟨K₁ ∪ K₂, hK₁.union hK₂, fun t x hx => ?_⟩, fun i => ?_, fun i => ?_, ?_, ?_⟩
  · rw [mem_union, not_or] at hx
    simp only [Diffeotopy.trans_apply, hfix₁ t x hx.1, hfix₂ t x hx.2]
  · exact (htag₂ (e₁ i)).trans (htag₁ i)
  · filter_upwards [hchart₁ i, hchart₂ (e₁ i)] with y hy₁ hy₂
    rw [Equiv.trans_apply, Diffeotopy.final_trans, Diffeomorph.coe_trans, Function.comp_apply,
      hy₂, hy₁]
  · rw [Diffeotopy.final_trans, Diffeomorph.coe_trans, image_comp, ← hcar₁, hcar₂]
  · have hpull : ∀ᶠ x in 𝓝ˢ F.surface.carrier,
        J.surface.f (Ψ.final (Φ.final x)) = G.surface.f (Φ.final x) := by
      have h := eventually_nhdsSet_image_symm Φ.final.toHomeomorph.symm (hcar₁ ▸ hgerm₂)
      have himg : Φ.final.toHomeomorph.symm '' (Φ.final '' F.surface.carrier) =
          F.surface.carrier := by
        rw [image_image]
        simp only [Diffeomorph.coe_toHomeomorph_symm, Diffeomorph.symm_apply_apply, image_id']
      rw [himg] at h
      exact h.mono fun x hx => by
        simpa only [Homeomorph.symm_symm, Diffeomorph.coe_toHomeomorph] using hx
    filter_upwards [hpull, hgerm₁] with x hx₂ hx₁
    rw [Diffeotopy.final_trans, Diffeomorph.coe_trans, Function.comp_apply]
    exact hx₂.trans hx₁

/-- Transitivity of ambient filling isotopy (MWW Definition 5.3, l.1757). -/
theorem Isotopic.trans {F G J : Filling H W o c}
    (h₁ : F.Isotopic G) (h₂ : G.Isotopic J) : F.Isotopic J :=
  let ⟨_, _, hm₁⟩ := h₁
  let ⟨_, _, hm₂⟩ := h₂
  ⟨_, _, hm₁.trans hm₂⟩

/-- Pushing a filling forward by a compactly supported diffeotopy realizes an ambient isotopy
with the identity index bijection (MWW Definition 5.3, l.1757). -/
theorem isotopicAlong_map_of_compactSupport {F : Filling H W o c}
    (Φ : Diffeotopy (𝓡 4) ∞ W) {K : Set W} (hK : IsCompact K)
    (hfix : ∀ t, ∀ x ∉ K, Φ (t, x) = x)
    (hc : c.IsMapOf Φ.final.toEquiv c) :
    F.IsotopicAlong
      (F.map Φ.final (Φ.isOrientationPreservingAt_final (by simp) o) hc)
      Φ (Equiv.refl _) :=
  ⟨⟨K, hK, hfix⟩, fun _ => rfl, fun _ => Eventually.of_forall fun _ => rfl, rfl,
    Eventually.of_forall fun x => congrArg F.surface.f (Φ.final.symm_apply_apply x)⟩

end ExoticS4.Filling

namespace ExoticS4.Movie

open Set Metric Filter TauCeti Topology
open scoped Manifold ContDiff Topology

section RadialContractionFlow

/-- Smooth radial cutoff equal to `1` on `(-∞, a₁²]` and `0` on `[b², ∞)`. -/
private def radialCutoff (a₁ b s : ℝ) : ℝ :=
  1 - Real.smoothTransition ((s - a₁ ^ 2) / (b ^ 2 - a₁ ^ 2))

private theorem contDiff_radialCutoff (a₁ b : ℝ) :
    ContDiff ℝ ∞ (radialCutoff a₁ b) :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _))

private theorem radialCutoff_nonneg (a₁ b s : ℝ) : 0 ≤ radialCutoff a₁ b s :=
  sub_nonneg.mpr (Real.smoothTransition.le_one _)

private theorem radialCutoff_eq_one_of_le {a₁ b s : ℝ} (ha₁ : 0 < a₁) (hb : a₁ < b)
    (hs : s ≤ a₁ ^ 2) : radialCutoff a₁ b s = 1 := by
  have hden : 0 < b ^ 2 - a₁ ^ 2 := sub_pos.mpr (sq_lt_sq' (by linarith) hb)
  have hle : (s - a₁ ^ 2) / (b ^ 2 - a₁ ^ 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) hden.le
  simp [radialCutoff, Real.smoothTransition.zero_of_nonpos hle]

private theorem radialCutoff_eq_zero_of_ge {a₁ b s : ℝ} (ha₁ : 0 < a₁) (hb : a₁ < b)
    (hs : b ^ 2 ≤ s) : radialCutoff a₁ b s = 0 := by
  have hden : 0 < b ^ 2 - a₁ ^ 2 := sub_pos.mpr (sq_lt_sq' (by linarith) hb)
  have hge : 1 ≤ (s - a₁ ^ 2) / (b ^ 2 - a₁ ^ 2) := (one_le_div hden).mpr (by linarith)
  simp [radialCutoff, Real.smoothTransition.one_of_one_le hge]

/-- Compactly supported radial contraction vector field on `E4`. -/
private def radialField (a₁ b c : ℝ) (y : E4) : E4 :=
  -(c * radialCutoff a₁ b (‖y‖ ^ 2)) • y

/-- One-dimensional radial speed field governing norms along `radialField`. -/
private def radialScalarField (a₁ b c : ℝ) (s : ℝ) : ℝ :=
  -(c * radialCutoff a₁ b (s ^ 2)) * s

private theorem contDiff_radialField (a₁ b c : ℝ) :
    ContDiff ℝ ∞ (radialField a₁ b c) :=
  ((contDiff_const.mul ((contDiff_radialCutoff a₁ b).comp
    (contDiff_norm_sq ℝ))).neg).smul contDiff_id

private theorem contDiff_radialScalarField (a₁ b c : ℝ) :
    ContDiff ℝ ∞ (radialScalarField a₁ b c) :=
  ((contDiff_const.mul ((contDiff_radialCutoff a₁ b).comp
    (contDiff_id.pow 2))).neg).mul contDiff_id

private theorem contMDiff_radialField (a₁ b c : ℝ) :
    ContMDiff (𝓡 4) (𝓡 4).tangent ∞
      (fun y : E4 => (⟨y, radialField a₁ b c y⟩ : TangentBundle (𝓡 4) E4)) :=
  (contMDiff_vectorSpace_iff_contDiff (V := radialField a₁ b c)).mpr
    (contDiff_radialField a₁ b c)

private theorem contMDiff_radialScalarField (a₁ b c : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent ∞
      (fun s : ℝ => (⟨s, radialScalarField a₁ b c s⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) :=
  (contMDiff_vectorSpace_iff_contDiff (V := radialScalarField a₁ b c)).mpr
    (contDiff_radialScalarField a₁ b c)

private theorem radialField_eq_zero_of_ge {a₁ b c : ℝ} (ha₁ : 0 < a₁) (hb : a₁ < b)
    {y : E4} (hy : b ≤ ‖y‖) : radialField a₁ b c y = 0 := by
  have hsq : b ^ 2 ≤ ‖y‖ ^ 2 := sq_le_sq' (by linarith [norm_nonneg y]) hy
  simp [radialField, radialCutoff_eq_zero_of_ge ha₁ hb hsq]

private theorem radialScalarField_eq_zero_of_abs_ge {a₁ b c : ℝ} (ha₁ : 0 < a₁) (hb : a₁ < b)
    {s : ℝ} (hs : b ≤ |s|) : radialScalarField a₁ b c s = 0 := by
  have hsq : b ^ 2 ≤ s ^ 2 := by
    simpa only [sq_abs] using sq_le_sq' (by linarith [abs_nonneg s]) hs
  simp [radialScalarField, radialCutoff_eq_zero_of_ge ha₁ hb hsq]

private theorem isComplete_radialField {a₁ b c : ℝ} (ha₁ : 0 < a₁) (hb : a₁ < b) :
    IsCompleteVectorField (I := 𝓡 4) (radialField a₁ b c) :=
  isCompleteVectorField_of_isCompact_of_eq_zero_off
    ((contMDiff_radialField a₁ b c).of_le (by simp))
    (isCompact_closedBall (0 : E4) b) fun _ hy =>
      radialField_eq_zero_of_ge ha₁ hb (le_of_not_ge fun h => hy (mem_closedBall_zero_iff.mpr h))

private theorem isComplete_radialScalarField {a₁ b c : ℝ} (ha₁ : 0 < a₁) (hb : a₁ < b) :
    IsCompleteVectorField (I := 𝓘(ℝ, ℝ)) (radialScalarField a₁ b c) :=
  isCompleteVectorField_of_isCompact_of_eq_zero_off
    ((contMDiff_radialScalarField a₁ b c).of_le (by simp))
    (isCompact_closedBall (0 : ℝ) b) fun _ hs =>
      radialScalarField_eq_zero_of_abs_ge ha₁ hb
        (le_of_not_ge fun h => hs (by simpa [mem_closedBall, Real.dist_eq] using h))

/-- Compactly supported radial contraction diffeotopy of `E4` supported inside `closedBall 0 b`,
acting by linear contraction `y ↦ exp (-c) • y` inside `ball 0 a₁`. -/
private def radialContractionDiffeotopy {a₁ b c : ℝ} (ha₁ : 0 < a₁) (hb : a₁ < b) :
    Diffeotopy (𝓡 4) ∞ E4 :=
  globalFlowDiffeotopy le_top (contMDiff_radialField a₁ b c)
    (isComplete_radialField ha₁ hb) 1

private theorem radialContractionDiffeotopy_eq_self {a₁ b c : ℝ} (ha₁ : 0 < a₁) (hb : a₁ < b)
    (t : unitInterval) {y : E4} (hy : b ≤ ‖y‖) :
    radialContractionDiffeotopy (c := c) ha₁ hb (t, y) = y :=
  globalFlowDiffeotopy_apply_of_eq_zero le_top (contMDiff_radialField a₁ b c)
    (isComplete_radialField ha₁ hb) 1 (radialField_eq_zero_of_ge ha₁ hb hy) t

private theorem radialContractionDiffeotopy_final_symm_eq_self {a₁ b c : ℝ}
    (ha₁ : 0 < a₁) (hb : a₁ < b) {y : E4} (hy : b ≤ ‖y‖) :
    (radialContractionDiffeotopy (c := c) ha₁ hb).final.symm y = y := by
  let Φ := radialContractionDiffeotopy (c := c) ha₁ hb
  have h1 : Φ.final y = y := by
    rw [Diffeotopy.final_apply]
    exact radialContractionDiffeotopy_eq_self ha₁ hb 1 hy
  exact (congrArg Φ.final.symm h1).symm.trans (Φ.final.symm_apply_apply y)

private theorem radialContractionDiffeotopy_final_symm_norm_lt {a₁ b c : ℝ}
    (ha₁ : 0 < a₁) (hb : a₁ < b) {y : E4} (hy : ‖y‖ < b) :
    ‖(radialContractionDiffeotopy (c := c) ha₁ hb).final.symm y‖ < b := by
  let Φ := radialContractionDiffeotopy (c := c) ha₁ hb
  by_contra hge
  push Not at hge
  have hfix : Φ.final (Φ.final.symm y) = Φ.final.symm y := by
    rw [Diffeotopy.final_apply]
    exact radialContractionDiffeotopy_eq_self ha₁ hb 1 hge
  rw [Diffeomorph.apply_symm_apply] at hfix
  rw [← hfix] at hge
  linarith

/-- The time-`-1` inverse of `radialContractionDiffeotopy` is a positive radial dilation by a
factor at least `1` at every nonzero point. -/
private theorem radialContractionDiffeotopy_final_symm_radial {a₁ b c : ℝ}
    (ha₁ : 0 < a₁) (hb : a₁ < b) (hc : 0 < c) {y : E4} (hy : y ≠ 0) :
    ∃ r : ℝ, 1 ≤ r ∧ (radialContractionDiffeotopy (c := c) ha₁ hb).final.symm y = r • y := by
  have hv : ContMDiff (𝓡 4) (𝓡 4).tangent 1
      (fun z : E4 => (⟨z, radialField a₁ b c z⟩ : TangentBundle (𝓡 4) E4)) :=
    (contMDiff_radialField a₁ b c).of_le (by simp)
  have hw : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent 1
      (fun s : ℝ => (⟨s, radialScalarField a₁ b c s⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) :=
    (contMDiff_radialScalarField a₁ b c).of_le (by simp)
  have hcv := isComplete_radialField (c := c) ha₁ hb
  have hcw := isComplete_radialScalarField (c := c) ha₁ hb
  let ψ := globalFlow (radialScalarField a₁ b c) hw hcw
  have hψ0 (t : ℝ) : ψ t 0 = 0 :=
    globalFlow_eq_of_isMIntegralCurve hw hcw
      (isMIntegralCurve_const (by simp [radialScalarField] : radialScalarField a₁ b c 0 = 0)) t
  have hynorm : 0 < ‖y‖ := norm_pos_iff.mpr hy
  let α : ℝ → ℝ := fun t => ψ t ‖y‖
  have hα_cont : Continuous α := ψ.continuous continuous_id continuous_const
  have hα_ne_zero (t : ℝ) : α t ≠ 0 := by
    intro h0
    have hback := congrArg (ψ (-t)) (h0.trans (hψ0 t).symm)
    simp only [α, ← ψ.map_add, neg_add_cancel, ψ.map_zero] at hback
    exact hynorm.ne' hback
  have hα_pos (t : ℝ) : 0 < α t := by
    by_contra hle
    push Not at hle
    have hlt : α t < 0 := lt_of_le_of_ne hle (hα_ne_zero t)
    rcases le_total t 0 with ht | ht
    · obtain ⟨u, _, hu⟩ := intermediate_value_Icc ht hα_cont.continuousOn
        ⟨hlt.le, (by simp [α] : (0 : ℝ) ≤ α 0)⟩
      exact hα_ne_zero u hu
    · obtain ⟨u, _, hu⟩ := intermediate_value_Icc' ht hα_cont.continuousOn
        ⟨hlt.le, (by simp [α] : (0 : ℝ) ≤ α 0)⟩
      exact hα_ne_zero u hu
  have hα_deriv (t : ℝ) : HasDerivAt α (radialScalarField a₁ b c (α t)) t := by
    have hm := isMIntegralCurve_globalFlow hw hcw ‖y‖ t
    exact hasDerivAt_iff_hasFDerivAt.mpr (hasMFDerivAt_iff_hasFDerivAt.mp hm)
  have hα_anti : Antitone α := by
    refine antitone_of_deriv_nonpos (fun t => (hα_deriv t).differentiableAt) fun t => ?_
    rw [(hα_deriv t).deriv]
    have hnonneg : 0 ≤ c * radialCutoff a₁ b (α t ^ 2) * α t :=
      mul_nonneg (mul_nonneg hc.le (radialCutoff_nonneg a₁ b _)) (hα_pos t).le
    simpa [radialScalarField, neg_mul] using neg_nonpos.mpr hnonneg
  let u : E4 := ‖y‖⁻¹ • y
  have hunorm : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hynorm.ne']
  let γ : ℝ → E4 := fun t => α t • u
  have hγ0 : γ 0 = y := by
    simp [γ, α, u, smul_smul, mul_inv_cancel₀ hynorm.ne']
  have hγ_curve : IsMIntegralCurve (I := 𝓡 4) γ (radialField a₁ b c) := by
    intro t
    have hd : HasDerivAt γ (radialScalarField a₁ b c (α t) • u) t := (hα_deriv t).smul_const u
    have heq : radialScalarField a₁ b c (α t) • u = radialField a₁ b c (γ t) := by
      have hgn : ‖γ t‖ = α t := by
        rw [norm_smul, Real.norm_of_nonneg (hα_pos t).le, hunorm, mul_one]
      simp only [radialScalarField, radialField, γ, hgn, smul_smul]
    exact (hd.congr_deriv heq).hasFDerivAt.hasMFDerivAt
  have hflow : globalFlow (radialField a₁ b c) hv hcv (-1) y = γ (-1) := by
    have h := globalFlow_eq_of_isMIntegralCurve hv hcv hγ_curve (-1)
    simpa only [hγ0] using h
  have hsymm : (radialContractionDiffeotopy (c := c) ha₁ hb).final.symm y =
      maximalIntegralCurve (I := 𝓡 4) (radialField a₁ b c) y (-1) := by
    let Φ := radialContractionDiffeotopy (c := c) ha₁ hb
    have h1 := globalFlowDiffeotopy_toDiffeomorph_symm_apply (I := 𝓡 4) le_top
      (contMDiff_radialField a₁ b c) (isComplete_radialField ha₁ hb) 1 (1, y)
    rw [← Φ.final_symm, Φ.symm.final_apply, Φ.symm_apply]
    simpa [Φ, radialContractionDiffeotopy] using congrArg Prod.snd h1
  refine ⟨α (-1) / ‖y‖,
    (one_le_div hynorm).mpr (by simpa [α] using hα_anti (by norm_num : (-1 : ℝ) ≤ 0)), ?_⟩
  rw [hsymm, ← globalFlow_apply hv hcv, hflow]
  simp [γ, u, div_eq_mul_inv, smul_smul]

/-- Inside `closedBall 0 a` (for `0 < a < a₁`), the time-`1` map of `radialContractionDiffeotopy`
acts as exact linear scaling by `exp (-c)`. -/
private theorem radialContractionDiffeotopy_final_of_le {a a₁ b c : ℝ} (ha : 0 < a) (ha₁ : a < a₁)
    (hb : a₁ < b) (hc : 0 < c) {y : E4} (hy : ‖y‖ ≤ a) :
    (radialContractionDiffeotopy (c := c) (ha.trans ha₁) hb).final y = Real.exp (-c) • y := by
  have hv : ContMDiff (𝓡 4) (𝓡 4).tangent 1
      (fun z : E4 => (⟨z, radialField a₁ b c z⟩ : TangentBundle (𝓡 4) E4)) :=
    (contMDiff_radialField a₁ b c).of_le (by simp)
  let ε : ℝ := Real.log (a₁ / a) / (2 * c)
  have hε : 0 < ε := div_pos (Real.log_pos ((one_lt_div ha).mpr ha₁)) (by positivity)
  let γ : ℝ → E4 := fun t => Real.exp (-c * t) • y
  have hγ_curve : IsMIntegralCurveOn (I := 𝓡 4) γ (radialField a₁ b c) (Ioo (-ε) 2) := by
    intro t ht
    have hnorm : ‖γ t‖ ≤ a₁ := by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hct : -c * t ≤ Real.log (a₁ / a) / 2 := by
        have ht1 : -ε < t := ht.1
        have : -c * t < c * ε := by nlinarith
        have hce : c * ε = Real.log (a₁ / a) / 2 := by
          dsimp [ε]
          field_simp [hc.ne']
        linarith
      have hexp : Real.exp (-c * t) ≤ a₁ / a := by
        calc Real.exp (-c * t) ≤ Real.exp (Real.log (a₁ / a)) :=
              Real.exp_le_exp.mpr (by linarith [Real.log_pos ((one_lt_div ha).mpr ha₁)])
          _ = a₁ / a := Real.exp_log (div_pos (ha.trans ha₁) ha)
      calc Real.exp (-c * t) * ‖y‖ ≤ (a₁ / a) * a :=
            mul_le_mul hexp hy (norm_nonneg y) (div_pos (ha.trans ha₁) ha).le
        _ = a₁ := div_mul_cancel₀ a₁ ha.ne'
    have hcut : radialCutoff a₁ b (‖γ t‖ ^ 2) = 1 :=
      radialCutoff_eq_one_of_le (ha.trans ha₁) hb
        (sq_le_sq' (by linarith [norm_nonneg (γ t), ha.trans ha₁]) hnorm)
    have hd : HasDerivAt γ ((-c * Real.exp (-c * t)) • y) t := by
      have h1 : HasDerivAt (fun s => Real.exp (-c * s)) (Real.exp (-c * t) * (-c)) t := by
        simpa using ((hasDerivAt_id t).const_mul (-c)).exp
      exact (h1.smul_const y).congr_deriv (by ring_nf)
    have heq : (-c * Real.exp (-c * t)) • y = radialField a₁ b c (γ t) := by
      rw [radialField, hcut]
      simp [γ, smul_smul]
    exact (hd.congr_deriv heq).hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt
  have heq := hγ_curve.eqOn_maximalIntegralCurve hv ⟨neg_lt_zero.mpr hε, by norm_num⟩
    (x := y) (by simp [γ]) ⟨(neg_lt_zero.mpr hε).trans zero_lt_one, by norm_num⟩
  have happly := globalFlowDiffeotopy_apply (I := 𝓡 4) le_top (contMDiff_radialField a₁ b c)
    (isComplete_radialField (ha₁ := ha.trans ha₁) hb) 1 (1, y)
  rw [Diffeotopy.final_apply]
  exact happly.trans (by simpa [γ] using heq)

/-- If `y` has norm at least `exp (-c) * r` (with `r ≤ a`), then its preimage under
`radialContractionDiffeotopy.final` has norm at least `r`. -/
private theorem radialContractionDiffeotopy_final_symm_norm_ge {a a₁ b c r : ℝ} (ha : 0 < a)
    (ha₁ : a < a₁) (hb : a₁ < b) (hc : 0 < c) (hr : r ≤ a) {y : E4}
    (hy : Real.exp (-c) * r ≤ ‖y‖) :
    r ≤ ‖(radialContractionDiffeotopy (c := c) (ha.trans ha₁) hb).final.symm y‖ := by
  let Φ := radialContractionDiffeotopy (c := c) (ha.trans ha₁) hb
  by_contra hlt
  push Not at hlt
  have hscale : Φ.final (Φ.final.symm y) = Real.exp (-c) • Φ.final.symm y :=
    radialContractionDiffeotopy_final_of_le ha ha₁ hb hc (hlt.le.trans hr)
  rw [Diffeomorph.apply_symm_apply] at hscale
  have hny : ‖y‖ = Real.exp (-c) * ‖Φ.final.symm y‖ := by
    calc ‖y‖ = ‖Real.exp (-c) • Φ.final.symm y‖ := congrArg norm hscale
      _ = Real.exp (-c) * ‖Φ.final.symm y‖ := by
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hstrict : Real.exp (-c) * ‖Φ.final.symm y‖ < Real.exp (-c) * r :=
    mul_lt_mul_of_pos_left hlt (Real.exp_pos _)
  linarith

/-- Strict lower-bound variant of `radialContractionDiffeotopy_final_symm_norm_ge`. -/
private theorem radialContractionDiffeotopy_final_symm_norm_gt {a a₁ b c r : ℝ} (ha : 0 < a)
    (ha₁ : a < a₁) (hb : a₁ < b) (hc : 0 < c) (hr : r ≤ a) {y : E4}
    (hy : Real.exp (-c) * r < ‖y‖) :
    r < ‖(radialContractionDiffeotopy (c := c) (ha.trans ha₁) hb).final.symm y‖ := by
  let Φ := radialContractionDiffeotopy (c := c) (ha.trans ha₁) hb
  by_contra hle
  push Not at hle
  have hscale : Φ.final (Φ.final.symm y) = Real.exp (-c) • Φ.final.symm y :=
    radialContractionDiffeotopy_final_of_le ha ha₁ hb hc (hle.trans hr)
  rw [Diffeomorph.apply_symm_apply] at hscale
  have hny : ‖y‖ = Real.exp (-c) * ‖Φ.final.symm y‖ := by
    calc ‖y‖ = ‖Real.exp (-c) • Φ.final.symm y‖ := congrArg norm hscale
      _ = Real.exp (-c) * ‖Φ.final.symm y‖ := by
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hbound : Real.exp (-c) * ‖Φ.final.symm y‖ ≤ Real.exp (-c) * r :=
    mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
  linarith

/-- Any compactly supported diffeotopy of `E4` preserves the boundary cone germ at infinity. -/
theorem isMapOf_of_compactSupport (ℓ : FramedLink) (Φ : Diffeotopy (𝓡 4) ∞ E4)
    {K : Set E4} (hK : IsCompact K) (hfix : ∀ t, ∀ y ∉ K, Φ (t, y) = y) :
    ℓ.toSurfaceData.IsMapOf Φ.final.toEquiv ℓ.toSurfaceData := by
  refine eventually_of_mem hK.compl_mem_cocompact fun y hy => ?_
  have hsymm : Φ.final.toEquiv.symm y = y := by
    have h1 : Φ.final y = y := (Φ.final_apply y).trans (hfix 1 y hy)
    exact (congrArg Φ.final.symm h1).symm.trans (Φ.final.symm_apply_apply y)
  change ℓ.f y = ℓ.f (Φ.final.toEquiv.symm y) ∧ (y ∈ ℓ.cone ↔ Φ.final.toEquiv.symm y ∈ ℓ.cone)
  simp only [hsymm, iff_self, and_self]

end RadialContractionFlow

end ExoticS4.Movie

namespace ExoticS4.BallFilling

open Set Metric Filter TauCeti Movie
open scoped Manifold ContDiff Topology

/-- **General normalization of ball fillings** (MWW l.1045–1076; F l.1294–1302): every
lasagna filling of the four-ball, of arbitrary arity, is pushed into the unit ball by a
compactly supported purely radial ambient diffeotopy. -/
theorem exists_radial_normalization {H : FramedLink → Type} {ℓ : FramedLink}
    (B : BallFilling H ℓ) :
    ∃ (Φ : Diffeotopy (𝓡 4) ∞ E4)
      (hmap : ℓ.toSurfaceData.IsMapOf Φ.final.toEquiv ℓ.toSurfaceData),
      let B' := B.map Φ.final (Φ.isOrientationPreservingAt_final (by simp) stdOrientation) hmap
      B.IsotopicAlong B' Φ (Equiv.refl _) ∧ B'.IsInUnitBall := by
  obtain ⟨R, hR, hballs, hcone⟩ := B.exists_radius
  have ha₁ : R < R + 1 := lt_add_one R
  have hb : R + 1 < R + 2 := by linarith
  let c : ℝ := Real.log (2 * R + 2)
  have hc : 0 < c := Real.log_pos (by linarith)
  have hexp : Real.exp (-c) = (2 * R + 2)⁻¹ := by
    rw [Real.exp_neg, Real.exp_log (by linarith)]
  let Φ := radialContractionDiffeotopy (c := c) (hR.trans ha₁) hb
  have hK : IsCompact (closedBall (0 : E4) (R + 2)) := isCompact_closedBall 0 (R + 2)
  have hfix (t : unitInterval) (y : E4) (hy : y ∉ closedBall (0 : E4) (R + 2)) : Φ (t, y) = y :=
    radialContractionDiffeotopy_eq_self (hR.trans ha₁) hb t
      (le_of_not_ge fun h => hy (mem_closedBall_zero_iff.mpr h))
  have hmap : ℓ.toSurfaceData.IsMapOf Φ.final.toEquiv ℓ.toSurfaceData :=
    isMapOf_of_compactSupport ℓ Φ hK hfix
  refine ⟨Φ, hmap, Filling.isotopicAlong_map_of_compactSupport Φ hK hfix hmap, ?_⟩
  refine ⟨fun j => ?_, 1 / 2, by norm_num, fun y hy => ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    have hball : ‖B.chart j z‖ < R := mem_ball_zero_iff.mp (hballs j ⟨z, hz, rfl⟩)
    change Φ.final (B.chart j z) ∈ ball (0 : E4) 1
    rw [radialContractionDiffeotopy_final_of_le hR ha₁ hb hc hball.le, mem_ball_zero_iff,
      norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, hexp]
    have hpos : 0 < 2 * R + 2 := by linarith
    rw [inv_mul_lt_iff₀ hpos]
    linarith
  · have hy0 : y ≠ 0 := norm_pos_iff.mp (by linarith : 0 < ‖y‖)
    obtain ⟨μ, hμ1, hμeq⟩ := radialContractionDiffeotopy_final_symm_radial (hR.trans ha₁) hb hc hy0
    have hμpos : 0 < μ := zero_lt_one.trans_le hμ1
    have hRle : R ≤ ‖Φ.final.symm y‖ := by
      refine radialContractionDiffeotopy_final_symm_norm_ge hR ha₁ hb hc le_rfl ?_
      rw [hexp]
      have hpos : 0 < 2 * R + 2 := by linarith
      have hlt : (2 * R + 2)⁻¹ * R < 1 / 2 := by
        rw [inv_mul_lt_iff₀ hpos]
        linarith
      exact hlt.le.trans hy
    have hcy := hcone (Φ.final.symm y) hRle
    simp only [Filling.map_surface, SurfaceData.map_f, SurfaceData.mem_map_carrier]
    change B.surface.f (Φ.final.symm y) = ℓ.f y ∧
      (Φ.final.symm y ∈ B.surface.carrier ↔ y ∈ ℓ.cone)
    rw [hcy.1, hcy.2, hμeq, ℓ.f_smul μ hμpos y, ℓ.smul_mem_cone μ hμpos y]
    exact ⟨rfl, Iff.rfl⟩

/-- Every lasagna filling of the four-ball is ambiently isotopic to one lying in the unit ball
(MWW l.1045–1076; F l.1294–1302). -/
theorem exists_isotopic_isInUnitBall {H : FramedLink → Type} {ℓ : FramedLink}
    (B : BallFilling H ℓ) :
    ∃ B' : BallFilling H ℓ, B.Isotopic B' ∧ B'.IsInUnitBall := by
  obtain ⟨Φ, hmap, hiso, hunit⟩ := B.exists_radial_normalization
  exact ⟨B.map Φ.final (Φ.isOrientationPreservingAt_final (by simp) stdOrientation) hmap,
    ⟨Φ, Equiv.refl _, hiso⟩, hunit⟩

end ExoticS4.BallFilling

namespace ExoticS4.Movie.SphericalCobordism

open Set Metric Filter TauCeti Topology
open scoped Manifold ContDiff Topology

/-- **Unnormalized nullary exterior** (MWW l.1070–1076; F l.1294–1302): every nullary ball
filling, without requiring `B.IsInUnitBall`, admits a spherical cobordism from the empty link
whose substitution of the empty ball recovers the tagged filling up to ambient isotopy. -/
theorem exists_nullary_exterior_unnormalized {ℓ : FramedLink} (B : BallFilling (fun _ => Unit) ℓ)
    (hn : B.n = 0) :
    ∃ S : SphericalCobordism FramedLink.empty ℓ,
      S.presentsBall (Filling.emptyBall (fun _ => Option (Fin B.n)))
        { B with label := fun i => some i } := by
  obtain ⟨Φ, hmap, hiso, hunit⟩ := B.exists_radial_normalization
  let B' := B.map Φ.final (Φ.isOrientationPreservingAt_final (by simp) stdOrientation) hmap
  obtain ⟨S, G, hsubst, hG⟩ := exists_nullary_exterior B' hn hunit
  let F : BallFilling (fun _ => Option (Fin B.n)) ℓ := { B with label := fun i => some i }
  let F' : BallFilling (fun _ => Option (Fin B.n)) ℓ := { B' with label := fun i => some i }
  have hFiso : F'.Isotopic F := by
    have hm : F.IsotopicAlong F' Φ (Equiv.refl _) :=
      ⟨hiso.1, fun _ => rfl, hiso.2.2.1, hiso.2.2.2.1, hiso.2.2.2.2⟩
    exact ⟨Φ.symm, Equiv.refl _, hm.symm⟩
  exact ⟨S, G, hsubst, hG.trans hFiso⟩

/-- Extract a uniform radial collar radius around the radius-`1/2` incoming sphere of a
spherical cobordism. -/
private theorem exists_radial_collar_width {src dst : FramedLink}
    (S : SphericalCobordism src dst) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 8 ∧
      (∀ {y : E4}, ‖y‖ < 1 + 2 * δ → S.filling.chart S.inputIndex y = (1 / 2 : ℝ) • y) ∧
      (∀ {z : E4}, 1 / 2 - δ < ‖z‖ → ‖z‖ < 1 / 2 + δ →
        S.filling.surface.f z = src.f z ∧
          (1 / 2 ≤ ‖z‖ → (z ∈ S.filling.surface.carrier ↔ z ∈ src.cone))) ∧
      (∀ {z : E4}, ‖z‖ < 1 / 2 → z ∉ S.filling.surface.carrier) := by
  have hch_nhds : ∀ᶠ y in 𝓝ˢ (closedBall (0 : E4) 1),
      S.filling.chart S.inputIndex y = (1 / 2 : ℝ) • y := S.input_chart
  obtain ⟨U₁, hU₁_open, hU₁_sub, hU₁_eq⟩ := eventually_nhdsSet_iff_exists.mp hch_nhds
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := exists_larger_ball hU₁_open hU₁_sub
  have hcol_nhds : ∀ᶠ y in 𝓝ˢ (sphere (0 : E4) 1),
      S.filling.surface.f (S.filling.chart S.inputIndex y) = src.f y ∧
        (1 ≤ ‖y‖ → (S.filling.chart S.inputIndex y ∈ S.filling.surface.carrier ↔
          y ∈ src.cone)) := by
    simpa only [S.link_eq_source S.inputIndex] using S.filling.collar S.inputIndex
  obtain ⟨U₂, hU₂_open, hU₂_sub, hU₂_col⟩ := eventually_nhdsSet_iff_exists.mp hcol_nhds
  obtain ⟨ε, hε, hε_sub⟩ :=
    (isCompact_sphere (0 : E4) 1).exists_thickening_subset_open hU₂_open hU₂_sub
  set δ : ℝ := min (min (ε / 2) ((r₁ - 1) / 2)) (1 / 8)
  have hδ : 0 < δ := lt_min (lt_min (by linarith) (by linarith)) (by norm_num)
  have hδ_ε : 2 * δ ≤ ε := by
    have : δ ≤ ε / 2 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hδ_r₁ : 1 + 2 * δ ≤ r₁ := by
    have : δ ≤ (r₁ - 1) / 2 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hδ_small : δ ≤ 1 / 8 := min_le_right _ _
  have hchart_ball {y : E4} (hy : ‖y‖ < 1 + 2 * δ) :
      S.filling.chart S.inputIndex y = (1 / 2 : ℝ) • y :=
    hU₁_eq y (hr₁_sub (mem_ball_zero_iff.mpr (hy.trans_le hδ_r₁)))
  have hmem_thick {y : E4} (hlo : 1 - 2 * δ < ‖y‖) (hhi : ‖y‖ < 1 + 2 * δ) : y ∈ U₂ := by
    have hy0 : 0 < ‖y‖ := by linarith
    refine hε_sub (mem_thickening_iff.mpr ⟨‖y‖⁻¹ • y, ?_, ?_⟩)
    · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hy0.ne']
    · rw [dist_eq_norm]
      have hsub : y - ‖y‖⁻¹ • y = (1 - ‖y‖⁻¹) • y := by rw [sub_smul, one_smul]
      rw [hsub, norm_smul, Real.norm_eq_abs, ← abs_of_pos hy0, ← abs_mul, sub_mul, one_mul,
        abs_of_pos hy0, inv_mul_cancel₀ hy0.ne', abs_lt]
      constructor <;> linarith
  refine ⟨δ, hδ, hδ_small, fun hy => hchart_ball hy, ?_, ?_⟩
  · intro z hlo hhi
    let y : E4 := (2 : ℝ) • z
    have hny : ‖y‖ = 2 * ‖z‖ := by simp [y, norm_smul]
    have hch : S.filling.chart S.inputIndex y = z := by
      rw [hchart_ball (by linarith), show (1 / 2 : ℝ) • y = z by simp [y, smul_smul]]
    have hU := hU₂_col y (hmem_thick (by linarith) (by linarith))
    rw [hch] at hU
    refine ⟨hU.1.trans (src.f_smul 2 two_pos z), fun hge => ?_⟩
    exact (hU.2 (by linarith)).trans (src.smul_mem_cone 2 two_pos z)
  · intro z hz hmem
    have hball : z ∈ S.filling.chart S.inputIndex '' ball (0 : E4) 1 := by
      refine ⟨(2 : ℝ) • z, ?_, ?_⟩
      · rw [mem_ball_zero_iff, norm_smul]
        norm_num
        linarith
      · rw [hchart_ball (by rw [norm_smul]; norm_num; linarith), smul_smul]
        norm_num
    exact disjoint_left.mp S.filling.isFramedSurface.disjoint hmem
      (mem_iUnion.mpr ⟨S.inputIndex, hball⟩)

/-- Carrier equality for radial collar insertion along `radialContractionDiffeotopy`. -/
private theorem radial_collar_carrier_eq {src dst : FramedLink}
    (S : SphericalCobordism src dst) {δ : ℝ} (hδ : 0 < δ) (hδ_small : δ ≤ 1 / 8)
    (hchart_ball : ∀ {y : E4}, ‖y‖ < 1 + 2 * δ → S.filling.chart S.inputIndex y = (1 / 2 : ℝ) • y)
    (hcollar_ann : ∀ {z : E4}, 1 / 2 - δ < ‖z‖ → ‖z‖ < 1 / 2 + δ →
      S.filling.surface.f z = src.f z ∧
        (1 / 2 ≤ ‖z‖ → (z ∈ S.filling.surface.carrier ↔ z ∈ src.cone)))
    (hmiss_half : ∀ {z : E4}, ‖z‖ < 1 / 2 → z ∉ S.filling.surface.carrier)
    (z : E4) :
    (radialContractionDiffeotopy (c := Real.log 2)
      (a₁ := 1 / 2 + δ / 2) (b := 1 / 2 + 3 * δ / 4)
      (by linarith) (by linarith)).final.symm z ∈ S.filling.surface.carrier ↔
      z ∈ S.filling.surface.carrier ∪
        S.filling.chart S.inputIndex '' ((src.cone ∩ {y | 1 / 2 ≤ ‖y‖}) ∩ closedBall 0 1) := by
  set a : ℝ := 1 / 2 + δ / 4 with ha_def
  set a₁ : ℝ := 1 / 2 + δ / 2 with ha₁_def
  set b : ℝ := 1 / 2 + 3 * δ / 4 with hb_def
  let c : ℝ := Real.log 2
  have ha : 0 < a := by linarith
  have ha₁ : a < a₁ := by linarith
  have hb : a₁ < b := by linarith
  have hc : 0 < c := Real.log_pos one_lt_two
  have hexp : Real.exp (-c) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log two_pos]
    norm_num
  let Φ := radialContractionDiffeotopy (c := c) (ha.trans ha₁) hb
  change Φ.final.symm z ∈ S.filling.surface.carrier ↔ _
  by_cases hge_b : b ≤ ‖z‖
  · rw [radialContractionDiffeotopy_final_symm_eq_self (ha.trans ha₁) hb hge_b]
    refine (or_iff_left ?_).symm
    rintro ⟨y, ⟨-, hyb⟩, rfl⟩
    have hny : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.mp hyb
    have hch : S.filling.chart S.inputIndex y = (1 / 2 : ℝ) • y := hchart_ball (by linarith)
    rw [hch, norm_smul] at hge_b
    norm_num at hge_b
    linarith
  · push Not at hge_b
    have hsymm_lt_b : ‖Φ.final.symm z‖ < b :=
      radialContractionDiffeotopy_final_symm_norm_lt (ha.trans ha₁) hb hge_b
    by_cases hlt_q : ‖z‖ < 1 / 4
    · have hsymm_lt_half : ‖Φ.final.symm z‖ < 1 / 2 := by
        by_contra hge
        push Not at hge
        have hscale := radialContractionDiffeotopy_final_of_le ha ha₁ hb hc
          (show ‖(2 : ℝ) • z‖ ≤ a by rw [norm_smul]; norm_num; linarith)
        have h2z : Φ.final ((2 : ℝ) • z) = z := by
          rw [hscale, hexp, smul_smul]
          norm_num
        have hsymm_eq : Φ.final.symm z = (2 : ℝ) • z :=
          (congrArg Φ.final.symm h2z).symm.trans (Φ.final.symm_apply_apply _)
        rw [hsymm_eq, norm_smul] at hge
        norm_num at hge
        linarith
      refine iff_of_false (hmiss_half hsymm_lt_half) ?_
      rintro (hzS | ⟨y, ⟨⟨-, hyhalf⟩, hyb⟩, rfl⟩)
      · exact hmiss_half (by linarith) hzS
      · have hyhalf' : 1 / 2 ≤ ‖y‖ := hyhalf
        have hny : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.mp hyb
        have hch : S.filling.chart S.inputIndex y = (1 / 2 : ℝ) • y := hchart_ball (by linarith)
        rw [hch, norm_smul] at hlt_q
        norm_num at hlt_q
        linarith
    · push Not at hlt_q
      have hz0 : z ≠ 0 := norm_pos_iff.mp (by linarith : 0 < ‖z‖)
      obtain ⟨μ, hμ1, hμeq⟩ :=
        radialContractionDiffeotopy_final_symm_radial (ha.trans ha₁) hb hc hz0
      have hμpos : 0 < μ := zero_lt_one.trans_le hμ1
      have hsymm_ge_half : 1 / 2 ≤ ‖Φ.final.symm z‖ := by
        refine radialContractionDiffeotopy_final_symm_norm_ge ha ha₁ hb hc (by linarith) ?_
        rw [hexp]
        linarith
      have hlhs : Φ.final.symm z ∈ S.filling.surface.carrier ↔ z ∈ src.cone := by
        have hcol := (hcollar_ann (z := Φ.final.symm z) (by linarith) (by linarith)).2
          hsymm_ge_half
        rw [hcol, hμeq, src.smul_mem_cone μ hμpos z]
      rw [hlhs]
      by_cases hz_half : 1 / 2 ≤ ‖z‖
      · constructor
        · intro hzc
          exact .inl (((hcollar_ann (z := z) (by linarith) (by linarith)).2 hz_half).mpr hzc)
        · rintro (hzS | ⟨y, ⟨⟨hyc, -⟩, hyb⟩, rfl⟩)
          · exact ((hcollar_ann (z := z) (by linarith) (by linarith)).2 hz_half).mp hzS
          · have hny : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.mp hyb
            rw [hchart_ball (by linarith)]
            exact (src.smul_mem_cone (1 / 2) (by norm_num) y).mpr hyc
      · push Not at hz_half
        constructor
        · intro hzc
          refine .inr ⟨(2 : ℝ) • z, ⟨⟨(src.smul_mem_cone 2 two_pos z).mpr hzc, ?_⟩, ?_⟩, ?_⟩
          · change 1 / 2 ≤ ‖(2 : ℝ) • z‖
            rw [norm_smul]
            norm_num
            linarith
          · rw [mem_closedBall_zero_iff, norm_smul]
            norm_num
            linarith
          · rw [hchart_ball (by rw [norm_smul]; norm_num; linarith), smul_smul]
            norm_num
        · rintro (hzS | ⟨y, ⟨⟨hyc, -⟩, hyb⟩, rfl⟩)
          · exact (hmiss_half hz_half hzS).elim
          · have hny : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.mp hyb
            rw [hchart_ball (by linarith)]
            exact (src.smul_mem_cone (1 / 2) (by norm_num) y).mpr hyc

/-- **Radial collar insertion** (MWW l.1045–1076; F l.203–207, 1294–1302): substituting the
radial cylinder of the incoming link into any spherical cobordism produces a filling ambiently
isotopic to the labelled spherical cobordism itself, in the graft order. -/
theorem exists_radial_collar_subst {H : FramedLink → Type} {src dst : FramedLink}
    (S : SphericalCobordism src dst) (v w : H src) :
    ∃ G : BallFilling H dst,
      (S.labelled w).IsOrderedSubst S.inputIndex ((SphericalCobordism.radial src).labelled v) G ∧
        G.Isotopic (S.labelled v) := by
  obtain ⟨δ, hδ, hδ_small, hchart_ball, hcollar_ann, hmiss_half⟩ := exists_radial_collar_width S
  set a : ℝ := 1 / 2 + δ / 4 with ha_def
  set a₁ : ℝ := 1 / 2 + δ / 2 with ha₁_def
  set b : ℝ := 1 / 2 + 3 * δ / 4 with hb_def
  let c : ℝ := Real.log 2
  have ha : 0 < a := by linarith
  have ha₁ : a < a₁ := by linarith
  have hb : a₁ < b := by linarith
  have hc : 0 < c := Real.log_pos one_lt_two
  have hexp : Real.exp (-c) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log two_pos]
    norm_num
  let Φ := radialContractionDiffeotopy (c := c) (ha.trans ha₁) hb
  have hK : IsCompact (closedBall (0 : E4) b) := isCompact_closedBall 0 b
  have hfix (t : unitInterval) (y : E4) (hy : y ∉ closedBall (0 : E4) b) : Φ (t, y) = y :=
    radialContractionDiffeotopy_eq_self (ha.trans ha₁) hb t
      (le_of_not_ge fun h => hy (mem_closedBall_zero_iff.mpr h))
  have hmap : dst.toSurfaceData.IsMapOf Φ.final.toEquiv dst.toSurfaceData :=
    isMapOf_of_compactSupport dst Φ hK hfix
  let Fv : BallFilling H dst := S.labelled v
  let G : BallFilling H dst :=
    Fv.map Φ.final (Φ.isOrientationPreservingAt_final (by simp) stdOrientation) hmap
  have hGiso : G.Isotopic Fv :=
    ⟨Φ.symm, Equiv.refl _,
      (Filling.isotopicAlong_map_of_compactSupport Φ hK hfix hmap).symm⟩
  let inner : BallFilling H src := (SphericalCobordism.radial src).labelled v
  let outer : BallFilling H dst := S.labelled w
  have houter_n : outer.n = 1 := S.one
  have hG_n : G.n = 1 := S.one
  have hE : IsEmpty {j : Fin outer.n // j ≠ S.inputIndex} :=
    ⟨fun j => j.property (Fin.ext (by
      have h2 := j.val.isLt
      change j.val.val = 0
      omega))⟩
  let e : Fin G.n ≃ {j : Fin outer.n // j ≠ S.inputIndex} ⊕ Fin inner.n :=
    { toFun := fun _ => .inr ⟨0, Nat.zero_lt_one⟩
      invFun := fun s => s.elim (fun j => hE.elim j) (fun _ => S.inputIndex)
      left_inv := fun j => Fin.ext (by
        have h2 := j.isLt
        change (S.inputIndex : Fin S.filling.n).val = j.val
        simp only [inputIndex]
        omega)
      right_inv := fun s => by
        rcases s with j | k
        · exact hE.elim j
        · exact congrArg Sum.inr (Subsingleton.elim (α := Fin 1) ⟨0, Nat.zero_lt_one⟩ k) }
  refine ⟨G, ⟨e, ?_, fun j => hE.elim j, fun j => ?_, ?_, ?_, ?_⟩, hGiso⟩
  · intro i₁ i₂ hlt
    have hi₁ := i₁.isLt
    have hi₂ := i₂.isLt
    omega
  · refine ⟨rfl, ?_⟩
    refine eventually_of_mem (isOpen_ball.mem_nhdsSet.mpr (closedBall_subset_ball
      (show (1 : ℝ) < 1 + δ / 2 by linarith))) fun y hy => ?_
    have hny : ‖y‖ < 1 + δ / 2 := mem_ball_zero_iff.mp hy
    change Φ.final (S.filling.chart S.inputIndex y) =
      S.filling.chart S.inputIndex ((1 / 2 : ℝ) • y)
    have hch1 : S.filling.chart S.inputIndex y = (1 / 2 : ℝ) • y :=
      hchart_ball (by linarith)
    have hch2 : S.filling.chart S.inputIndex ((1 / 2 : ℝ) • y) =
        (1 / 2 : ℝ) • ((1 / 2 : ℝ) • y) := by
      refine hchart_ball ?_
      rw [norm_smul]
      norm_num
      linarith
    have hna : ‖(1 / 2 : ℝ) • y‖ ≤ a := by
      rw [norm_smul]
      norm_num
      linarith
    rw [hch1, hch2, radialContractionDiffeotopy_final_of_le ha ha₁ hb hc hna, hexp]
  · ext z
    simp only [G, Fv, Filling.map_surface, SurfaceData.mem_map_carrier,
      labelled, radial, Filling.radial]
    exact radial_collar_carrier_eq S hδ hδ_small hchart_ball hcollar_ann hmiss_half z
  · have hopen : IsOpen {z : E4 | 1 / 2 - δ / 2 < ‖z‖} :=
      isOpen_lt continuous_const continuous_norm
    have hsub : S.filling.surface.carrier ⊆ {z : E4 | 1 / 2 - δ / 2 < ‖z‖} := fun z hz => by
      by_contra hle
      have hle' : ‖z‖ ≤ 1 / 2 - δ / 2 := not_lt.mp hle
      exact hmiss_half (by linarith) hz
    refine eventually_of_mem (hopen.mem_nhdsSet.mpr hsub) fun z hz => ?_
    change S.filling.surface.f (Φ.final.symm z) = S.filling.surface.f z
    by_cases hge_b : b ≤ ‖z‖
    · rw [radialContractionDiffeotopy_final_symm_eq_self (ha.trans ha₁) hb hge_b]
    · push Not at hge_b
      have hz' : 1 / 2 - δ / 2 < ‖z‖ := hz
      have hz0 : z ≠ 0 := norm_pos_iff.mp (by linarith)
      obtain ⟨μ, hμ1, hμeq⟩ :=
        radialContractionDiffeotopy_final_symm_radial (ha.trans ha₁) hb hc hz0
      have hμpos : 0 < μ := zero_lt_one.trans_le hμ1
      have hsymm_lt_b : ‖Φ.final.symm z‖ < b :=
        radialContractionDiffeotopy_final_symm_norm_lt (ha.trans ha₁) hb hge_b
      have hsymm_ge : ‖z‖ ≤ ‖Φ.final.symm z‖ := by
        rw [hμeq, norm_smul, Real.norm_of_nonneg hμpos.le]
        exact le_mul_of_one_le_left (norm_nonneg z) hμ1
      have h1 := (hcollar_ann (z := z) (by linarith) (by linarith)).1
      have h2 := (hcollar_ann (z := Φ.final.symm z) (by linarith) (by linarith)).1
      rw [h2, h1, hμeq, src.f_smul μ hμpos z]
  · let U_in : Set E4 := {y : E4 | 1 / 2 - δ / 2 < ‖y‖ ∧ ‖y‖ < 1 + δ / 2}
    have hopen : IsOpen U_in :=
      (isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)
    have hsub : (src.cone ∩ {y | 1 / 2 ≤ ‖y‖}) ∩ closedBall 0 1 ⊆ U_in := fun y hy =>
      ⟨by linarith [show (1 / 2 : ℝ) ≤ ‖y‖ from hy.1.2],
        by linarith [mem_closedBall_zero_iff.mp hy.2]⟩
    refine eventually_of_mem (hopen.mem_nhdsSet.mpr hsub) fun y hy => ?_
    change S.filling.surface.f (Φ.final.symm (S.filling.chart S.inputIndex y)) = src.f y
    rw [hchart_ball (by linarith [hy.2])]
    let z : E4 := (1 / 2 : ℝ) • y
    have hnz : ‖z‖ = (1 / 2 : ℝ) * ‖y‖ := by
      simp [z, norm_smul]
    have hz_lt_b : ‖z‖ < b := by linarith [hy.2]
    have hsymm_lt_b : ‖Φ.final.symm z‖ < b :=
      radialContractionDiffeotopy_final_symm_norm_lt (ha.trans ha₁) hb hz_lt_b
    have hsymm_gt : 1 / 2 - δ / 2 < ‖Φ.final.symm z‖ := by
      refine radialContractionDiffeotopy_final_symm_norm_gt ha ha₁ hb hc (by linarith) ?_
      rw [hexp]
      linarith [hy.1]
    have hz0 : z ≠ 0 := norm_pos_iff.mp (by linarith [hy.1])
    obtain ⟨μ, hμ1, hμeq⟩ :=
      radialContractionDiffeotopy_final_symm_radial (ha.trans ha₁) hb hc hz0
    have hμpos : 0 < μ := zero_lt_one.trans_le hμ1
    have hcol := (hcollar_ann (z := Φ.final.symm z) (by linarith) (by linarith)).1
    rw [hcol, hμeq, src.f_smul μ hμpos z, src.f_smul (1 / 2) (by norm_num) y]

/-- Every spherical cobordism presents its own labelled filling via radial collar insertion
(MWW l.1045–1076; F l.203–207, 1294–1302). -/
theorem presentsBall_self {n : ℕ} {src dst : FramedLink}
    (S : SphericalCobordism src dst) (k : Fin n) :
    S.presentsBall
      ((SphericalCobordism.radial src).labelled (H := fun _ => Option (Fin n)) (some k))
      (S.labelled (some k)) := by
  obtain ⟨G, hs, hi⟩ := S.exists_radial_collar_subst (H := fun _ => Option (Fin n)) (some k) none
  exact presentsBall_of_labelledSubst S _ (S.labelled (some k)) G (hs.imp fun _ h => h.2) hi

/-- Align a single input ball chart inside the open unit ball with the standard radius-`1/2`
linear chart, via a compactly supported diffeotopy inside `ball 0 1`
(MWW l.1045–1076; F l.1294–1302). -/
theorem exists_aligned_of_oneInput_isInUnitBall {ℓ : FramedLink}
    (B : BallFilling (fun _ => Unit) ℓ) (hn : B.n = 1) (hB : B.IsInUnitBall) :
    ∃ (Φ : Diffeotopy (𝓡 4) ∞ E4)
      (hmap : ℓ.toSurfaceData.IsMapOf Φ.final.toEquiv ℓ.toSurfaceData),
      let B' := B.map Φ.final (Φ.isOrientationPreservingAt_final (by simp) stdOrientation) hmap
      B.IsotopicAlong B' Φ (Equiv.refl _) ∧ B'.IsInUnitBall ∧
        ∀ᶠ y in 𝓝ˢ (closedBall (0 : E4) 1),
          B'.chart ⟨0, by simp [B', hn]⟩ y = (1 / 2 : ℝ) • y := by
  let i₀ : Fin B.n := ⟨0, by omega⟩
  obtain ⟨U, hU_open, hU_sub, hU_inj, hU_loc⟩ := B.isBallChart i₀
  have hcont : ContinuousOn (B.chart i₀) U := fun y hy =>
    (hU_loc y hy).1.contMDiffAt.continuousAt.continuousWithinAt
  have hopenV : IsOpen (U ∩ B.chart i₀ ⁻¹' ball (0 : E4) 1) :=
    hcont.isOpen_inter_preimage hU_open isOpen_ball
  have hsubV : closedBall (0 : E4) 1 ⊆ U ∩ B.chart i₀ ⁻¹' ball (0 : E4) 1 := fun y hy =>
    ⟨hU_sub hy, hB.1 i₀ ⟨y, hy, rfl⟩⟩
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := exists_larger_ball hopenV hsubV
  set r : ℝ := min r₁ (3 / 2)
  have hr1 : 1 < r := lt_min hr₁ (by norm_num)
  have hr0 : 0 < r := zero_lt_one.trans hr1
  have hr_sub : ball (0 : E4) r ⊆ U ∩ B.chart i₀ ⁻¹' ball (0 : E4) 1 :=
    (ball_subset_ball (min_le_left _ _)).trans hr₁_sub
  let ρ := OpenPartialHomeomorph.univBall (0 : E4) r
  have hρ_local : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ ρ := fun y =>
    isLocalDiffeomorphAt_of_eqOn
      (Φ := PartialDiffeomorph.ofOpenPartialHomeomorph (n := ∞) ρ
        OpenPartialHomeomorph.contDiff_univBall.contDiffOn
        (by simpa [ρ, OpenPartialHomeomorph.univBall_target _ hr0] using
          (OpenPartialHomeomorph.contDiffOn_univBall_symm (c := (0 : E4)) (r := r))))
      (by simp [ρ]) (fun _ _ => by
        rw [PartialDiffeomorph.ofOpenPartialHomeomorph_toPartialEquiv]
        rfl)
  have hρ_mem (y : E4) : ρ y ∈ ball (0 : E4) r := by
    simpa [ρ, OpenPartialHomeomorph.univBall_target _ hr0] using
      ρ.map_source (by simp [ρ] : y ∈ ρ.source)
  have hρ_openEmb : IsOpenEmbedding ρ := ρ.isOpenEmbedding (by simp [ρ])
  have hf_local : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ (B.chart i₀ ∘ ρ) := fun y =>
    (hρ_local y).comp (hg := (hU_loc _ (hr_sub (hρ_mem y)).1).1)
  have hf_openEmb : IsOpenEmbedding (B.chart i₀ ∘ ρ) :=
    hf_local.isLocalHomeomorph.isOpenEmbedding_of_injective fun y z hyz =>
      hρ_openEmb.injective (hU_inj (hr_sub (hρ_mem y)).1 (hr_sub (hρ_mem z)).1 hyz)
  let f : SmoothEmbedding (𝓡 4) (𝓡 4) ∞ E4 E4 :=
    SmoothEmbedding.ofIsSmoothEmbedding (B.chart i₀ ∘ ρ)
      ⟨isImmersion_isLocalDiffeomorphAt_comp (f := id) hf_local Manifold.IsImmersion.id,
        hf_openEmb.isEmbedding⟩
  let β₂ : E4 → E4 := fun y => (1 / 2 : ℝ) • y
  have hg_local : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ (β₂ ∘ ρ) := fun y =>
    (hρ_local y).comp (hg := (scaleDiffeo (1 / 2) (by norm_num)).isLocalDiffeomorph (ρ y))
  have hg_openEmb : IsOpenEmbedding (β₂ ∘ ρ) :=
    hg_local.isLocalHomeomorph.isOpenEmbedding_of_injective fun y z hyz =>
      hρ_openEmb.injective ((scaleDiffeo (1 / 2) (by norm_num)).injective hyz)
  let g : SmoothEmbedding (𝓡 4) (𝓡 4) ∞ E4 E4 :=
    SmoothEmbedding.ofIsSmoothEmbedding (β₂ ∘ ρ)
      ⟨isImmersion_isLocalDiffeomorphAt_comp (f := id) hg_local Manifold.IsImmersion.id,
        hg_openEmb.isEmbedding⟩
  have hf_coe : (f : E4 → E4) = B.chart i₀ ∘ ρ := SmoothEmbedding.coe_ofIsSmoothEmbedding _ _
  have hg_coe : (g : E4 → E4) = β₂ ∘ ρ := SmoothEmbedding.coe_ofIsSmoothEmbedding _ _
  have hfU : range f ⊆ ball (0 : E4) 1 := by
    rintro _ ⟨y, rfl⟩
    rw [hf_coe]
    exact (hr_sub (hρ_mem y)).2
  have hgU : range g ⊆ ball (0 : E4) 1 := by
    rintro _ ⟨y, rfl⟩
    have hny : ‖ρ y‖ < r := mem_ball_zero_iff.mp (hρ_mem y)
    have hrle : r ≤ 3 / 2 := min_le_right _ _
    rw [hg_coe, Function.comp_apply, mem_ball_zero_iff]
    change ‖(1 / 2 : ℝ) • ρ y‖ < 1
    rw [norm_smul]
    norm_num
    linarith
  have hρ_cont : ContMDiff (𝓡 4) (𝓡 4) 1 ρ := (hρ_local.contMDiff).of_le (by simp)
  have hρ_inv : ∀ y, (mfderiv (𝓡 4) (𝓡 4) ρ y).IsInvertible := fun y =>
    (hρ_local y).isInvertible_mfderiv (by simp)
  let oρ := stdOrientation.pullback hρ_cont hρ_inv stdOrientation.card_eq
  have hρ_op : oρ.IsOrientationPreservingAt stdOrientation ρ 0 :=
    Manifold.Orientation.isOrientationPreservingAt_pullback stdOrientation hρ_cont hρ_inv
      stdOrientation.card_eq 0
  have hf_op : oρ.IsOrientationPreservingAt stdOrientation f 0 := by
    rw [hf_coe]
    exact ((hU_loc (ρ 0) (hr_sub (hρ_mem 0)).1).2).comp hρ_op
  have hg_op : oρ.IsOrientationPreservingAt stdOrientation g 0 := by
    rw [hg_coe]
    exact (isOrientationPreservingAt_scaleDiffeo (1 / 2) (by norm_num) (ρ 0)).comp hρ_op
  set r₀ : ℝ := (1 + r) / 2 with hr₀_def
  have hr₀1 : 1 < r₀ := by linarith
  have hr₀r : r₀ < r := by linarith
  let A : Set E4 := ρ.symm '' closedBall (0 : E4) r₀
  have hA : IsCompact A :=
    (isCompact_closedBall (0 : E4) r₀).image_of_continuousOn
      ((OpenPartialHomeomorph.continuousOn_univBall_symm (0 : E4) r).mono
        (closedBall_subset_ball hr₀r))
  obtain ⟨Φ, K, hK, hKU, hfix, hΦ⟩ :=
    SmoothEmbedding.exists_diffeotopy_eqOn_of_isOrientationPreservingAt_of_range_subset
      isOpen_ball (convex_ball (0 : E4) 1).isPreconnected f g hfU hgU oρ stdOrientation
      hf_op hg_op hA
  have hmap : ℓ.toSurfaceData.IsMapOf Φ.final.toEquiv ℓ.toSurfaceData :=
    isMapOf_of_compactSupport ℓ Φ hK hfix
  let B' := B.map Φ.final (Φ.isOrientationPreservingAt_final (by simp) stdOrientation) hmap
  have hB'_n : B'.n = 1 := hn
  have hchart_eq : ∀ᶠ y in 𝓝ˢ (closedBall (0 : E4) 1),
      B'.chart i₀ y = (1 / 2 : ℝ) • y := by
    refine eventually_of_mem (isOpen_ball.mem_nhdsSet.mpr (closedBall_subset_ball hr₀1))
      fun y hy => ?_
    have hyc : y ∈ closedBall (0 : E4) r₀ := ball_subset_closedBall hy
    have hyt : y ∈ ρ.target := by
      simpa [ρ, OpenPartialHomeomorph.univBall_target _ hr0] using closedBall_subset_ball hr₀r hyc
    have hEq := hΦ ⟨y, hyc, rfl⟩
    simp only [Function.comp_apply, hf_coe, hg_coe, β₂] at hEq
    simpa only [B', Filling.map_chart, Function.comp_apply, ρ.right_inv hyt] using hEq
  obtain ⟨s, hs, hKs⟩ := exists_lt_subset_ball hK.isClosed hKU
  have hB'_unit : B'.IsInUnitBall := by
    obtain ⟨_, a, ha, hcone⟩ := hB
    refine ⟨fun j => ?_, max s a, max_lt hs ha, fun y hy => ?_⟩
    · have hj : j = i₀ := Fin.ext (by
        have hjlt := j.isLt
        change j.val = 0
        omega)
      subst hj
      rintro _ ⟨y, hy, rfl⟩
      rw [hchart_eq.self_of_nhdsSet y hy]
      exact halfBall_subset (by norm_num) ⟨y, hy, rfl⟩
    · have hyK : y ∉ K := fun hm =>
        (not_lt_of_ge ((le_max_left _ _).trans hy)) (mem_ball_zero_iff.mp (hKs hm))
      have hsymm : Φ.final.symm y = y := by
        have h1 : Φ.final y = y := (Φ.final_apply y).trans (hfix 1 y hyK)
        exact (congrArg Φ.final.symm h1).symm.trans (Φ.final.symm_apply_apply y)
      simp only [B', Filling.map_surface, SurfaceData.map_f, SurfaceData.mem_map_carrier]
      change B.surface.f (Φ.final.symm y) = ℓ.f y ∧
        (Φ.final.symm y ∈ B.surface.carrier ↔ y ∈ ℓ.cone)
      rw [hsymm]
      exact hcone y ((le_max_right _ _).trans hy)
  exact ⟨Φ, hmap, Filling.isotopicAlong_map_of_compactSupport Φ hK hfix hmap, hB'_unit, hchart_eq⟩

/-- **Normalized one-input exterior** (MWW l.1045–1076; F l.203–207, 1294–1302): a one-input
ball filling in the unit ball admits a spherical cobordism from its input link whose radial
collar substitution recovers the original tagged filling up to ambient isotopy. -/
theorem exists_oneInput_exterior_of_isInUnitBall {ℓ : FramedLink}
    (B : BallFilling (fun _ => Unit) ℓ) (hn : B.n = 1) (hB : B.IsInUnitBall) :
    ∃ S : SphericalCobordism (B.link ⟨0, by omega⟩) ℓ,
      S.presentsBall
        ((SphericalCobordism.radial (B.link ⟨0, by omega⟩)).labelled
          (H := fun _ => Option (Fin B.n)) (some ⟨0, by omega⟩))
        { B with label := fun i => some i } := by
  obtain ⟨Φ, hmap, hiso, hunit, hchart⟩ := exists_aligned_of_oneInput_isInUnitBall B hn hB
  let B' := B.map Φ.final (Φ.isOrientationPreservingAt_final (by simp) stdOrientation) hmap
  let S : SphericalCobordism (B.link ⟨0, by omega⟩) ℓ :=
    { filling := B'
      one := hn
      input := rfl
      input_chart := hchart
      inUnitBall := hunit }
  let i₀ : Fin B.n := ⟨0, by omega⟩
  obtain ⟨G, hsubst, hG⟩ := S.presentsBall_self i₀
  have hS_iso : (S.labelled (some i₀)).Isotopic
      ({ B' with label := fun i => some i } : BallFilling (fun _ => Option (Fin B.n)) ℓ) := by
    refine ⟨Diffeotopy.refl (𝓡 4) ∞ E4, Equiv.refl _,
      ⟨∅, isCompact_empty, fun _ _ _ => Diffeotopy.refl_apply _⟩, fun i => ?_,
      fun _ => Eventually.of_forall fun _ => by
        simp only [Diffeotopy.final_refl, Diffeomorph.coe_refl, id_eq]
        rfl,
      by simp [Diffeotopy.final_refl, S, labelled],
      Eventually.of_forall fun _ => by simp [Diffeotopy.final_refl, S, labelled]⟩
    have hn' : (S.labelled (H := fun _ => Option (Fin B.n)) (some i₀)).n = 1 := S.one
    have hi : i = i₀ := Fin.ext (by
      have hilt := i.isLt
      change i.val = 0
      omega)
    subst hi
    rfl
  have hB'B : ({ B' with label := fun i => some i } :
      BallFilling (fun _ => Option (Fin B.n)) ℓ).Isotopic
      { B with label := fun i => some i } := by
    let F : BallFilling (fun _ => Option (Fin B.n)) ℓ := { B with label := fun i => some i }
    let F' : BallFilling (fun _ => Option (Fin B.n)) ℓ := { B' with label := fun i => some i }
    have hm : F.IsotopicAlong F' Φ (Equiv.refl _) :=
      ⟨hiso.1, fun _ => rfl, hiso.2.2.1, hiso.2.2.2.1, hiso.2.2.2.2⟩
    exact ⟨Φ.symm, Equiv.refl _, hm.symm⟩
  exact ⟨S, G, hsubst, (hG.trans hS_iso).trans hB'B⟩

/-- **One-input exterior without unit-ball hypothesis** (MWW l.1045–1076; F l.203–207,
1294–1302): given any one-input ball filling `B` (`hn : B.n = 1`), without assuming
`B.IsInUnitBall`, there exists a spherical cobordism from its input link whose radial collar
substitution recovers the tagged filling up to ambient isotopy. -/
theorem exists_oneInput_exterior {ℓ : FramedLink} (B : BallFilling (fun _ => Unit) ℓ)
    (hn : B.n = 1) :
    ∃ S : SphericalCobordism (B.link ⟨0, by omega⟩) ℓ,
      S.presentsBall
        ((SphericalCobordism.radial (B.link ⟨0, by omega⟩)).labelled
          (H := fun _ => Option (Fin B.n)) (some ⟨0, by omega⟩))
        { B with label := fun i => some i } := by
  obtain ⟨Φ, hmap, hiso, hunit⟩ := B.exists_radial_normalization
  let B' := B.map Φ.final (Φ.isOrientationPreservingAt_final (by simp) stdOrientation) hmap
  obtain ⟨S, G, hsubst, hG⟩ := exists_oneInput_exterior_of_isInUnitBall B' hn hunit
  let F : BallFilling (fun _ => Option (Fin B.n)) ℓ := { B with label := fun i => some i }
  let F' : BallFilling (fun _ => Option (Fin B.n)) ℓ := { B' with label := fun i => some i }
  have hFiso : F'.Isotopic F := by
    have hm : F.IsotopicAlong F' Φ (Equiv.refl _) :=
      ⟨hiso.1, fun _ => rfl, hiso.2.2.1, hiso.2.2.2.1, hiso.2.2.2.2⟩
    exact ⟨Φ.symm, Equiv.refl _, hm.symm⟩
  exact ⟨S, G, hsubst, hG.trans hFiso⟩

end ExoticS4.Movie.SphericalCobordism

namespace ExoticS4.ClosedDiskMovies

open Gl2.Tangle Movie

/-- The split union of a single incoming link is that link itself
(MWW l.1045–1076; F l.203–207). -/
def oneInputInputs (links : Fin 1 → FramedLink) : FramedLink := links 0

/-- Choose the nullary exterior for any nullary ball filling, without assuming `B.IsInUnitBall`
(MWW l.1070–1076; F l.1294–1302). -/
def nullaryExteriorUnnormalized {ℓ : FramedLink} (B : BallFilling (fun _ => Unit) ℓ)
    (hn : B.n = 0) : SphericalCobordism FramedLink.empty ℓ :=
  (SphericalCobordism.exists_nullary_exterior_unnormalized B hn).choose

/-- Gluing the empty split ball into the unnormalized nullary exterior recovers the original
tagged filling up to ambient isotopy (MWW l.1070–1076; F l.1294–1302). -/
theorem nullaryExteriorUnnormalized_presents {ℓ : FramedLink} (B : BallFilling (fun _ => Unit) ℓ)
    (hn : B.n = 0) :
    (nullaryExteriorUnnormalized B hn).presentsBall
      (Filling.emptyBall (fun _ => Option (Fin B.n)))
      { B with label := fun i => some i } :=
  (SphericalCobordism.exists_nullary_exterior_unnormalized B hn).choose_spec

/-- Choose the spherical cobordism exterior of an arbitrary one-input ball filling
(MWW l.1045–1076; F l.203–207, 1294–1302). -/
def oneInputExterior {ℓ : FramedLink} (B : BallFilling (fun _ => Unit) ℓ)
    (hn : B.n = 1) : SphericalCobordism (B.link ⟨0, by omega⟩) ℓ :=
  (SphericalCobordism.exists_oneInput_exterior B hn).choose

/-- Gluing the radial one-input split ball into `oneInputExterior` recovers the original tagged
filling up to ambient isotopy (MWW l.1045–1076; F l.203–207, 1294–1302). -/
theorem oneInputExterior_presents {ℓ : FramedLink} (B : BallFilling (fun _ => Unit) ℓ)
    (hn : B.n = 1) :
    (oneInputExterior B hn).presentsBall
      ((SphericalCobordism.radial (B.link ⟨0, by omega⟩)).labelled
        (H := fun _ => Option (Fin B.n)) (some ⟨0, by omega⟩))
      { B with label := fun i => some i } :=
  (SphericalCobordism.exists_oneInput_exterior B hn).choose_spec

/-- Presentation of any one-input ball filling directly in terms of `oneInputInner`
(MWW l.1045–1076; F l.203–207, 1294–1302). -/
theorem oneInputExterior_presents_oneInputInner {ℓ : FramedLink}
    (B : BallFilling (fun _ => Unit) ℓ) (hn : B.n = 1) :
    (oneInputExterior B hn).presentsBall
      ((oneInputInner (B.link ∘ finCongr hn.symm)).mapLabels
        fun _ o => o.map (finCongr hn.symm))
      { B with label := fun i => some i } := by
  exact oneInputExterior_presents B hn

end ExoticS4.ClosedDiskMovies
