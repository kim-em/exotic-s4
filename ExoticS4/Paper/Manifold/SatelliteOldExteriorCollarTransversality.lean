import ExoticS4.Paper.Manifold.SatelliteExpandedMarkedAnnulusFromTransverseCollars

/-!
# Transversality forced by the old exterior comparison

The center curves of an old embedded cylinder are determined by its
one-sided exterior formulas. Its middle image fills their graph annulus,
so the adjacent exterior lies on the appropriate side of each graph.
The derivative along the signed collar depth is strictly positive
(X, lines 652–656 and 864–883).
-/

open TauCeti Function Set Filter Topology Manifold
open scoped ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.SignedDepth

private abbrev Cylinder := Circle × ℝ
private abbrev CylinderModel := (𝓡 1).prod 𝓘(ℝ)
private abbrev CircleDiff := Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle
private abbrev CylinderDiff := Cylinder ≃ₘ⟮CylinderModel, CylinderModel⟯ Cylinder
private abbrev Plane := ℝ × ℝ
private abbrev Flat := 𝓘(ℝ, Plane)
private abbrev OpenBand (a b : ℝ) : Set Cylinder := Prod.snd ⁻¹' Ioo a b

open private transverseCenterDepth_smooth derivative_along_collar from
  ExoticS4.Paper.Manifold.SatelliteSmoothAnnulusFromTransverseCollars
open private centralCylinderCollarLift_local centralCylinderCollarLift_center relativePhase from
  ExoticS4.Paper.Manifold.SatelliteCentralCylinderCollarLift
open private isOpen_image_openBand isOpenEmbedding_restrict_openBand image_cylinderBandInterior from
  ExoticS4.Paper.Manifold.SatelliteExpandedGraphAnnulusExactExterior

private theorem collar_center_eq_depthGraph {C : Cylinder → Cylinder} {e : CircleDiff}
    (he : ∀ w, (C (w, 0)).1 = e w) (w : Circle) :
    C (w, 0) = (e w, transverseCenterDepth C e (e w)) := by
  refine Prod.ext (he w) ?_
  simp only [transverseCenterDepth, Diffeomorph.symm_apply_apply]

private def flattenCenterGraph (e : CircleDiff) {G : Circle → ℝ}
    (hG : ContMDiff (𝓡 1) 𝓘(ℝ) ∞ G) : CylinderDiff where
  toEquiv := {
    toFun := fun q ↦ (e.symm q.1, q.2 - G q.1)
    invFun := fun q ↦ (e q.1, q.2 + G (e q.1))
    left_inv := fun q ↦ Prod.ext (e.apply_symm_apply q.1) (by simp)
    right_inv := fun q ↦ Prod.ext (e.symm_apply_apply q.1) (by simp) }
  contMDiff_toFun := (e.symm.contMDiff.comp contMDiff_fst).prodMk
    (contMDiff_snd.sub (hG.comp contMDiff_fst))
  contMDiff_invFun := (e.contMDiff.comp contMDiff_fst).prodMk
    (contMDiff_snd.add (hG.comp (e.contMDiff.comp contMDiff_fst)))

private theorem centralFixingCylinder_depth_deriv_ne_zero {K : Cylinder → Cylinder}
    (hK : ∀ w : Circle, IsLocalDiffeomorphAt CylinderModel CylinderModel ∞ K (w, 0))
    (hfix : ∀ w : Circle, K (w, 0) = (w, 0)) (w : Circle) :
    deriv (fun t : ℝ ↦ (K (w, t)).2) 0 ≠ 0 := by
  obtain ⟨⟨x, t⟩, hw⟩ := cylinderProjection_surjective (w, 0)
  have ht : t = 0 := congrArg Prod.snd hw
  subst t
  let L := centralCylinderCollarLift K
  have hl : IsLocalDiffeomorphAt Flat Flat ∞ L (x, 0) := by
    apply centralCylinderCollarLift_local
    · rw [hw]
      exact hK w
    · rw [hw]
      simp [relativePhase, hfix]
  let D := fderiv ℝ L (x, 0)
  have hD : Injective D := by
    have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
    have hi : Injective (mfderiv Flat Flat L (x, 0)) := by
      rw [← hl.mfderivToContinuousLinearEquiv_coe hn]
      exact (hl.mfderivToContinuousLinearEquiv hn).injective
    rw [mfderiv_eq_fderiv] at hi
    exact hi
  have hd : DifferentiableAt ℝ L (x, 0) := (hl.contMDiffAt.contDiffAt).differentiableAt (by simp)
  have hline₀ : HasDerivAt (fun s : ℝ ↦ (s, (0 : ℝ))) ((1, 0) : Plane) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x 0)
  have hline₁ : HasDerivAt (fun s : ℝ ↦ (x, s)) ((0, 1) : Plane) 0 :=
    (hasDerivAt_const 0 x).prodMk (hasDerivAt_id 0)
  have hx : HasDerivAt (L ∘ fun s : ℝ ↦ (s, 0)) (D (1, 0)) x :=
    hd.hasFDerivAt.comp_hasDerivAt x hline₀
  have hD₀ : D (1, 0) = (1, 0) :=
    hx.unique (hline₀.congr_of_eventuallyEq
      (Eventually.of_forall (centralCylinderCollarLift_center hfix)))
  have hdy : HasDerivAt (fun s : ℝ ↦ (L (x, s)).2) (D (0, 1)).2 0 :=
    (hd.hasFDerivAt.comp_hasDerivAt 0 hline₁).snd
  have hval (s : ℝ) : (K (w, s)).2 = (L (x, s)).2 := by
    have hangle : (cylinderProjection (x, 0)).1 = w := congrArg Prod.fst hw
    have hs : cylinderProjection (x, s) = (w, s) := Prod.ext hangle rfl
    rw [← hs]
    exact (congrArg Prod.snd (centralCylinderCollarLift_projection K (x, s))).symm
  have hder := hdy.congr_of_eventuallyEq (Eventually.of_forall hval)
  intro hzero
  have hDy : (D (0, 1)).2 = 0 := hder.deriv.symm.trans hzero
  let v := (D (0, 1)).1
  have hDv : D (v, 0) = (v, 0) := by
    have hv : (v, 0) = v • ((1, 0) : Plane) := by ext <;> simp
    calc
      D (v, 0) = D (v • ((1, 0) : Plane)) := congrArg D hv
      _ = (v, 0) := by rw [map_smul, hD₀, ← hv]
  have hy : D (0, 1) = (v, 0) := Prod.ext rfl hDy
  have hEq : ((0, 1) : Plane) = (v, 0) := hD (hy.trans hDv.symm)
  exact one_ne_zero (congrArg Prod.snd hEq)

/-- Given a smooth locally invertible cylinder collar whose central angular
parametrization is a circle diffeomorphism, its derivative normal to the
central depth graph is nonzero.
(X, §2.2, lines 652–656; §2.4, lines 864–883). -/
theorem collarRelativeDepth_deriv_ne_zero {C : Cylinder → Cylinder} (e : CircleDiff)
    (hC : ∀ w : Circle, IsLocalDiffeomorphAt CylinderModel CylinderModel ∞ C (w, 0))
    (he : ∀ w : Circle, (C (w, 0)).1 = e w) (w : Circle) :
    deriv (collarRelativeDepth (transverseCenterDepth C e) C w) 0 ≠ 0 := by
  let N := flattenCenterGraph e (transverseCenterDepth_smooth e hC)
  let K := N ∘ C
  have hK (v : Circle) : IsLocalDiffeomorphAt CylinderModel CylinderModel ∞ K (v, 0) :=
    (hC v).comp (hg := N.isLocalDiffeomorph (C (v, 0)))
  have hfix (v : Circle) : K (v, 0) = (v, 0) := by
    change N (C (v, 0)) = (v, 0)
    rw [collar_center_eq_depthGraph he]
    exact Prod.ext (e.symm_apply_apply v) (sub_self _)
  exact centralFixingCylinder_depth_deriv_ne_zero hK hfix w

private theorem nonneg_deriv_of_left_nonpos {f : ℝ → ℝ} (hd : DifferentiableAt ℝ f 0)
    (h0 : f 0 = 0) (h : ∀ᶠ t in 𝓝[<] (0 : ℝ), f t ≤ 0) : 0 ≤ deriv f 0 := by
  apply ge_of_tendsto hd.hasDerivAt.tendsto_slope_zero_left
  filter_upwards [h, self_mem_nhdsWithin] with t ht ht0
  have hn : t ≤ 0 := le_of_lt (show t < 0 from ht0)
  simpa only [smul_eq_mul, zero_add, h0, sub_zero] using
    mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr hn) ht

private theorem nonneg_deriv_of_right_nonneg {f : ℝ → ℝ} (hd : DifferentiableAt ℝ f 0)
    (h0 : f 0 = 0) (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ f t) : 0 ≤ deriv f 0 := by
  apply ge_of_tendsto hd.hasDerivAt.tendsto_slope_zero_right
  filter_upwards [h, self_mem_nhdsWithin] with t ht ht0
  have hn : 0 ≤ t := le_of_lt (show 0 < t from ht0)
  simpa only [smul_eq_mul, zero_add, h0, sub_zero] using mul_nonneg (inv_nonneg.mpr hn) ht

private theorem centerGraph_range {C : Cylinder → Cylinder} {e : CircleDiff}
    (he : ∀ w, (C (w, 0)).1 = e w) :
    range (fun w : Circle ↦ C (w, 0)) =
      range (fun w : Circle ↦ (w, transverseCenterDepth C e w)) := by
  ext y
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨e w, (collar_center_eq_depthGraph he w).symm⟩
  · rintro ⟨w, rfl⟩
    obtain ⟨v, rfl⟩ := e.surjective w
    exact ⟨v, collar_center_eq_depthGraph he v⟩

private theorem ordered_centerDepths {C₀ C₁ : Cylinder → Cylinder} {e₀ e₁ : CircleDiff}
    (he₀ : ∀ w, (C₀ (w, 0)).1 = e₀ w) (he₁ : ∀ w, (C₁ (w, 0)).1 = e₁ w)
    (hA : Continuous (transverseCenterDepth C₀ e₀)) (hB : Continuous (transverseCenterDepth C₁ e₁))
    (hdis : Disjoint (range (fun w : Circle ↦ C₀ (w, 0))) (range (fun w : Circle ↦ C₁ (w, 0))))
    (horder : ∃ w, transverseCenterDepth C₀ e₀ w < transverseCenterDepth C₁ e₁ w) :
    ∀ w, transverseCenterDepth C₀ e₀ w < transverseCenterDepth C₁ e₁ w := by
  rw [centerGraph_range he₀, centerGraph_range he₁] at hdis
  let Δ := fun w ↦ transverseCenterDepth C₁ e₁ w - transverseCenterDepth C₀ e₀ w
  have hn (w) : Δ w ≠ 0 := by
    intro h
    have he : transverseCenterDepth C₁ e₁ w = transverseCenterDepth C₀ e₀ w := sub_eq_zero.mp h
    exact disjoint_left.mp hdis (mem_range_self w) ⟨w, Prod.ext rfl he⟩
  obtain ⟨w, hw⟩ := horder
  intro v
  have hv : 0 < Δ v := (isPreconnected_univ (α := Circle)).lt_of_ne (hB.sub hA).continuousOn
    (fun z _ ↦ hn z) ⟨w, mem_univ w, sub_pos.mpr hw⟩ (mem_univ v)
  exact sub_pos.mp hv

/-- Given an open cylinder embedding with exact one-sided agreement with two
smooth exterior collars, disjoint central graphs and an ordering at one
angle, the embedding determines both central curves and forces positive
normal derivatives for the collars.
(X, §2.2, lines 652–656; §2.4, lines 864–883). -/
theorem oldCylinder_exteriorCollars_transverse {O C₀ C₁ : Cylinder → Cylinder}
    {R₀ R₁ : ℝ} (hR₀ : 0 < R₀) (hR₁ : 0 < R₁)
    (hO : IsOpenEmbedding (fun q : OpenBand (-R₀) (1 + R₁) ↦ O q.val))
    (e₀ e₁ : CircleDiff)
    (hC₀ : ∀ w : Circle, IsLocalDiffeomorphAt CylinderModel CylinderModel ∞ C₀ (w, 0))
    (hC₁ : ∀ w : Circle, IsLocalDiffeomorphAt CylinderModel CylinderModel ∞ C₁ (w, 0))
    (he₀ : ∀ w : Circle, (C₀ (w, 0)).1 = e₀ w)
    (he₁ : ∀ w : Circle, (C₁ (w, 0)).1 = e₁ w)
    (hdis : Disjoint (range (fun w : Circle ↦ C₀ (w, 0))) (range (fun w : Circle ↦ C₁ (w, 0))))
    (horder : ∃ w, transverseCenterDepth C₀ e₀ w < transverseCenterDepth C₁ e₁ w)
    (hOld₀ : EqOn O C₀ (OpenBand (-R₀) 0))
    (hOld₁ : EqOn O (fun q ↦ C₁ (q.1, q.2 - 1)) (OpenBand 1 (1 + R₁))) :
    let A := transverseCenterDepth C₀ e₀
    let B := transverseCenterDepth C₁ e₁
    (∀ w : Circle, O (w, 0) = C₀ (w, 0) ∧ O (w, 1) = C₁ (w, 0)) ∧
      O '' ClosedCylinderBand 0 1 = closedGraphAnnulus A B ∧
      O '' OpenBand 0 1 = openGraphAnnulus A B ∧
      (∀ w, ∀ᶠ t in 𝓝[<] (0 : ℝ), collarRelativeDepth A C₀ w t < 0) ∧
      (∀ w, ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < collarRelativeDepth B C₁ w t) ∧
      (∀ w, 0 < deriv (collarRelativeDepth A C₀ w) 0) ∧
      (∀ w, 0 < deriv (collarRelativeDepth B C₁ w) 0) := by
  let V := OpenBand (-R₀) (1 + R₁)
  let R := ClosedCylinderBand (0 : ℝ) 1
  let A := transverseCenterDepth C₀ e₀
  let B := transverseCenterDepth C₁ e₁
  have hRV : R ⊆ V := fun q hq ↦ ⟨by linarith [hq.1], by linarith [hq.2]⟩
  have hOV : ContinuousOn O V := continuousOn_iff_continuous_domRestrict.mpr hO.continuous
  have hcont {q : Cylinder} (hq : q ∈ V) : ContinuousAt O q :=
    hOV.continuousAt ((isOpen_Ioo.preimage continuous_snd).mem_nhds hq)
  have hcenter₀ (w : Circle) : O (w, 0) = C₀ (w, 0) := by
    have hq : (w, (0 : ℝ)) ∈ R := ⟨le_rfl, zero_le_one⟩
    have hline : Continuous (fun t : ℝ ↦ (w, t)) := continuous_const.prodMk continuous_id
    refine tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[<] (0 : ℝ))
      (((hcont (hRV hq)).comp hline.continuousAt).continuousWithinAt)
      (((hC₀ w).contMDiffAt.continuousAt.comp hline.continuousAt).continuousWithinAt) ?_
    filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr hR₀)] with t ht
    exact hOld₀ ht
  have hcenter₁ (w : Circle) : O (w, 1) = C₁ (w, 0) := by
    have hq : (w, (1 : ℝ)) ∈ R := ⟨zero_le_one, le_rfl⟩
    have hline : Continuous (fun t : ℝ ↦ (w, t)) := continuous_const.prodMk continuous_id
    have hline' : Continuous (fun t : ℝ ↦ (w, t - 1)) :=
      continuous_const.prodMk (continuous_id.sub continuous_const)
    have hC : ContinuousAt C₁ (w, (1 : ℝ) - 1) := by
      simpa only [sub_self] using (hC₁ w).contMDiffAt.continuousAt
    have hlineAt : ContinuousAt (fun t : ℝ ↦ (w, t - 1)) 1 := hline'.continuousAt
    have hcAt : ContinuousAt (fun t : ℝ ↦ C₁ (w, t - 1)) 1 :=
      ContinuousAt.comp' (f := fun t : ℝ ↦ (w, t - 1)) (x := 1) hC hlineAt
    have ht : Tendsto (fun t : ℝ ↦ C₁ (w, t - 1)) (𝓝[>] 1) (𝓝 (C₁ (w, 1 - 1))) :=
      hcAt.continuousWithinAt
    have ht' : Tendsto (fun t : ℝ ↦ C₁ (w, t - 1)) (𝓝[>] 1) (𝓝 (C₁ (w, 0))) := by
      simpa only [sub_self] using ht
    refine tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[>] (1 : ℝ))
      (((hcont (hRV hq)).comp hline.continuousAt).continuousWithinAt) ht' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (1 : ℝ) < 1 + R₁ by linarith)] with t ht
    exact hOld₁ ht
  have hA := transverseCenterDepth_smooth e₀ hC₀
  have hB := transverseCenterDepth_smooth e₁ hC₁
  have hAB : ∀ w, A w < B w :=
    ordered_centerDepths he₀ he₁ hA.continuous hB.continuous hdis horder
  have hEmbed : IsEmbedding (fun q : R ↦ O q.val) :=
    hO.isEmbedding.comp (IsEmbedding.inclusion hRV)
  have hOpen : IsOpen (O '' OpenBand 0 1) :=
    isOpen_image_openBand (isOpenEmbedding_restrict_openBand
      (fun _ hq ↦ hRV (Ioo_subset_Icc_self hq)) hO)
  have hOpen' : IsOpen ((fun q : R ↦ O q.val) '' CylinderBandInterior 0 1) :=
    (image_cylinderBandInterior O).symm ▸ hOpen
  have h₀ : range (fun w : Circle ↦ O (w, 0)) = range (fun w : Circle ↦ (w, A w)) := by
    simpa only [hcenter₀] using centerGraph_range he₀
  have h₁ : range (fun w : Circle ↦ O (w, 1)) = range (fun w : Circle ↦ (w, B w)) := by
    simpa only [hcenter₁] using centerGraph_range he₁
  obtain ⟨hClosed, hInterior, _⟩ := cylinderBand_image_eq_graphAnnulus zero_le_one
    (fun q : R ↦ O q.val) hEmbed hOpen' hA.continuous hB.continuous hAB h₀ h₁
  have hImage : O '' R = closedGraphAnnulus A B := by
    rw [← range_domRestrict]
    exact hClosed
  have hOutside (q : Cylinder) (hq : q ∈ V) (hn : q ∉ R) :
      O q ∉ closedGraphAnnulus A B := by
    rw [← hImage]
    rintro ⟨p, hp, he⟩
    have he' : (⟨p, hRV hp⟩ : V) = ⟨q, hq⟩ := hO.injective he
    have hpq : p = q := congrArg Subtype.val he'
    exact hn (hpq ▸ hp)
  have hd₀ (w : Circle) : DifferentiableAt ℝ (collarRelativeDepth A C₀ w) 0 :=
    derivative_along_collar w (hC₀ w) (contMDiff_snd.sub (hA.comp contMDiff_fst))
  have hd₁ (w : Circle) : DifferentiableAt ℝ (collarRelativeDepth B C₁ w) 0 :=
    derivative_along_collar w (hC₁ w) (contMDiff_snd.sub (hB.comp contMDiff_fst))
  have hzero₀ (w : Circle) : collarRelativeDepth A C₀ w 0 = 0 := by
    unfold collarRelativeDepth
    rw [collar_center_eq_depthGraph he₀]
    exact sub_self _
  have hzero₁ (w : Circle) : collarRelativeDepth B C₁ w 0 = 0 := by
    unfold collarRelativeDepth
    rw [collar_center_eq_depthGraph he₁]
    exact sub_self _
  have hsign₀ (w : Circle) : ∀ᶠ t in 𝓝[<] (0 : ℝ), collarRelativeDepth A C₀ w t < 0 := by
    have hd := derivative_along_collar w (hC₀ w)
      (contMDiff_snd.sub (hB.comp contMDiff_fst))
    have hgap : collarRelativeDepth B C₀ w 0 < 0 := by
      unfold collarRelativeDepth
      rw [collar_center_eq_depthGraph he₀]
      exact sub_neg.mpr (hAB _)
    have hn : ∀ᶠ t in 𝓝 (0 : ℝ), collarRelativeDepth B C₀ w t < 0 :=
      hd.continuousAt.eventually (Iio_mem_nhds hgap)
    filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr hR₀), hn.filter_mono nhdsWithin_le_nhds]
      with t ht htop
    have hv : (w, t) ∈ V := ⟨ht.1, by linarith [ht.2]⟩
    have hr : (w, t) ∉ R := fun h ↦ not_lt_of_ge h.1 ht.2
    have ho := hOutside (w, t) hv hr
    rw [hOld₀ ht] at ho
    apply sub_neg.mpr
    by_contra! h
    exact ho ⟨h, (sub_neg.mp htop).le⟩
  have hsign₁ (w : Circle) : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < collarRelativeDepth B C₁ w t := by
    have hd := derivative_along_collar w (hC₁ w)
      (contMDiff_snd.sub (hA.comp contMDiff_fst))
    have hgap : 0 < collarRelativeDepth A C₁ w 0 := by
      unfold collarRelativeDepth
      rw [collar_center_eq_depthGraph he₁]
      exact sub_pos.mpr (hAB _)
    have hn : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < collarRelativeDepth A C₁ w t :=
      hd.continuousAt.eventually (Ioi_mem_nhds hgap)
    filter_upwards [Ioo_mem_nhdsGT hR₁, hn.filter_mono nhdsWithin_le_nhds] with t ht hbottom
    have hq : (w, 1 + t) ∈ OpenBand 1 (1 + R₁) :=
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hv : (w, 1 + t) ∈ V := ⟨by linarith [ht.1], hq.2⟩
    have hr : (w, 1 + t) ∉ R := fun h ↦ by linarith [h.2, ht.1]
    have ho := hOutside (w, 1 + t) hv hr
    rw [hOld₁ hq] at ho
    change C₁ (w, 1 + t - 1) ∉ closedGraphAnnulus A B at ho
    rw [show 1 + t - 1 = t by ring] at ho
    apply sub_pos.mpr
    by_contra! h
    exact ho ⟨(sub_pos.mp hbottom).le, h⟩
  refine ⟨fun w ↦ ⟨hcenter₀ w, hcenter₁ w⟩, hImage, ?_, hsign₀, hsign₁, ?_, ?_⟩
  · rw [image_cylinderBandInterior] at hInterior
    exact hInterior
  · intro w
    exact lt_of_le_of_ne (nonneg_deriv_of_left_nonpos (hd₀ w) (hzero₀ w)
      ((hsign₀ w).mono fun _ ht ↦ ht.le)) (collarRelativeDepth_deriv_ne_zero e₀ hC₀ he₀ w).symm
  · intro w
    exact lt_of_le_of_ne (nonneg_deriv_of_right_nonneg (hd₁ w) (hzero₁ w)
      ((hsign₁ w).mono fun _ ht ↦ ht.le)) (collarRelativeDepth_deriv_ne_zero e₁ hC₁ he₁ w).symm

/-- Given a marked comparison represented in cylinder coordinates by an open
embedding, smooth target coordinates, smooth exterior collars with disjoint
ordered degree-one central graphs, and exact exterior agreement, construct
an expanded annulus replacement. The old embedding supplies the positive
directed normal derivatives.
(X, §2.2, lines 652–656; §2.4, lines 864–883). -/
theorem exists_marked_expanded_annulus_from_old_exterior_collars {X M E Hm : Type*}
    [TopologicalSpace X] [TopologicalSpace M] [T2Space M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace Hm]
    {J : ModelWithCorners ℝ E Hm} [ChartedSpace Hm M]
    (H : X ≃ₜ M) {i : Cylinder → X} (hi : IsOpenEmbedding i)
    {O : Cylinder → Cylinder} {j : Cylinder → M}
    {R₀ R₁ : ℝ} (hR₀ : 0 < R₀) (hR₁ : 0 < R₁)
    (hO : IsOpenEmbedding (fun q : OpenBand (-R₀) (1 + R₁) ↦ O q.val))
    (heq : EqOn ((H : X → M) ∘ i) (j ∘ O) (OpenBand (-R₀) (1 + R₁)))
    (hj : ∀ y ∈ O '' OpenBand (-R₀) (1 + R₁), IsLocalDiffeomorphAt CylinderModel J ∞ j y)
    {C₀ C₁ : Cylinder → Cylinder} (e₀ e₁ : CircleDiff)
    (hC₀ : ∀ w : Circle, IsLocalDiffeomorphAt CylinderModel CylinderModel ∞ C₀ (w, 0))
    (hC₁ : ∀ w : Circle, IsLocalDiffeomorphAt CylinderModel CylinderModel ∞ C₁ (w, 0))
    (he₀ : ∀ w : Circle, (C₀ (w, 0)).1 = e₀ w)
    (he₁ : ∀ w : Circle, (C₁ (w, 0)).1 = e₁ w)
    (hdeg₀ : e₀.toHomeomorph.toContinuousMap.circleDegree = 1)
    (hdeg₁ : e₁.toHomeomorph.toContinuousMap.circleDegree = 1)
    (hdis : Disjoint (range (fun w : Circle ↦ C₀ (w, 0))) (range (fun w : Circle ↦ C₁ (w, 0))))
    (horder : ∃ w, transverseCenterDepth C₀ e₀ w < transverseCenterDepth C₁ e₁ w)
    (hOld₀ : EqOn O C₀ (OpenBand (-R₀) 0))
    (hOld₁ : EqOn O (fun q ↦ C₁ (q.1, q.2 - 1)) (OpenBand 1 (1 + R₁)))
    {fixed : Set X} (hfixed : Disjoint fixed (i '' OpenBand (-R₀) (1 + R₁))) :
    ∃ (K : X ≃ₜ M) (F : Cylinder → Cylinder) (r₀ r₁ : ℝ) (N : CylinderDiff)
      (A B : Circle → ℝ),
      r₀ ∈ Ioo (0 : ℝ) R₀ ∧ r₁ ∈ Ioo (0 : ℝ) R₁ ∧
      (∀ w : Circle, F (w, 0) = C₀ (w, 0) ∧ F (w, 1) = C₁ (w, 0)) ∧
      F '' ClosedCylinderBand (-r₀) (1 + r₁) = N '' closedGraphAnnulus A B ∧
      O '' ClosedCylinderBand (-r₀) (1 + r₁) = N '' closedGraphAnnulus A B ∧
      EqOn ((K : X → M) ∘ i) (j ∘ F) (ClosedCylinderBand (-r₀) (1 + r₁)) ∧
      EqOn K H (i '' OpenBand (-r₀) (1 + r₁))ᶜ ∧ EqOn K H fixed ∧
      (∀ w : Circle, ((H : X → M) ∘ i) =ᶠ[𝓝 (w, -r₀)] j ∘ F) ∧
      (∀ w : Circle, ((H : X → M) ∘ i) =ᶠ[𝓝 (w, 1 + r₁)] j ∘ F) ∧
      ∀ q ∈ ClosedCylinderBand (-r₀) (1 + r₁),
        ((K : X → M) ∘ i) =ᶠ[𝓝 q] j ∘ F ∧
          IsLocalDiffeomorphAt CylinderModel J ∞ ((K : X → M) ∘ i) q := by
  obtain ⟨_, _, _, _, _, hpos₀, hpos₁⟩ :=
    oldCylinder_exteriorCollars_transverse hR₀ hR₁ hO e₀ e₁ hC₀ hC₁ he₀ he₁
      hdis horder hOld₀ hOld₁
  exact exists_marked_expanded_annulus_from_transverse_collars H hi hR₀ hR₁ hO heq hj
    e₀ e₁ hC₀ hC₁ he₀ he₁ hdeg₀ hdeg₁ hdis horder hpos₀ hpos₁ hOld₀ hOld₁ hfixed

end ExoticS4.KnotBar.SignedDepth
