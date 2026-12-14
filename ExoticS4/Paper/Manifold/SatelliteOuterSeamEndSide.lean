import ExoticS4.Paper.Manifold.SatelliteOuterSeamEndGerm
import ExoticS4.Paper.Manifold.SatelliteOuterProfileNativeCylinder

/-!
# Normalized pants coordinates at both outer rims

On either end face, the opened square has the radial parameter of the
strand-centered ray. The underlying boundary marking and pants-leg identifications
are those of X §2.2, lines 652–656, and §2.4, lines 864–883.
-/

open TauCeti Set Filter Topology Manifold
open scoped unitInterval ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants

open EndPantsAnnuli SeparatingSlit DrilledTube CornerRounding StandardMarking
open AnnulusEndpoint BarAtlas SmoothRadialModel

open private trace_on_end from ExoticS4.Paper.Manifold.SatelliteCutPantsStrips
open private placed_end from ExoticS4.Paper.Manifold.SatelliteRoundedCuff
open private endpoint_zero_or_one from ExoticS4.Paper.Manifold.SatelliteIntrinsicFullOuterSeam

private def endLevel (e : Bool) (t : ℝ) := if e then 3 / 2 - t else t - 3 / 2

private def endStripAt (e b : Bool) (w : Circle) (hw : facing b w < 1 / 4) (u : I) :
    openStripParameters b :=
  ⟨(w, endLevel e u.val), by
    constructor
    · cases e <;> constructor <;> dsimp [endLevel] <;> linarith [u.property.1, u.property.2]
    · exact fun h ↦ hw.not_ge h.1⟩

private theorem rimAtEnd (e b : Bool) (w : Circle) (hw : facing b w < 1 / 4) (u : I) :
    (openRimParam (toStripSide b (endStripAt e b w hw u)).val.2).val = (u, endpointHeight e) := by
  apply Prod.ext <;> apply Subtype.ext
  · exact congrArg Prod.fst (trace_on_end e u.val u.property)
  · have h := congrArg Prod.snd (trace_on_end e u.val u.property)
    cases e <;> exact h

set_option maxHeartbeats 800000 in
-- Comparing the end placement with the normalized strip point unfolds the coordinate maps.
set_option maxRecDepth 4096 in
/-- Given a plane diffeomorphism fixing `0` and `1`, a strand direction with
`facing b w < 1 / 4`, and a radial parameter at least `1 / 6`, the normalized opened
strip gives the same source point on either end face as a point of nonpositive
depth with matching unrounded native coordinates
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem fullOuterSeamSourcePoint_end_profile (p : ℕ) (hp : Odd p) (e b : Bool)
    (n : ℤ) (s : I) (E : ℂ ≃ₘ[ℝ] ℂ) (h₀ : E 0 = 0) (h₁ : E 1 = 1)
    (w : Circle) (hw : facing b w < 1 / 4) (u : I) (hu : 1 / 6 ≤ u.val)
    (q : fullOuterSeamDomain) (hd : q.val.2 ≤ 0) (hq : (fullOuterSeamUnroundedEnd s q).val =
      RadialAngle.outerProfileNativeCylinder b (w, u.val)) :
    (normalizedChart p hp n s b E).symm
      (normalizedStripPoint E h₀ h₁ b (endStripAt e b w hw u)).val =
        fullOuterSeamSourcePoint p hp e n s q := by
  let z := ray b w (RadialCollar.profile cutoff b w u.val)
  have hr : 2 + q.val.2 = ‖z‖ := by
    have h := congrArg Prod.snd hq
    change q.val.2 = (RadialAngle.outerProfileNativeCylinder b (w, u.val)).2 at h
    rw [RadialAngle.outerProfileNativeCylinder_depth] at h
    change q.val.2 = ‖z‖ - 2 at h
    linarith
  have hn : z ≠ 0 := norm_pos_iff.mp (by linarith [q.property.1] : 0 < ‖z‖)
  have hz : (smoothHalfAnnulus b (w, u)).val =
      fullOuterSeamPantsPoint e (fullOuterSeamUnroundedEnd s q) := by
    apply Subtype.ext
    rw [smoothHalfAnnulus_apply_coe,
      fullOuterSeamPantsPoint_coe e (fullOuterSeamUnroundedEnd s q) hd]
    change z = ((2 + q.val.2 : ℝ) : ℂ) * ((fullOuterSeamUnroundedEnd s q).val.1 : ℂ)
    have hφ : ((fullOuterSeamUnroundedEnd s q).val.1 : ℂ) = ‖z‖⁻¹ • z :=
      (congrArg (fun y : Circle × ℝ ↦ (y.1 : ℂ)) hq).trans
        (RadialAngle.outerProfileNativeCylinder_phase b (w, u.val) hn)
    rw [hr, hφ, Complex.real_smul]
    change z = (‖z‖ : ℂ) * (((‖z‖⁻¹ : ℝ) : ℂ) * z)
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hn)]
    simp
  let t := endpointHeight e
  let ht := endpoint_zero_or_one e
  let a : pantsProductBoundary := ⟨((halfAnnulus b (w, u)).val, t), Or.inl (ht.imp_right Or.inl)⟩
  let x := endStripAt e b w hw u
  have hstrip : (stripHomeomorph p hp n b (toStripSide b x)).val =
      placementHomeomorph p hp n a := by
    apply (placementHomeomorph p hp n).symm_apply_eq.mp
    apply Subtype.ext
    rw [strip_coordinates, rimAtEnd]
    rfl
  have he := placed_end p hp n (halfAnnulus b (w, u)).val t ht
  change placementHomeomorph p hp n a = _ at he
  rw [normalizedChart_strip_symm, fullOuterSeamSourcePoint_end p hp e n s q hd]
  apply congrArg (physicalAmbient p hp n s)
  rw [hstrip, he]
  apply congrArg (endPantsOnBoundary p hp _ _)
  apply (radialPantsWith innerRadialParameterChange).toEquiv.eq_symm_apply.mpr
  change radialPantsWith innerRadialParameterChange (halfAnnulus b (w, u)).val = _
  rw [radialPants_halfWith]
  change (smoothHalfAnnulus b (w, InnerRadialRescale.intervalHomeomorph.symm u)).val = _
  rw [InnerRadialRescale.intervalHomeomorph_symm_eq_self u hu, hz]

private abbrev EndSideModel := (𝓡 1).prod 𝓘(ℝ, ℝ)

private theorem facing_cont (b : Bool) : Continuous (facing b) := by
  cases b <;> unfold facing <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> fun_prop

/-- Given a strand direction with `facing b w < 1 / 4`, nonpositive native depth
implies that the radial parameter is at most one for points near that rim point
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem outerProfileNativeCylinder_end_side (b : Bool) (w : Circle) (hw : facing b w < 1 / 4) :
    ∀ᶠ v : Circle × ℝ in 𝓝 (w, 1),
      (RadialAngle.outerProfileNativeCylinder b v).2 ≤ 0 → v.2 ≤ 1 := by
  let R := RadialAngle.outerProfileNativeCylinder b
  let θ := (w : ℂ).arg
  have he : Circle.exp θ = w := Circle.exp_arg w
  let F (v : ℝ × ℝ) := (R (Circle.exp v.1, v.2)).2
  have hE : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) EndSideModel ∞
      (fun v : ℝ × ℝ ↦ (Circle.exp v.1, v.2)) (θ, 1) := by
    rw [show 𝓘(ℝ, ℝ × ℝ) = 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ) from modelWithCornersSelf_prod,
      ← chartedSpaceSelf_prod]
    exact (isLocalDiffeomorphAt_circleExp θ).prodMap ((Diffeomorph.refl _ ℝ ∞).isLocalDiffeomorph 1)
  have hR := RadialAngle.outerProfileNativeCylinder_local_at_one b w hw
  rw [← he] at hR
  have hF : ContDiffAt ℝ ∞ F (θ, 1) :=
    (contMDiffAt_snd.comp _ (hE.comp (hg := hR)).contMDiffAt).contDiffAt
  have hline {v : ℝ × ℝ} (hd : DifferentiableAt ℝ F v) :
      HasDerivAt (fun t ↦ F (v.1, t)) ((fderiv ℝ F v) (0, 1)) v.2 := by
    rcases v with ⟨x, t⟩
    exact hd.hasFDerivAt.comp_hasDerivAt t (show HasDerivAt (fun r : ℝ ↦ (x, r)) (0, 1) t from
      (hasDerivAt_const t x).prodMk (hasDerivAt_id t))
  have hpos : 0 < (fderiv ℝ F (θ, 1)) (0, 1) := by
    rw [← (hline (hF.differentiableAt (by simp))).deriv]
    simpa only [F, he] using RadialAngle.deriv_outerProfileNativeDepth_pos b w hw
  have hc := (hF.continuousAt_fderiv (by simp)).clm_apply
    (continuousAt_const (y := ((0, 1) : ℝ × ℝ)))
  have hgood := (hF.eventually_differentiableAt (by simp)).and
    (hc.preimage_mem_nhds ((isOpen_Ioi (a := (0 : ℝ))).mem_nhds hpos))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hgood
  let L := isLocalDiffeomorphAt_circleExp (n := ∞) θ
  have hL : ContinuousAt L.localInverse w :=
    he ▸ L.localInverse_isLocalDiffeomorphAt.contMDiffAt.continuousAt
  have hLw : L.localInverse w = θ := he ▸ L.localInverse_left_inv L.localInverse_mem_target
  have hLift : ContinuousAt (fun v : Circle × ℝ ↦ (L.localInverse v.1, v.2)) (w, 1) :=
    (hL.comp continuousAt_fst).prodMk continuousAt_snd
  have hl := hLift.preimage_mem_nhds (show Metric.ball (θ, 1) δ ∈ 𝓝 (L.localInverse w, 1) by
    rw [hLw]; exact Metric.ball_mem_nhds _ hδ)
  have hm := (continuous_fst.continuousAt (x := (w, (1 : ℝ)))).preimage_mem_nhds
    (L.localInverse.open_source.mem_nhds (he ▸ L.localInverse_mem_source))
  filter_upwards [hl, hm, ((facing_cont b).comp continuous_fst).continuousAt
    (x := (w, (1 : ℝ))) |>.preimage_mem_nhds (isOpen_Iio.mem_nhds hw)] with v hv hmv hwv
  intro hd
  by_contra! hgt
  let φ := L.localInverse v.1
  have hφ : Circle.exp φ = v.1 := L.localInverse_right_inv hmv
  change dist (φ, v.2) (θ, 1) < δ at hv
  rw [Prod.dist_eq, max_lt_iff] at hv
  have hseg {u : ℝ} (hu : u ∈ Icc 1 v.2) : (φ, u) ∈ Metric.ball (θ, 1) δ := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨hv.1, ?_⟩
    have hh := hv.2
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hgt.le)] at hh
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1)]
    linarith [hu.2]
  have hmono : StrictMonoOn (fun u ↦ F (φ, u)) (Icc 1 v.2) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..)
    · exact fun u hu ↦ (hline (hball (hseg hu)).1).continuousAt.continuousWithinAt
    · intro u hu
      have hh := hball (hseg (interior_subset hu))
      rw [(hline hh.1).deriv]
      exact hh.2
  have h := hmono ⟨le_rfl, hgt.le⟩ ⟨hgt.le, le_rfl⟩ hgt
  change (R (Circle.exp φ, 1)).2 < (R (Circle.exp φ, v.2)).2 at h
  dsimp only [R] at h
  rw [hφ, RadialAngle.outerProfileNativeCylinder_at_one b v.1 hwv] at h
  exact hd.not_gt h

private def endLevelDiff (e : Bool) : ℝ ≃ₘ[ℝ] ℝ where
  toFun := endLevel e
  invFun t := if e then 3 / 2 - t else t + 3 / 2
  left_inv t := by cases e <;> dsimp [endLevel] <;> ring
  right_inv t := by cases e <;> dsimp [endLevel] <;> ring
  contMDiff_toFun := by
    cases e <;> first
      | exact (contDiff_id.sub contDiff_const).contMDiff
      | exact (contDiff_const.sub contDiff_id).contMDiff
  contMDiff_invFun := by
    cases e <;> first
      | exact (contDiff_id.add contDiff_const).contMDiff
      | exact (contDiff_const.sub contDiff_id).contMDiff

open private angular angular_one length length_pos from ExoticS4.Paper.Manifold.SatelliteRoundedCuff

/-- Given a plane diffeomorphism fixing `0` and `1` and a strand direction with
`facing b w < 1 / 4`, a local diffeomorphism to the normalized pants agrees with
the pants replacement at every nearby point of nonpositive depth on either end
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem exists_outerEndRim_replacement_germ (p : ℕ) (hp : Odd p) (e b : Bool)
    (n : ℤ) (s : I) (E : ℂ ≃ₘ[ℝ] ℂ) (h₀ : E 0 = 0) (h₁ : E 1 = 1)
    (w : Circle) (hw : facing b w < 1 / 4) :
    let x₀ : Circle × lowerEndAngularDepth :=
      (rimAngleDiffeomorph b w, ⟨0, by constructor <;> norm_num⟩)
    ∃ G : Circle × lowerEndAngularDepth → planarPants,
      IsLocalDiffeomorphAt EndSideModel 𝓘(ℝ, ℂ) ∞ G x₀ ∧
      ∀ᶠ x in 𝓝 x₀, ∀ q : fullOuterSeamDomain, q.val = (x.1, x.2.val) → x.2.val ≤ 0 →
        q ∈ (fullOuterSeamPantsReplacement p hp e b n s E).source ∧
        fullOuterSeamPantsReplacement p hp e b n s E q = G x := by
  intro x₀
  let R := RadialAngle.outerProfileNativeCylinder b
  let hR := RadialAngle.outerProfileNativeCylinder_local_at_one b w hw
  let U := lowerEndUnroundDiffeomorph s
  have hU : U x₀ = x₀ := by
    refine Prod.ext (Subtype.ext ?_) rfl
    change angular (length ((1 - s.val) * 0) / length 0) _ = _
    rw [mul_zero, div_self (length_pos (by norm_num)).ne', angular_one]
  let V (x : Circle × lowerEndAngularDepth) := (x.1, x.2.val)
  have hV : IsLocalDiffeomorphAt EndSideModel EndSideModel ∞ V x₀ :=
    ((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph x₀.1).prodMap
      (isLocalDiffeomorph_subtype_val x₀.2)
  have hA := (U.isLocalDiffeomorph x₀).comp (hg := hU.symm ▸ hV)
  have hA₀ : (V ∘ U) x₀ = R (w, 1) := by
    change V (U x₀) = _
    rw [hU]; exact (RadialAngle.outerProfileNativeCylinder_at_one b w hw).symm
  let T := hR.localInverse ∘ V ∘ U
  have hT : IsLocalDiffeomorphAt EndSideModel EndSideModel ∞ T x₀ :=
    hA.comp (hg := hA₀.symm ▸ hR.localInverse_isLocalDiffeomorphAt)
  have hT₀ : T x₀ = (w, 1) := by
    change hR.localInverse ((V ∘ U) x₀) = _
    rw [hA₀]; exact hR.localInverse_left_inv hR.localInverse_mem_target
  let S (v : Circle × ℝ) := (v.1, endLevel e v.2)
  have hS : IsLocalDiffeomorphAt EndSideModel EndSideModel ∞ S (w, 1) :=
    ((Diffeomorph.refl _ Circle ∞).isLocalDiffeomorph w).prodMap
      ((endLevelDiff e).isLocalDiffeomorph 1)
  let y := endStripAt e b w hw 1
  let J := isLocalDiffeomorph_subtype_val (n := ∞) («I» := EndSideModel) y
  let N := normalizedStripPoint E h₀ h₁ b
  let G := N ∘ J.localInverse ∘ S ∘ T
  have hST := hT.comp (hg := hT₀.symm ▸ hS)
  have hy : (S ∘ T) x₀ = y.val := by change S (T x₀) = _; rw [hT₀]; rfl
  have hN := normalizedStripPoint_local E h₀ h₁ b y
  have hpost := J.localInverse_isLocalDiffeomorphAt.comp
    (hg := (J.localInverse_left_inv J.localInverse_mem_target).symm ▸ hN)
  refine ⟨G, hST.comp (hg := hy.symm ▸ hpost), ?_⟩
  have ht := hT.contMDiffAt.continuousAt
  have hrim := ht.eventually (hT₀.symm ▸ outerProfileNativeCylinder_end_side b w hw)
  have hfar : ∀ᶠ v : Circle × ℝ in 𝓝 (w, 1), (1 / 6 : ℝ) < v.2 :=
    (continuous_snd.continuousAt (x := (w, (1 : ℝ)))).preimage_mem_nhds
      ((isOpen_Ioi (a := (1 / 6 : ℝ))).mem_nhds (by norm_num : (1 / 6 : ℝ) < 1))
  have hside := ((facing_cont b).comp continuous_fst).continuousAt
    (x := (w, (1 : ℝ))) |>.preimage_mem_nhds (isOpen_Iio.mem_nhds hw)
  have hmR : R (w, 1) ∈ hR.localInverse.source := hR.localInverse_mem_source
  have hback := hA.contMDiffAt.continuousAt.preimage_mem_nhds (hA₀.symm ▸
    hR.localInverse.open_source.mem_nhds hmR)
  have hstrip := hST.contMDiffAt.continuousAt.preimage_mem_nhds (hy.symm ▸
    J.localInverse.open_source.mem_nhds J.localInverse_mem_source)
  filter_upwards [hrim, ht.eventually (hT₀.symm ▸ hfar), ht.eventually (hT₀.symm ▸ hside),
    hback, hstrip] with x hx hfarx hsidex hbx hsx
  intro q hq hd
  have hnative := lowerEndUnroundDiffeomorph_eq s x q hq hd
  have hRtx : R (T x) = V (U x) := hR.localInverse_right_inv hbx
  have hprofile : (fullOuterSeamUnroundedEnd s q).val = R (T x) := hnative.symm.trans hRtx.symm
  have hqd : q.val.2 ≤ 0 := by rw [hq]; exact hd
  have hneg : (R (T x)).2 ≤ 0 := by rw [← hprofile]; exact hqd
  let u : I := ⟨(T x).2, by constructor <;> first | exact hx hneg | linarith⟩
  let z := endStripAt e b (T x).1 hsidex u
  have hJ : J.localInverse (S (T x)) = z := Subtype.ext (J.localInverse_right_inv hsx)
  have hphys := fullOuterSeamSourcePoint_end_profile p hp e b n s E h₀ h₁
    (T x).1 hsidex u hfarx.le q hqd hprofile
  change (normalizedChart p hp n s b E).symm (N z).val = _ at hphys
  have hGx : G x = N z := congrArg N hJ
  let C := normalizedChart p hp n s b E
  have htgt : (N z).val ∈ C.target := by
    rw [normalizedChart_target p hp n s b E h₀ h₁]; exact (N z).property
  have hm := C.map_target htgt
  change C.symm (N z).val = _ at hphys
  rw [hphys] at hm
  have hmem : q ∈ (fullOuterSeamPantsReplacement p hp e b n s E).source := by
    rw [fullOuterSeamPantsReplacement_source p hp e b n s E h₀ h₁]; exact hm
  refine ⟨hmem, Subtype.ext ?_⟩
  rw [hGx, fullOuterSeamPantsReplacement_val p hp e b n s E hmem]
  exact (congrArg C hphys.symm).trans (C.right_inv htgt)

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
