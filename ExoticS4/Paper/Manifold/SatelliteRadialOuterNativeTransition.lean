import ExoticS4.Paper.Manifold.SatelliteIntrinsicOuterStrips
import ExoticS4.Paper.Manifold.SatelliteRadialOuterRegular
import ExoticS4.Paper.Manifold.SatelliteSmoothHalfAnnulus

/-!
# Smooth transition into the native outer strip at the end face

In the Lean model of the pants product of Paper X, §2.4, lines 864–883,
the planar end face meets the strip at the radius-two rim. The planar
coordinate gives a signed radial depth and a chord coordinate. The sign of
the imaginary part selects the angular branch.
-/

open TauCeti Set Filter Manifold Topology Complex
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.BarAtlas
open CornerRounding EndPantsAnnuli

/-- The chord coordinate and signed radial depth obtained from the planar end-face
coordinate (for the pants product of Paper X, §2.4, lines 864–883). -/
def outerEndCoordinates (z : ℂ) : ℝ × ℝ :=
  (2 * z.re / ‖z‖, ‖z‖ - 2)

/-- The planar extension of the strip parametrization from the end-face side
of the rim (for the pants product of Paper X, §2.4, lines 864–883). -/
def outerEndPlanar (plus : Bool) (q : ℝ × ℝ) : ℂ :=
  ((2 + q.2 : ℝ) : ℂ) * (corePhase plus q.1 : ℂ)

private theorem corePhase_re (plus : Bool) {x : ℝ} (hx : x ∈ Ioo (1 / 4) (3 / 4)) :
    (corePhase plus x : ℂ).re = x / 2 := by
  rw [corePhase, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  cases plus <;> simpa [CornerRounding.sign] using
    Real.cos_arccos (show -1 ≤ x / 2 by linarith [hx.1]) (show x / 2 ≤ 1 by linarith [hx.2])

private theorem corePhase_im_sign (plus : Bool) {x : ℝ} (hx : x ∈ Ioo (1 / 4) (3 / 4)) :
    0 < CornerRounding.sign plus * (corePhase plus x : ℂ).im := by
  have ha := Real.arccos_pos.mpr (show x / 2 < 1 by linarith [hx.2])
  have hb := Real.arccos_lt_pi.mpr (show -1 < x / 2 by linarith [hx.1])
  have h := Real.sin_pos_of_pos_of_lt_pi ha hb
  rw [corePhase, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  cases plus <;> simpa [CornerRounding.sign] using h

private theorem outerEndPlanar_norm (plus : Bool) (q : ℝ × ℝ) (hv : -2 < q.2) :
    ‖outerEndPlanar plus q‖ = 2 + q.2 := by
  have h : 0 ≤ 2 + q.2 := by linarith
  rw [outerEndPlanar, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h]
  simp

private theorem outerEndPlanar_re (plus : Bool) {q : ℝ × ℝ}
    (hx : q.1 ∈ Ioo (1 / 4) (3 / 4)) :
    (outerEndPlanar plus q).re = (2 + q.2) * (q.1 / 2) := by
  rw [outerEndPlanar, Complex.re_ofReal_mul, corePhase_re plus hx]

/-- Given a chord coordinate in `(1 / 4, 3 / 4)` and signed depth greater than
`-2`, the planar extension followed by the strip coordinates recovers both
coordinates (for the pants product of Paper X, §2.4, lines 864–883). -/
theorem outerEndCoordinates_planar (plus : Bool) {q : ℝ × ℝ}
    (hx : q.1 ∈ Ioo (1 / 4) (3 / 4)) (hv : -2 < q.2) :
    outerEndCoordinates (outerEndPlanar plus q) = q := by
  have h : 2 + q.2 ≠ 0 := by linarith
  apply Prod.ext
  · change 2 * (outerEndPlanar plus q).re / ‖outerEndPlanar plus q‖ = q.1
    rw [outerEndPlanar_re plus hx, outerEndPlanar_norm plus q hv]
    field_simp
  · change ‖outerEndPlanar plus q‖ - 2 = q.2
    rw [outerEndPlanar_norm plus q hv, add_sub_cancel_left]

/-- Given a planar point whose chord coordinate lies in `(1 / 4, 3 / 4)` and
whose imaginary part has the selected sign, the planar extension recovers
that point from its strip coordinates
(for the pants product of Paper X, §2.4, lines 864–883). -/
theorem outerEndPlanar_coordinates (plus : Bool) {z : ℂ}
    (hx : (outerEndCoordinates z).1 ∈ Ioo (1 / 4) (3 / 4))
    (hbranch : 0 < CornerRounding.sign plus * z.im) :
    outerEndPlanar plus (outerEndCoordinates z) = z := by
  have hz : z ≠ 0 := fun h ↦ by simp [h] at hbranch
  have hnorm := norm_pos_iff.mpr hz
  have hv : -2 < (outerEndCoordinates z).2 := by
    change -2 < ‖z‖ - 2
    linarith
  let w := outerEndPlanar plus (outerEndCoordinates z)
  have he : 2 + (outerEndCoordinates z).2 = ‖z‖ := by
    change 2 + (‖z‖ - 2) = ‖z‖
    ring
  have hn : ‖w‖ = ‖z‖ := (outerEndPlanar_norm plus _ hv).trans he
  have hr : w.re = z.re := by
    rw [show w.re = _ from outerEndPlanar_re plus hx, he]
    change ‖z‖ * (2 * z.re / ‖z‖ / 2) = z.re
    field_simp
  have hw : 0 < CornerRounding.sign plus * w.im := by
    change 0 < _ * (((2 + (outerEndCoordinates z).2 : ℝ) : ℂ) * _).im
    rw [Complex.im_ofReal_mul, ← mul_left_comm, he]
    exact mul_pos hnorm (corePhase_im_sign plus hx)
  have hs : w.im ^ 2 = z.im ^ 2 := by
    have h := congrArg (fun r : ℝ ↦ r ^ 2) hn
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply, hr] at h
    nlinarith
  apply Complex.ext hr
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with him | him
  · exact him
  · rw [him, mul_neg] at hw
    linarith

private theorem outerEndCoordinates_smooth {z : ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ outerEndCoordinates z := by
  have hn := contDiffAt_norm (n := ∞) ℝ hz
  exact ((contDiffAt_const.mul Complex.reCLM.contDiff.contDiffAt).div hn
    (norm_ne_zero_iff.mpr hz)).prodMk (hn.sub contDiffAt_const)

private theorem outerEndPlanar_smooth (plus : Bool) {q : ℝ × ℝ}
    (hx : q.1 ∈ Ioo (1 / 4) (3 / 4)) :
    ContDiffAt ℝ ∞ (outerEndPlanar plus) q := by
  have harg : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ q.1 / 2) q :=
    contDiffAt_fst.div_const 2
  have hacos : ContDiffAt ℝ ∞ Real.arccos (q.1 / 2) := by
    apply Real.contDiffOn_arccos.contDiffAt
    apply Filter.mem_of_superset (isOpen_Ioo.mem_nhds
      (show q.1 / 2 ∈ Ioo (-1 : ℝ) 1 from ⟨by linarith [hx.1], by linarith [hx.2]⟩))
    intro x hh
    simp [hh.1.ne', hh.2.ne]
  have hangle := (contDiffAt_const (c := CornerRounding.sign plus)).mul (hacos.comp q harg)
  have he := ((Complex.ofRealCLM.contDiff.contDiffAt.comp q hangle).mul
    (contDiffAt_const (c := Complex.I))).cexp
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp q
    (contDiffAt_const.add contDiffAt_snd)).mul he

/-- Given a planar point whose chord coordinate lies in `(1 / 4, 3 / 4)` and
whose imaginary part has the selected sign, the strip coordinate map is a
local diffeomorphism there (for the pants product of Paper X, §2.4, lines 864–883). -/
theorem outerEndCoordinates_local (plus : Bool) {z : ℂ}
    (hx : (outerEndCoordinates z).1 ∈ Ioo (1 / 4) (3 / 4))
    (hbranch : 0 < CornerRounding.sign plus * z.im) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) ∞ outerEndCoordinates z := by
  have hz : z ≠ 0 := fun h ↦ by simp [h] at hbranch
  have hf := outerEndCoordinates_smooth hz
  have hg := outerEndPlanar_smooth plus hx
  have hfx : ∀ᶠ u in 𝓝 z, (outerEndCoordinates u).1 ∈ Ioo (1 / 4) (3 / 4) :=
    hf.continuousAt.fst.preimage_mem_nhds (isOpen_Ioo.mem_nhds hx)
  have hbr : ∀ᶠ u : ℂ in 𝓝 z, 0 < CornerRounding.sign plus * u.im :=
    have hc : Continuous (fun u : ℂ ↦ CornerRounding.sign plus * u.im) :=
      continuous_const.mul Complex.continuous_im
    have hb : (fun u : ℂ ↦ CornerRounding.sign plus * u.im) z ∈ Ioi (0 : ℝ) := hbranch
    (hc.continuousAt (x := z)).preimage_mem_nhds (isOpen_Ioi.mem_nhds hb)
  have he : (outerEndPlanar plus ∘ outerEndCoordinates) =ᶠ[𝓝 z] id := by
    filter_upwards [hfx, hbr] with u hu hb
    exact outerEndPlanar_coordinates plus hu hb
  have hd := (hg.differentiableAt (by simp)).hasFDerivAt.comp z
    (hf.differentiableAt (by simp)).hasFDerivAt
  have hder := hd.unique ((hasFDerivAt_id z).congr_of_eventuallyEq he)
  refine isLocalDiffeomorphAt_of_injective_mfderiv
    (s := ({0} : Set ℂ)ᶜ)
    (fun u hu ↦ (outerEndCoordinates_smooth hu).contMDiffAt.contMDiffWithinAt)
    isOpen_compl_singleton hz BoundarylessManifold.isInteriorPoint (by simp) ?_
    (by simp [Module.finrank_prod])
  rw [mfderiv_eq_fderiv]
  intro v w h
  have h' := congrArg (fderiv ℝ (outerEndPlanar plus) (outerEndCoordinates z)) h
  exact (congrFun (congrArg DFunLike.coe hder) v).symm.trans
    (h'.trans (congrFun (congrArg DFunLike.coe hder) w))

/-- The compact bar charts used to interpret the intrinsic boundary. -/
local instance nativeOuterBarCharts (p : ℕ) (hp : Odd p) :
    ChartedSpace (EuclideanHalfSpace (2 + 1)) (Bar p hp) := barChartedSpace p hp
local instance nativeOuterBarManifold (p : ℕ) (hp : Odd p) :
    IsManifold (𝓡∂ (2 + 1)) ∞ (Bar p hp) := barIsManifold p hp
local instance nativeOuterBoundaryManifold (p : ℕ) (hp : Odd p) :
    IsManifold (𝓡 2) ∞ ↥((𝓡∂ 3).boundary (Bar p hp)) :=
  isManifold_boundary (n := 2) (k := ∞) (Bar p hp)

/-- Given a strip point with signed depth in `[-1 / 32, 0]` and a point of the
planar pants with coordinate `outerEndPlanar plus q`, the strip map agrees
with the inclusion of that point at the specified endpoint height
(for the pants product of Paper X, §2.4, lines 864–883). -/
theorem outerStripDiffeomorph_endPlanar (p : ℕ) (hp : Odd p)
    (upper plus : Bool) (n : ℤ) (q : outerStrip)
    (hv : q.val.2 ≤ 0) (hnear : |q.val.2| ≤ 1 / 32)
    (z : Pants) (hz : z.val = outerEndPlanar plus q.val) :
    (outerStripDiffeomorph p hp upper plus n q).val.val =
      fromPants p hp (z, AnnulusEndpoint.endpointHeight upper) := by
  let v : Band := ⟨q.val.2, q.property.2.1.le, q.property.2.2.le⟩
  change arc p hp 1 upper plus n q.val.1 v = _
  unfold arc
  rw [polar_rounded_near upper plus n q.val.1 hnear, pants_end p hp upper _ v hv]
  apply congrArg (fromPants p hp)
  refine Prod.ext ?_ rfl
  apply Subtype.ext
  rw [AnnulusEndpoint.pantsPoint_eq_of_nonpos _ (min_le_right _ _)]
  change ((2 + min q.val.2 0 : ℝ) : ℂ) * (corePhase plus q.val.1 : ℂ) = z.val
  rw [min_eq_left hv, hz, outerEndPlanar]

/-- The signed strip coordinates of the extended smoothed half-annulus ray
(for the pants product of Paper X, §2.4, lines 864–883). -/
def smoothHalfAnnulusStripCoordinates (b : Bool) (q : Circle × ℝ) : ℝ × ℝ :=
  outerEndCoordinates (ray b q.1 (RadialCollar.profile SmoothRadialModel.cutoff b q.1 q.2))

/-- Given an outer angle with distinct rim and chord slopes, chord coordinate
in `(1 / 4, 3 / 4)`, and the selected sign of the imaginary part, the smoothed
ray followed by the strip coordinate map is a local diffeomorphism at the
outer parameter `1` (for the pants product of Paper X, §2.4, lines 864–883). -/
theorem smoothHalfAnnulus_stripCoordinates_local (b plus : Bool) {θ : ℝ}
    (hregular : RadialAngle.slopeA b θ ≠ RadialAngle.slopeB b θ)
    (hx : (smoothHalfAnnulusStripCoordinates b (Circle.exp θ, 1)).1 ∈ Ioo (1 / 4) (3 / 4))
    (hbranch : 0 < CornerRounding.sign plus *
      (ray b (Circle.exp θ)
        (RadialCollar.profile SmoothRadialModel.cutoff b (Circle.exp θ) 1)).im) :
    IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞
      (smoothHalfAnnulusStripCoordinates b) (Circle.exp θ, 1) :=
  (RadialAngle.ray_profile_local_at_one b hregular).comp
    (hg := outerEndCoordinates_local plus hx hbranch)

/-- Given a half-annulus point with chord coordinate in `(1 / 4, 3 / 4)`, signed
depth in `[-1 / 32, 0]`, and the selected sign of the imaginary part, the
strip map in those coordinates agrees with the end-face inclusion
(for the pants product of Paper X, §2.4, lines 864–883). -/
theorem smoothHalfAnnulus_outerStrip_apply (p : ℕ) (hp : Odd p)
    (upper plus b : Bool) (n : ℤ) (q : Circle × I)
    (hx : (smoothHalfAnnulusStripCoordinates b (q.1, q.2.val)).1 ∈ Ioo (1 / 4) (3 / 4))
    (hv : (smoothHalfAnnulusStripCoordinates b (q.1, q.2.val)).2 ∈ Icc (-(1 / 32)) 0)
    (hbranch : 0 < CornerRounding.sign plus * (smoothHalfAnnulus b q).val.val.im) :
    let coords : outerStrip := ⟨smoothHalfAnnulusStripCoordinates b (q.1, q.2.val),
      hx, ⟨by linarith [hv.1], by linarith [hv.2]⟩⟩
    (outerStripDiffeomorph p hp upper plus n coords).val.val =
      fromPants p hp ((smoothHalfAnnulus b q).val, AnnulusEndpoint.endpointHeight upper) := by
  intro coords
  have he : coords.val = outerEndCoordinates (smoothHalfAnnulus b q).val.val := by
    rw [smoothHalfAnnulus_apply_coe]
    rfl
  refine outerStripDiffeomorph_endPlanar p hp upper plus n coords hv.2
    (abs_le.mpr ⟨hv.1, by linarith [hv.2]⟩) _ ?_
  rw [he, outerEndPlanar_coordinates plus (he ▸ hx) hbranch]

/-- Given an outer half-annulus point with distinct rim and chord slopes,
modulus `2`, real part in `(1 / 4, 3 / 4)`, and the selected sign of the
imaginary part, the strip coordinate extension is a local diffeomorphism
there. On a neighborhood in the closed half-annulus the strip map in these
coordinates agrees with the end-face inclusion
(for the pants product of Paper X, §2.4, lines 864–883). -/
theorem smoothHalfAnnulus_outerStrip_seam (p : ℕ) (hp : Odd p)
    (upper plus b : Bool) (n : ℤ) {θ : ℝ}
    (hregular : RadialAngle.slopeA b θ ≠ RadialAngle.slopeB b θ)
    (hnorm : ‖(smoothHalfAnnulus b (Circle.exp θ, 1)).val.val‖ = 2)
    (hx : (smoothHalfAnnulus b (Circle.exp θ, 1)).val.val.re ∈ Ioo (1 / 4) (3 / 4))
    (hbranch : 0 < CornerRounding.sign plus *
      (smoothHalfAnnulus b (Circle.exp θ, 1)).val.val.im) :
    IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞
      (smoothHalfAnnulusStripCoordinates b) (Circle.exp θ, 1) ∧
    ∀ᶠ q : Circle × I in 𝓝 (Circle.exp θ, 1), ∃ coords : outerStrip,
      coords.val = smoothHalfAnnulusStripCoordinates b (q.1, q.2.val) ∧
      (outerStripDiffeomorph p hp upper plus n coords).val.val =
        fromPants p hp ((smoothHalfAnnulus b q).val, AnnulusEndpoint.endpointHeight upper) := by
  let q₀ : Circle × I := (Circle.exp θ, 1)
  let Z (q : Circle × I) : ℂ := (smoothHalfAnnulus b q).val.val
  have hc : Continuous Z :=
    (continuous_subtypeVal.comp continuous_subtypeVal).comp (smoothHalfAnnulus b).continuous
  have he (q : Circle × I) : outerEndCoordinates (Z q) =
      smoothHalfAnnulusStripCoordinates b (q.1, q.2.val) := by
    change outerEndCoordinates (smoothHalfAnnulus b q).val.val = _
    rw [smoothHalfAnnulus_apply_coe]
    rfl
  have hx₀ : (outerEndCoordinates (Z q₀)).1 ∈ Ioo (1 / 4) (3 / 4) := by
    change 2 * (Z q₀).re / ‖Z q₀‖ ∈ _
    rw [show ‖Z q₀‖ = 2 from hnorm, mul_comm, mul_div_cancel_right₀ _ (by norm_num)]
    exact hx
  have hz : Z q₀ ≠ 0 := by
    intro hn
    have hh : ‖Z q₀‖ = 2 := hnorm
    simp [hn] at hh
  refine ⟨smoothHalfAnnulus_stripCoordinates_local b plus hregular ?_ ?_, ?_⟩
  · exact he q₀ ▸ hx₀
  · change 0 < CornerRounding.sign plus *
      (ray b q₀.1 (RadialCollar.profile SmoothRadialModel.cutoff b q₀.1 q₀.2.val)).im
    rw [← smoothHalfAnnulus_apply_coe b q₀]
    exact hbranch
  have hcoord : ContinuousAt (outerEndCoordinates ∘ Z) q₀ :=
    (outerEndCoordinates_smooth hz).continuousAt.comp hc.continuousAt
  have hX : ∀ᶠ q in 𝓝 q₀, ((outerEndCoordinates ∘ Z) q).1 ∈ Ioo (1 / 4) (3 / 4) :=
    hcoord.fst.preimage_mem_nhds (isOpen_Ioo.mem_nhds hx₀)
  have hdepth : ((outerEndCoordinates ∘ Z) q₀).2 ∈ Ioi (-(1 / 32 : ℝ)) := by
    change -(1 / 32 : ℝ) < ‖Z q₀‖ - 2
    rw [show ‖Z q₀‖ = 2 from hnorm]
    norm_num
  have hV : ∀ᶠ q in 𝓝 q₀, ((outerEndCoordinates ∘ Z) q).2 ∈ Ioi (-(1 / 32 : ℝ)) :=
    hcoord.snd.preimage_mem_nhds (isOpen_Ioi.mem_nhds hdepth)
  have hB : ∀ᶠ q in 𝓝 q₀, 0 < CornerRounding.sign plus * (Z q).im := by
    have hc' : Continuous (fun q ↦ CornerRounding.sign plus * (Z q).im) :=
      continuous_const.mul (Complex.continuous_im.comp hc)
    have hh : (fun q ↦ CornerRounding.sign plus * (Z q).im) q₀ ∈ Ioi (0 : ℝ) := hbranch
    exact (hc'.continuousAt (x := q₀)).preimage_mem_nhds (isOpen_Ioi.mem_nhds hh)
  filter_upwards [hX, hV, hB] with q hXq hVq hBq
  have hxq : (smoothHalfAnnulusStripCoordinates b (q.1, q.2.val)).1 ∈ Ioo (1 / 4) (3 / 4) :=
    he q ▸ hXq
  have hvq : (smoothHalfAnnulusStripCoordinates b (q.1, q.2.val)).2 ∈ Icc (-(1 / 32)) 0 := by
    rw [← he q]
    have hn : ‖Z q‖ ≤ 2 := (smoothHalfAnnulus b q).val.property.2.2
    exact ⟨hVq.le, sub_nonpos.mpr hn⟩
  let coords : outerStrip :=
    ⟨smoothHalfAnnulusStripCoordinates b (q.1, q.2.val),
      hxq, ⟨by linarith [hvq.1], by linarith [hvq.2]⟩⟩
  exact ⟨coords, rfl, smoothHalfAnnulus_outerStrip_apply p hp upper plus b n q hxq hvq hBq⟩

end ExoticS4.KnotBar.Satellite.MarkedSatellite.BarAtlas
