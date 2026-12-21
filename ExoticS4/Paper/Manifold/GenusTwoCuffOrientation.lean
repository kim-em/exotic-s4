/-
Orientation of the cuff-to-pants transitions in the marked bar boundary.
-/
import ExoticS4.Paper.Manifold.GenusTwoPantsEnds
import TauCeti.Geometry.Manifold.Instances.Cylinder
import TauCeti.Geometry.Manifold.Orientation.Sphere.Basic
import TauCeti.Geometry.Manifold.Orientation.Pullback
import TauCeti.Geometry.Manifold.Complex.Orientation

/-!
# Orientation of the six cuff transitions

For the boundary marking of X l.652–656, the cuff orientation is the
negative of the orientation pulled back by exponential polar coordinates.
On each open cuff half, exactly one of angle and height reverses.
The remaining height change is increasing, and the three complex planar end
coordinates preserve orientation.
-/

open Set Topology Function
open scoped Manifold ContDiff
open TauCeti TauCeti.Manifold.Orientation

namespace ExoticS4.KnotBar.StandardMarking

attribute [local instance] finrank_real_complex_fact'

private noncomputable abbrev cuffModel := (𝓡 1).prod 𝓘(ℝ, ℝ)

private noncomputable def planeOrientation : TauCeti.Manifold.Orientation 𝓘(ℝ, ℂ) ℂ (Fin 2) :=
  model Complex.orientation (by simp)

private theorem polar_local :
    IsLocalDiffeomorph cuffModel 𝓘(ℝ, ℂ) ∞ (TauCeti.polar (V := ℂ)) :=
  TauCeti.isLocalDiffeomorph_polar

private noncomputable def polarOrientation :
    TauCeti.Manifold.Orientation cuffModel (Circle × ℝ) (Fin 2) :=
  planeOrientation.pullback (polar_local.contMDiff.of_le (by simp))
    (polar_local.isInvertible_mfderiv (by simp)) (by simp [Module.finrank_prod])

private noncomputable def cuffProductOrientation :
    TauCeti.Manifold.Orientation cuffModel (Circle × ℝ) (Fin 2) :=
  Complex.orientation.sphereOrientation.prod real

private theorem cuffRadius_preserving {h : ℝ} (hh : 0 < h) :
    IsOrientationPreservingAt real real (fun t : ℝ ↦ 1 + Real.log (t / (1 + 3 * t))) h := by
  have hden : 0 < 1 + 3 * h := by positivity
  have hr : 0 < h / (1 + 3 * h) := div_pos hh hden
  have hderiv : HasDerivAt (fun t : ℝ ↦ t / (1 + 3 * t)) (1 / (1 + 3 * h)^2) h := by
    have hD : HasDerivAt (fun t : ℝ ↦ 1 + 3 * t) 3 h := by
      convert ((hasDerivAt_id h).const_mul (3 : ℝ)).const_add 1 using 1 <;> norm_num
    convert (hasDerivAt_id h).div hD hden.ne' using 1
    · rfl
    · simp [id]
      ring
  let c := 1 / (1 + 3 * h)^2 / (h / (1 + 3 * h))
  have hc : 0 < c := by
    change 0 < 1 / (1 + 3 * h)^2 / (h / (1 + 3 * h))
    positivity
  have hd := (hderiv.log hr.ne').const_add 1
  refine isOrientationPreservingAt_of_orientationAt_eq
    (orientationAt_real _) (orientationAt_real _) hc ?_
  rw [mfderiv_eq_fderiv]
  change fderiv ℝ (fun t : ℝ ↦ 1 + Real.log (t / (1 + 3 * t))) h = _
  rw [hd.hasFDerivAt.fderiv]
  apply ContinuousLinearMap.ext
  intro t
  change t * c = c * t
  exact mul_comm _ _

private theorem cuffDisk_preserves_polar (p : Circle × ℝ) (hp : 0 < p.2) :
    IsOrientationPreservingAt polarOrientation planeOrientation cuffDisk p := by
  let g := Prod.map (id : Circle → Circle) (fun t : ℝ ↦ 1 + Real.log (t / (1 + 3 * t)))
  have hgP : IsOrientationPreservingAt cuffProductOrientation cuffProductOrientation g p :=
    (isOrientationPreservingAt_id _ _).prodMap (cuffRadius_preserving hp)
  have hg : IsOrientationPreservingAt polarOrientation polarOrientation g p := by
    apply orientationSign_eq_one_iff.mp
    exact (orientationSign_self_eq polarOrientation cuffProductOrientation).trans
      (orientationSign_of_isOrientationPreservingAt hgP)
  have hpol (x : Circle × ℝ) :
      IsOrientationPreservingAt polarOrientation planeOrientation (TauCeti.polar (V := ℂ)) x :=
    planeOrientation.isOrientationPreservingAt_pullback _ _ _ x
  have h := (hpol (g p)).comp hg
  have he : TauCeti.polar (V := ℂ) ∘ g =ᶠ[𝓝 p] cuffDisk := by
    have hOpen : IsOpen {q : Circle × ℝ | 0 < q.2} := isOpen_lt continuous_const continuous_snd
    filter_upwards [hOpen.mem_nhds hp] with q hq
    have hpos : 0 < q.2 := hq
    change TauCeti.polar (q.1, 1 + Real.log (q.2 / (1 + 3 * q.2))) = cuffDisk q
    rw [TauCeti.polar_apply, add_sub_cancel_left, Real.exp_log (div_pos hpos (by positivity)),
      Complex.real_smul, cuffDisk, cuffRadius, max_eq_left hpos.le]
  obtain ⟨e, he', ho⟩ := (isOrientationPreservingAt_iff _ _ _ _).mp h
  refine (isOrientationPreservingAt_iff _ _ _ _).mpr ⟨e, he'.trans he.mfderiv_eq, ?_⟩
  rw [← he.eq_of_nhds]
  exact ho

private theorem cuffLegFlip_reversing (b : Bool) (p : Circle × ℝ) :
    IsOrientationReversingAt polarOrientation polarOrientation (legFlip b) p := by
  apply orientationSign_eq_neg_one_iff.mp
  rw [orientationSign_self_eq polarOrientation cuffProductOrientation]
  apply orientationSign_of_isOrientationReversingAt
  cases b
  · have hneg (t : ℝ) :
        IsOrientationReversingAt real real (Neg.neg : ℝ → ℝ) t :=
      isOrientationReversingAt_of_orientationAt_eq (orientationAt_real _) (orientationAt_real _)
        (by norm_num : (-1 : ℝ) < 0) (by
          rw [mfderiv_eq_fderiv]
          change fderiv ℝ (-id : ℝ → ℝ) t = _
          rw [(hasDerivAt_id t).neg.hasFDerivAt.fderiv]
          apply ContinuousLinearMap.ext
          intro x
          change x * (-1) = (-1) * x
          exact mul_comm _ _)
    have h := (isOrientationPreservingAt_id Complex.orientation.sphereOrientation p.1).prodMap
      ((isOrientationPreservingAt_neg_right _ _ _ _).2 (hneg p.2))
    rw [prod_neg_right] at h
    exact (isOrientationPreservingAt_neg_right _ _ _ _).mp h
  · have h := ((isOrientationPreservingAt_neg_right _ _ _ _).2
        (isOrientationReversingAt_conjSphere p.1)).prodMap (isOrientationPreservingAt_id real p.2)
    rw [prod_neg_left] at h
    have hg : ⇑(legFlip true) = Prod.map conjSphere id := by
      funext q
      apply Prod.ext
      · apply Circle.ext
        exact Circle.coe_inv_eq_conj q.1
      · rfl
    rw [hg]
    exact (isOrientationPreservingAt_neg_right _ _ _ _).mp h

private theorem fromEnd_preserving (r : Fin 3) (w : ℂ) (hw : w ≠ 0) :
    IsOrientationPreservingAt planeOrientation planeOrientation (fromEnd r) w := by
  suffices h : ∃ d : ℂ, d ≠ 0 ∧ HasDerivAt (fromEnd r) d w by
    obtain ⟨d, hd, hf⟩ := h
    have hdet : 0 < (fderiv ℝ (fromEnd r) w).det := by
      rw [hf.differentiableAt.fderiv_restrictScalars ℝ]
      change 0 < LinearMap.det ((fderiv ℂ (fromEnd r) w : ℂ →ₗ[ℂ] ℂ).restrictScalars ℝ)
      rw [LinearMap.det_restrictScalars_eq_normSq, hf.hasFDerivAt.fderiv]
      simpa [LinearMap.det_ring] using Complex.normSq_pos.mpr hd
    let L := (fderiv ℝ (fromEnd r) w).toContinuousLinearEquivOfDetNeZero hdet.ne'
    refine (isOrientationPreservingAt_iff_of_coe_eq _ _ _ _ L ?_).mpr ?_
    · rw [mfderiv_eq_fderiv]
      exact (fderiv ℝ (fromEnd r) w).coe_toContinuousLinearEquivOfDetNeZero hdet.ne'
    · rw [orientationAt_eq_orientationAt planeOrientation (fromEnd r w) w]
      exact (_root_.Orientation.map_eq_iff_det_pos _ _ planeOrientation.card_eq).mpr hdet
  fin_cases r
  · exact ⟨1, one_ne_zero, hasDerivAt_id w⟩
  · exact ⟨1, one_ne_zero, (hasDerivAt_id w).add_const 1⟩
  · have htwo : (2 : ℂ) ≠ 0 := by norm_num
    have h := ((hasDerivAt_id w).const_mul (2 : ℂ)).inv (mul_ne_zero htwo hw)
    refine ⟨_, ?_, h⟩
    exact div_ne_zero (neg_ne_zero.mpr (by simp [htwo]))
      (pow_ne_zero 2 (mul_ne_zero htwo hw))

/-- Complex orientation on the planar pants. -/
noncomputable def pantsOrientation :
    TauCeti.Manifold.Orientation 𝓘(ℝ, ℂ) planarPants (Fin 2) :=
  planeOrientation.restrict planarPants

/-- The opposite of the exponential polar orientation makes the two cuff halves agree
with the positive planar orientation. -/
noncomputable def cuffOrientation :
    TauCeti.Manifold.Orientation cuffModel (Circle × ℝ) (Fin 2) :=
  -polarOrientation

/-- A cuff attaches by orientation-preserving coordinates on either half. -/
theorem cuffToPants_preserving (i : Fin 2) (r : Fin 3) (p : Circle × ℝ)
    (hp : p ∈ (cuffToPants i r).source)
    (hd : MDifferentiableAt cuffModel 𝓘(ℝ, ℂ) (cuffToPants i r) p) :
    IsOrientationPreservingAt cuffOrientation pantsOrientation (cuffToPants i r) p := by
  let f := cuffToPants i r
  let g := legFlip (pantsLegReversed i r)
  have hg : 0 < (g p).2 := by
    simpa only [cuffToPants_source, mem_ofPred_eq] using hp
  have hdisc := cuffDisk_preserves_polar (g p) hg
  have hdisc0 := (cuffDisk_ne_zero_iff _).mpr hg
  have hpres := ((fromEnd_preserving r _ hdisc0).comp hdisc)
  have hrev := hpres.comp_reversing (cuffLegFlip_reversing _ p)
  have hoff := (isOrientationPreservingAt_neg_left _ _ _ _).mpr hrev
  have he : (fromEnd r ∘ (cuffDisk ∘ g)) =ᶠ[𝓝 p] (Subtype.val ∘ f) := by
    filter_upwards [f.open_source.mem_nhds hp] with q hq
    have h := (cuffToPants_eq_iff i r q (f q)).mp ⟨hq, rfl⟩
    change fromEnd r (cuffDisk (g q)) = (f q : ℂ)
    rw [h, fromEnd_endCoord _ (f q).property]
  have hcomp : IsOrientationPreservingAt (-polarOrientation) planeOrientation
      (Subtype.val ∘ f) p := by
    obtain ⟨e, he', ho⟩ := (isOrientationPreservingAt_iff _ _ _ _).mp hoff
    refine (isOrientationPreservingAt_iff _ _ _ _).mpr ⟨e, he'.trans he.mfderiv_eq, ?_⟩
    rw [← he.eq_of_nhds]
    exact ho
  exact (planeOrientation.isOrientationPreservingAt_restrict planarPants (f p)).of_comp hcomp hd

end ExoticS4.KnotBar.StandardMarking
