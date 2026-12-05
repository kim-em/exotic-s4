/-
The first planar Artin comparison for paper X, Section 2.3.
-/
module

public import ExoticS4.Paper.Manifold.ArtinLoops

/-!
# Moving the right meridian through the upper half-plane

Paper X l.734–739, the first relation of (2.4). Move the right puncture along the upper
semicircle while applying the remaining half-twist. The other puncture moves through the
lower half-plane. Straight tails stay above both moving punctures, and the radius-`1/8`
circles stay separated from them. This constructs a homotopy with the basepoint fixed.
-/

@[expose] public section

namespace ExoticS4.KnotBar

open Set Topology
open scoped unitInterval

/-- A small counterclockwise circle at a possibly nonreal center. -/
noncomputable def movingCircle (c : ℂ) : Path (c + Complex.I / 8) (c + Complex.I / 8) where
  toFun t := c + (Complex.I / 8) *
    Complex.exp (((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp [Complex.exp_two_pi_mul_I]

/-- A meridian with a straight tail from the stationary basepoint. -/
noncomputable def movingMeridian (c : ℂ) : Path fiberBase fiberBase :=
  basedLoop (Path.segment fiberBase (c + Complex.I / 8)) (movingCircle c)

/-- The moving-center construction agrees exactly with the marked real meridians. -/
theorem movingMeridian_ofReal (c : ℝ) : movingMeridian (c : ℂ) = artinMeridian c := rfl

/-- The upper semicircle followed by the moving right puncture. -/
noncomputable def artinCenter (t : I) : ℂ :=
  Complex.exp (((Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I)

theorem norm_artinCenter (t : I) : ‖artinCenter t‖ = 1 := by
  exact Complex.norm_exp_ofReal_mul_I _

theorem artinCenter_im_nonneg (t : I) : 0 ≤ (artinCenter t).im := by
  simpa only [artinCenter, Complex.exp_ofReal_mul_I_im] using
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le t.property.1)
      (mul_le_of_le_one_right Real.pi_pos.le t.property.2)

@[simp] theorem artinCenter_zero : artinCenter 0 = 1 := by
  simp [artinCenter]

@[simp] theorem artinCenter_one : artinCenter 1 = -1 := by
  simp [artinCenter]

/-- The moving center never reaches the height of the stationary basepoint. -/
theorem artinCenter_im_le_one (t : I) : (artinCenter t).im ≤ 1 := by
  simpa only [artinCenter, Complex.exp_ofReal_mul_I_im] using Real.sin_le_one _

/-- The radius is fixed throughout the moving-center construction. -/
theorem movingCircle_radius (c : ℂ) (s : I) : ‖movingCircle c s - c‖ = 1 / 8 := by
  simp [movingCircle, Complex.norm_exp]

/-- Each straight tail stays strictly above the moving puncture. -/
theorem movingTail_above (t s : I) : (artinCenter t).im <
    (Path.segment fiberBase (artinCenter t + Complex.I / 8) s).im := by
  rw [segment_im]
  simp only [fiberBase, Complex.add_im, Complex.div_ofNat_im, Complex.I_im]
  nlinarith [artinCenter_im_le_one t, s.property.1, s.property.2]

theorem continuous_movingTail : Continuous (fun p : ℂ × I ↦
    Path.segment fiberBase (p.1 + Complex.I / 8) p.2) := by
  change Continuous (fun p : ℂ × I ↦ AffineMap.lineMap fiberBase
    (p.1 + Complex.I / 8) (p.2 : ℝ))
  fun_prop [AffineMap.lineMap_apply]

theorem continuous_movingCircle : Continuous (fun p : ℂ × I ↦ movingCircle p.1 p.2) := by
  change Continuous (fun p : ℂ × I ↦ p.1 + Complex.I / 8 *
    Complex.exp (((2 * Real.pi * (p.2 : ℝ) : ℝ) : ℂ) * Complex.I))
  fun_prop

/-- Joint continuity of the family of meridians before applying the residual twist. -/
theorem continuous_movingMeridian :
    Continuous (fun p : ℂ × I ↦ movingMeridian p.1 p.2) := by
  exact Path.trans_continuous_family
    (fun c : ℂ ↦ (Path.segment fiberBase (c + Complex.I / 8)).trans (movingCircle c))
    (Path.trans_continuous_family _ continuous_movingTail _ continuous_movingCircle)
    (fun c : ℂ ↦ (Path.segment fiberBase (c + Complex.I / 8)).symm)
    (Path.symm_continuous_family _ continuous_movingTail)

/-- The residual half-twist sends the upper moving puncture to the fixed left puncture. -/
theorem halfTwist_artinCenter (t : I) : halfTwist (1 - (t : ℝ)) (artinCenter t) = -1 := by
  rw [halfTwist, twistProfile, twist_of_le 0 _ twistProfile_lt
    (by norm_num [Complex.normSq_eq_norm_sq, norm_artinCenter])]
  simp only [zero_add, sub_zero, artinCenter, ← Complex.exp_add]
  convert Complex.exp_pi_mul_I using 1
  congr 1
  push_cast
  ring

/-- Rotation about zero commutes with negation, for every residual angle. -/
theorem halfTwist_neg (s : ℝ) (z : ℂ) : halfTwist s (-z) = -halfTwist s z := by
  simp [halfTwist, twist]

/-- The twist is jointly continuous in its angle and its point. -/
theorem continuous_halfTwist_family : Continuous (fun p : ℝ × ℂ ↦ halfTwist p.1 p.2) := by
  change Continuous (fun p : ℝ × ℂ ↦ 0 + (p.2 - 0) *
    Complex.exp (((p.1 * Real.pi * twistProfile (Complex.normSq (p.2 - 0)) : ℝ) : ℂ) *
      Complex.I))
  fun_prop [twistProfile, profile]

/-- The two moving punctures stay two units apart. -/
theorem norm_neg_artinCenter_sub (t : I) :
    ‖-artinCenter t - artinCenter t‖ = 2 := by
  norm_num [show -artinCenter t - artinCenter t = (-2 : ℂ) * artinCenter t by ring,
    norm_mul, norm_artinCenter]

/-- Each moving meridian circle misses both moving holes and the stationary third hole. -/
theorem movingCircle_avoids (t s : I) : movingCircle (artinCenter t) s ≠ artinCenter t ∧
    movingCircle (artinCenter t) s ≠ -artinCenter t ∧ movingCircle (artinCenter t) s ≠ 3 := by
  refine ⟨?_, ?_, ?_⟩
  all_goals intro h
  all_goals have hr := movingCircle_radius (artinCenter t) s
  · norm_num [h] at hr
  · norm_num [h, norm_neg_artinCenter_sub] at hr
  · have hn := norm_sub_norm_le (3 : ℂ) (artinCenter t)
    norm_num [h, norm_artinCenter] at hr hn
    linarith

/-- Each tail misses the two moving punctures and the stationary third puncture. -/
theorem movingTail_avoids (t s : I) :
    Path.segment fiberBase (artinCenter t + Complex.I / 8) s ≠ artinCenter t ∧
    Path.segment fiberBase (artinCenter t + Complex.I / 8) s ≠ -artinCenter t ∧
    Path.segment fiberBase (artinCenter t + Complex.I / 8) s ≠ 3 := by
  have h := movingTail_above t s
  refine ⟨fun e ↦ ?_, fun e ↦ ?_, fun e ↦ ?_⟩
  all_goals simp only [e, Complex.neg_im, Complex.im_ofNat] at h
  all_goals linarith [artinCenter_im_nonneg t]

/-- The entire based loop avoids the three punctures before residual rotation. -/
theorem movingMeridian_avoids (t s : I) : movingMeridian (artinCenter t) s ≠ artinCenter t ∧
    movingMeridian (artinCenter t) s ≠ -artinCenter t ∧
    movingMeridian (artinCenter t) s ≠ 3 := by
  exact basedLoop_mem (S := {z | z ≠ artinCenter t ∧ z ≠ -artinCenter t ∧ z ≠ 3})
    _ _ (movingTail_avoids t) (movingCircle_avoids t) s

/-- A residual rotation fixes the third puncture. -/
theorem halfTwist_three (s : ℝ) : halfTwist s 3 = 3 := by
  exact twist_of_ge 0 _ twistProfile_lt (by norm_num)

theorem halfTwist_neg_artinCenter (t : I) :
    halfTwist (1 - (t : ℝ)) (-artinCenter t) = 1 := by
  simp [halfTwist_neg, halfTwist_artinCenter]

/-- Apply the remaining angle to the straight-tailed moving meridian. -/
noncomputable def artinQMotion (t : I) : Path fiberBase fiberBase :=
  mapPath (continuous_halfTwist (1 - (t : ℝ))) (halfTwist_fiberBase _)
    (halfTwist_fiberBase _) (movingMeridian (artinCenter t))

/-- The residual rotation brings the three avoided points back to the fixed punctures. -/
theorem artinQMotion_notMem (t s : I) : artinQMotion t s ∉ punctures := by
  rcases movingMeridian_avoids t s with ⟨hp, hq, hy⟩
  rintro (h | h | h)
  · exact hp (twist_injective 0 ((1 - (t : ℝ)) * Real.pi) twistProfile
      (h.trans (halfTwist_artinCenter t).symm))
  · exact hq (twist_injective 0 ((1 - (t : ℝ)) * Real.pi) twistProfile
      (h.trans (halfTwist_neg_artinCenter t).symm))
  · exact hy (twist_injective 0 ((1 - (t : ℝ)) * Real.pi) twistProfile
      (h.trans (halfTwist_three _).symm))

theorem continuous_artinCenter : Continuous artinCenter := by
  fun_prop [artinCenter]

/-- Joint continuity of the residual-rotation family. -/
theorem continuous_artinQMotion : Continuous (fun p : I × I ↦ artinQMotion p.1 p.2) := by
  exact continuous_halfTwist_family.comp
    ((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).prodMk
      (continuous_movingMeridian.comp
        ((continuous_artinCenter.comp continuous_fst).prodMk continuous_snd)))

/-- The initial loop is exactly the half-twisted marked `q`. -/
theorem artinQMotion_zero : artinQMotion 0 =
    mapPath (continuous_halfTwist 1) (halfTwist_fiberBase 1) (halfTwist_fiberBase 1) artinQ := by
  ext s
  simp [artinQMotion]
  simpa only [Complex.ofReal_one, artinQ] using congrArg
    (fun γ : Path fiberBase fiberBase ↦ halfTwist 1 (γ s)) (movingMeridian_ofReal 1)

/-- The terminal loop is exactly the marked `p`. -/
theorem artinQMotion_one : artinQMotion 1 = artinP := by
  ext s
  simp [artinQMotion, halfTwist, twist]
  simpa only [Complex.ofReal_neg, Complex.ofReal_one, artinP] using congrArg
    (fun γ : Path fiberBase fiberBase ↦ γ s) (movingMeridian_ofReal (-1))

/-- A jointly continuous family of fiber loops missing the holes gives a homotopy in the
bundle. The basepoint is fixed throughout the family (X l.734–739). -/
theorem fiberLoop_homotopic_of_family (P : I → Path fiberBase fiberBase)
    (hP : Continuous (fun ts : I × I ↦ P ts.1 ts.2))
    (hmiss : ∀ t s, P t s ∉ punctures) :
    (fiberLoop (P 0) (hmiss 0)).Homotopic (fiberLoop (P 1) (hmiss 1)) := by
  refine ⟨{
    toFun := fun ts ↦ ptA (P ts.1 ts.2, wUL)
    continuous_toFun := continuousOn_ptA.comp_continuous (hP.prodMk continuous_const)
      (fun ts ↦ ⟨hmiss ts.1 ts.2, wUL_mem⟩)
    map_zero_left := fun _ ↦ rfl
    map_one_left := fun _ ↦ rfl
    prop' := ?_ }⟩
  rintro t x (rfl | rfl)
  all_goals simp [fiberLoop, fibA, pathOn]

/-- The first planar Artin comparison `σ₁(q) ≃ p`, in the marked bundle fiber
(X l.734–739). No planar comparison is assumed. -/
theorem artinQ_halfTwist_homotopic :
    (fiberLoop
      (mapPath (continuous_halfTwist 1) (halfTwist_fiberBase 1) (halfTwist_fiberBase 1) artinQ)
      (fun s ↦ halfTwist_notMem (.inl rfl) (artinMeridian_notMem (.inr (.inl rfl)) s))).Homotopic
      bundleP := by
  simpa only [artinQMotion_zero, artinQMotion_one, bundleP, bundleMeridian, artinP] using
    fiberLoop_homotopic_of_family artinQMotion continuous_artinQMotion artinQMotion_notMem

/-- The first relation of (2.4), for the explicit marked loops of `BundleSpace`
(X l.738–739). -/
theorem bundleQ_trans_loopB_homotopic :
    (bundleQ.trans loopB).Homotopic (loopB.trans bundleP) := by
  exact (loopB_conj artinQ (artinMeridian_notMem (.inr (.inl rfl)))).trans
    ((Path.Homotopic.refl loopB).hcomp artinQ_halfTwist_homotopic)

/-- The first braid relation persists after the corner filling (X l.738–743). -/
theorem bundleQ_trans_loopB_homotopic_inO :
    ((bundleQ.map bundleContinuousInclusion.continuous).trans
      (loopB.map bundleContinuousInclusion.continuous)).Homotopic
    ((loopB.map bundleContinuousInclusion.continuous).trans (bundleP.map bundleContinuousInclusion.continuous)) := by
  simpa only [Path.map_trans] using bundleQ_trans_loopB_homotopic.map bundleContinuousInclusion

/-- The first field of `Pi1.BundleRel` holds unconditionally on the explicit marked loops
of `OSpace`, in the paper's path-order convention (X l.738–739). -/
theorem ospace_braid_q :
    (pathClass (loopB.map bundleContinuousInclusion.continuous))⁻¹ *
      pathClass (bundleQ.map bundleContinuousInclusion.continuous) *
      pathClass (loopB.map bundleContinuousInclusion.continuous) =
      pathClass (bundleP.map bundleContinuousInclusion.continuous) := by
  exact pathClass_conj bundleQ_trans_loopB_homotopic_inO

end ExoticS4.KnotBar
