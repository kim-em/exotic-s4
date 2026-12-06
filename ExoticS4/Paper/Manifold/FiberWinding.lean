import ExoticS4.Paper.Manifold.PantsDegree
import ExoticS4.Paper.Manifold.BundleLoops
import TauCeti.Analysis.Normed.Module.Connected

/-!
# Fiber winding and the slit transitions

The product of the directions from the two exchanged punctures and the
direction from the fixed puncture give the two fiber winding coordinates.
Moving the punctures along each actual twist provides a continuous real
lift of the change in each direction (X l.467–475, 569–581).
-/

noncomputable section

open Set Topology
open scoped unitInterval ContDiff

namespace ExoticS4.KnotBar

/-- The punctured fiber in the two slit charts (X l.467–468). -/
abbrev WindingFiber := ↥(puncturesᶜ : Set ℂ)

/-- The two sets of punctures preserved by the slit transitions (X l.569–574). -/
inductive FiberWindingPunctures
  | exchanged
  | fixed

namespace FiberWindingPunctures

private def product (k : FiberWindingPunctures) (T : ℂ → ℂ) (z : WindingFiber) : ℂ :=
  match k with
  | .exchanged => (T z - T (-1)) * (T z - T 1)
  | .fixed => T z - T 3

private theorem product_ne_zero (k : FiberWindingPunctures) {T : ℂ → ℂ}
    (hT : Function.Injective T) (z : WindingFiber) : k.product T z ≠ 0 := by
  have hz : (z : ℂ) ∉ punctures := z.property
  simp only [punctures, mem_insert_iff, mem_singleton_iff, not_or] at hz
  cases k with
  | exchanged =>
    exact mul_ne_zero (sub_ne_zero.mpr (hT.ne hz.1)) (sub_ne_zero.mpr (hT.ne hz.2.1))
  | fixed => exact sub_ne_zero.mpr (hT.ne hz.2.2)

private theorem continuous_product {D : Type} [TopologicalSpace D]
    (k : FiberWindingPunctures) (T : D → ℂ → ℂ) (z : D → WindingFiber)
    (hT : Continuous (fun p : D × ℂ ↦ T p.1 p.2)) (hz : Continuous z) :
    Continuous (fun p ↦ k.product (T p) (z p)) := by
  have hEval : Continuous (fun p ↦ T p (z p)) :=
    hT.comp (continuous_id.prodMk (continuous_subtypeVal.comp hz))
  have hConst (w : ℂ) : Continuous (fun p ↦ T p w) :=
    hT.comp (continuous_id.prodMk continuous_const)
  cases k <;> unfold product <;> fun_prop

/-- The phase of `(z+1)(z-1)` for the exchanged pair, or of `z-3` for the
fixed puncture (X l.569–574). -/
def phase (k : FiberWindingPunctures) : C(WindingFiber, Circle) :=
  ⟨fun z ↦ PantsShear.circlePhase (k.product id z) (k.product_ne_zero Function.injective_id z),
    (PantsShear.contDiffOn_phase.continuousOn.comp_continuous
      (k.continuous_product (fun _ ↦ id) id continuous_snd continuous_id)
      (k.product_ne_zero Function.injective_id)).subtype_mk _⟩

/-- In the slit coordinate the exchanged-puncture phase is that of
`(z+1)(z-1)`. -/
theorem phase_exchanged_eq (z : WindingFiber) (h : ((z : ℂ) + 1) * ((z : ℂ) - 1) ≠ 0) :
    phase .exchanged z = PantsShear.circlePhase (((z : ℂ) + 1) * ((z : ℂ) - 1)) h := by
  apply Circle.ext
  change PantsShear.phase ((id (z : ℂ) - id (-1)) * (id (z : ℂ) - id 1)) =
    PantsShear.phase (((z : ℂ) + 1) * ((z : ℂ) - 1))
  simp

/-- In the slit coordinate the fixed-puncture phase is that of `z-3`. -/
theorem phase_fixed_eq (z : WindingFiber) (h : (z : ℂ) - 3 ≠ 0) :
    phase .fixed z = PantsShear.circlePhase ((z : ℂ) - 3) h := rfl

private def twistPhase (k : FiberWindingPunctures) (c : ℂ) (θ : ℝ) :
    C(I × WindingFiber, Circle) where
  toFun p := PantsShear.circlePhase
    (k.product (twist c ((p.1 : ℝ) * θ) twistProfile) p.2)
    (k.product_ne_zero (twist_injective _ _ _) p.2)
  continuous_toFun := by
    let F (p : I × WindingFiber) := twist c ((p.1 : ℝ) * θ) twistProfile
    have hT : Continuous (fun p : (I × WindingFiber) × ℂ ↦ F p.1 p.2) := by
      dsimp only [F]
      unfold twist
      have hρ : Continuous twistProfile := (contDiff_profile _ _).continuous
      fun_prop
    have hp : Continuous (fun p : I × WindingFiber ↦ k.product (F p) p.2) :=
      k.continuous_product F Prod.snd hT continuous_snd
    exact (PantsShear.contDiffOn_phase.continuousOn.comp_continuous hp
      (fun p ↦ k.product_ne_zero (twist_injective _ _ _) p.2)).subtype_mk _

private theorem twistPhase_zero (k : FiberWindingPunctures) (c : ℂ) (θ : ℝ)
    (z : WindingFiber) : k.twistPhase c θ (0, z) = k.phase z := by
  have h : twist c ((0 : ℝ) * θ) twistProfile = id := by
    ext x
    simp [twist]
  apply Circle.ext
  change PantsShear.phase (k.product (twist c ((0 : ℝ) * θ) twistProfile) z) =
    PantsShear.phase (k.product id z)
  rw [h]

private def phaseRatio (k : FiberWindingPunctures) (c : ℂ) (θ : ℝ) :
    C(I × WindingFiber, Circle) :=
  k.twistPhase c θ / k.phase.comp ⟨Prod.snd, continuous_snd⟩

private theorem phaseRatio_zero (k : FiberWindingPunctures) (c : ℂ) (θ : ℝ)
    (z : WindingFiber) : k.phaseRatio c θ (0, z) = 1 := by
  change k.twistPhase c θ (0, z) / k.phase z = 1
  rw [twistPhase_zero, div_self']

private theorem angleLiftStart (k : FiberWindingPunctures) (c : ℂ) (θ : ℝ)
    (z : WindingFiber) : k.phaseRatio c θ (0, z) = Circle.exp 0 :=
  (k.phaseRatio_zero c θ z).trans Circle.exp_zero.symm

/-- A continuous lift of the phase change after the twist about `c`. The
angle is lifted starting at zero while the punctures move with the twist. -/
def twistAngle (k : FiberWindingPunctures) (c : ℂ) (θ : ℝ) : C(WindingFiber, ℝ) :=
  (Circle.isCoveringMap_exp.liftHomotopy (k.phaseRatio c θ) (.const _ 0)
    (k.angleLiftStart c θ)).comp ⟨fun z ↦ (1, z), continuous_const.prodMk continuous_id⟩

private theorem exp_twistAngle (k : FiberWindingPunctures) (c : ℂ) (θ : ℝ)
    (z : WindingFiber) : Circle.exp (k.twistAngle c θ z) =
      k.twistPhase c θ (1, z) / k.phase z :=
  congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts (k.phaseRatio c θ)
    (.const _ 0) (k.angleLiftStart c θ)) (1, z)

/-- The real phase correction on the lower-left component of the slit
overlap. The inverse half-twist exchanges the two punctures in the paired
factor and fixes the third (X l.469–470, 571–574). -/
theorem exp_halfTwistAngle (k : FiberWindingPunctures) (z : WindingFiber) :
    Circle.exp (k.twistAngle 0 (-Real.pi) z) =
      k.phase ⟨halfTwist (-1) z, halfTwist_notMem (.inr rfl) z.property⟩ / k.phase z := by
  rw [exp_twistAngle]
  apply congrArg (fun p : Circle ↦ p / k.phase z)
  apply Circle.ext
  change PantsShear.phase (k.product (twist 0 ((1 : ℝ) * -Real.pi) twistProfile) z) =
    PantsShear.phase (k.product id ⟨halfTwist (-1) z, _⟩)
  have hT : twist 0 ((1 : ℝ) * -Real.pi) twistProfile = halfTwist (-1) := by
    simp [halfTwist]
  rw [hT]
  obtain ⟨hp, hq, hy⟩ := halfTwist_punctures (s := -1) (.inr rfl)
  apply congrArg PantsShear.phase
  cases k <;> simp [product, hp, hq, hy, mul_comm]

/-- The real phase correction on the lower-right component of the slit
overlap. The positive full twist fixes all three punctures
(X l.469–470, 571–574). -/
theorem exp_fullTwistAngle (k : FiberWindingPunctures) (z : WindingFiber) :
    Circle.exp (k.twistAngle 2 (2 * Real.pi) z) =
      k.phase ⟨fullTwist 1 z, fullTwist_notMem (.inl rfl) z.property⟩ / k.phase z := by
  rw [exp_twistAngle]
  apply congrArg (fun p : Circle ↦ p / k.phase z)
  apply Circle.ext
  change PantsShear.phase (k.product (twist 2 ((1 : ℝ) * (2 * Real.pi)) twistProfile) z) =
    PantsShear.phase (k.product id ⟨fullTwist 1 z, _⟩)
  have hT : twist 2 ((1 : ℝ) * (2 * Real.pi)) twistProfile = fullTwist 1 := by
    simp [fullTwist]
  rw [hT]
  obtain ⟨hp, hq, hy⟩ := fullTwist_punctures (s := 1) (.inl rfl)
  apply congrArg PantsShear.phase
  cases k <;> simp [product, hp, hq, hy]

private def cornerFiberNeighborhood : Set ℂ := Metric.ball (1 : ℂ) (1 / 8) \ {1}

private theorem cornerFiberNeighborhood_subset : cornerFiberNeighborhood ⊆ puncturesᶜ := by
  intro z hz
  have h : ‖z - 1‖ < 1 / 8 := by simpa only [Metric.mem_ball, dist_eq_norm] using hz.1
  simp only [mem_compl_iff, punctures, mem_insert_iff, mem_singleton_iff]
  rintro (rfl | rfl | rfl)
  · norm_num at h
  · exact hz.2 rfl
  · norm_num at h

private def cornerFiberInclusion : C(↥cornerFiberNeighborhood, WindingFiber) :=
  ⟨fun z ↦ ⟨z, cornerFiberNeighborhood_subset z.property⟩, continuous_subtypeVal.subtype_mk _⟩

private def cornerNormalizationPoint : ↥cornerFiberNeighborhood :=
  ⟨1 + Complex.I / 16, by
    constructor
    · rw [Metric.mem_ball, dist_eq_norm]
      rw [add_sub_cancel_left, norm_div, Complex.norm_I]
      norm_num
    · intro h
      have hi := congrArg Complex.im h
      norm_num [Complex.div_ofNat_im] at hi⟩

private theorem fullTwist_fixed_nearCorner {z : ℂ} (h : ‖z - 1‖ < 1 / 8) :
    fullTwist 1 z = z := by
  apply fullTwist_of_inner 1 (.inl rfl)
  have hnorm : ‖z - 2‖ < 9 / 8 := calc
    ‖z - 2‖ = ‖(z - 1) - 1‖ := by rw [sub_sub]; norm_num
    _ ≤ ‖z - 1‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ < _ := by rw [norm_one]; linarith
  rw [Complex.normSq_eq_norm_sq]
  nlinarith [norm_nonneg (z - 2)]

private theorem exp_fullTwistAngle_nearCorner (k : FiberWindingPunctures)
    (z : WindingFiber) (h : ‖(z : ℂ) - 1‖ < 1 / 8) :
    Circle.exp (k.twistAngle 2 (2 * Real.pi) z) = 1 := by
  rw [exp_fullTwistAngle]
  have he : (⟨fullTwist 1 z, fullTwist_notMem (.inl rfl) z.property⟩ : WindingFiber) = z :=
    Subtype.ext (fullTwist_fixed_nearCorner h)
  rw [he, div_self']

/-- The positive full-twist angle with its lift normalized to zero on the
corner attaching neighborhood at the puncture `q` (X l.513–518). -/
def cornerNormalizedAngle (k : FiberWindingPunctures) : C(WindingFiber, ℝ) :=
  k.twistAngle 2 (2 * Real.pi) -
    .const _ (k.twistAngle 2 (2 * Real.pi) (cornerFiberInclusion cornerNormalizationPoint))

theorem exp_cornerNormalizedAngle (k : FiberWindingPunctures) (z : WindingFiber) :
    Circle.exp (k.cornerNormalizedAngle z) = Circle.exp (k.twistAngle 2 (2 * Real.pi) z) := by
  change Circle.exp (k.twistAngle 2 (2 * Real.pi) z -
    k.twistAngle 2 (2 * Real.pi) (cornerFiberInclusion cornerNormalizationPoint)) = _
  have hn : ‖(cornerFiberInclusion cornerNormalizationPoint : ℂ) - 1‖ < 1 / 8 := by
    change ‖(cornerNormalizationPoint : ℂ) - 1‖ < 1 / 8
    simpa only [Metric.mem_ball, dist_eq_norm] using cornerNormalizationPoint.property.1
  rw [Circle.exp_sub, exp_fullTwistAngle_nearCorner k _ hn, div_one]

/-- The real phase correction vanishes wherever the monomial corner chart
attaches near the puncture `q` (X l.513–518). -/
theorem cornerNormalizedAngle_zero (k : FiberWindingPunctures) (z : WindingFiber)
    (h : ‖(z : ℂ) - 1‖ < 1 / 8) : k.cornerNormalizedAngle z = 0 := by
  have hpc : IsPathConnected cornerFiberNeighborhood :=
    TauCeti.isPathConnected_ball_sdiff_singleton
      (by simp [Complex.rank_real_complex]) (1 : ℂ) (r := 1 / 8) (by norm_num)
  let : PathConnectedSpace ↥cornerFiberNeighborhood :=
    isPathConnected_iff_pathConnectedSpace.mp hpc
  have hexp (w : ↥cornerFiberNeighborhood) :
      Circle.exp (k.twistAngle 2 (2 * Real.pi) (cornerFiberInclusion w)) = Circle.exp 0 :=
    (exp_fullTwistAngle_nearCorner k (cornerFiberInclusion w)
      (by
        change ‖(w : ℂ) - 1‖ < 1 / 8
        simpa only [Metric.mem_ball, dist_eq_norm] using w.property.1)).trans Circle.exp_zero.symm
  obtain ⟨c, hc⟩ := Circle.exists_forall_eq_add_of_exp_eq
    (show Continuous (fun w : ↥cornerFiberNeighborhood ↦
      k.twistAngle 2 (2 * Real.pi) (cornerFiberInclusion w)) from
      (k.twistAngle 2 (2 * Real.pi)).continuous.comp cornerFiberInclusion.continuous)
    continuous_const hexp
  have hz : (z : ℂ) ≠ 1 := fun e ↦ z.property (by simp [punctures, e])
  let w : ↥cornerFiberNeighborhood :=
    ⟨z, ⟨by simpa only [Metric.mem_ball, dist_eq_norm] using h, hz⟩⟩
  have hw : cornerFiberInclusion w = z := Subtype.ext rfl
  change k.twistAngle 2 (2 * Real.pi) z -
    k.twistAngle 2 (2 * Real.pi) (cornerFiberInclusion cornerNormalizationPoint) = 0
  rw [← hw, hc w, hc cornerNormalizationPoint, sub_self]

private def overlapFiber : C(↥overlapSet, WindingFiber) :=
  ⟨fun p ↦ ⟨p.val.1, p.property.1⟩,
    (continuous_fst.comp continuous_subtypeVal).subtype_mk _⟩

/-- A continuous real lift of the change of the winding coordinate on the
actual slit overlap. It is zero on the upper half-plane, where the two
trivializations agree (X l.469–475, 571–574). -/
def overlapAngle (k : FiberWindingPunctures) : C(↥overlapSet, ℝ) where
  toFun p :=
    if 0 < p.val.2.im then 0
    else if p.val.2.re < 1 / 2 then k.twistAngle 0 (-Real.pi) (overlapFiber p)
    else k.cornerNormalizedAngle (overlapFiber p)
  continuous_toFun := by
    let re : ↥overlapSet → ℝ := fun p ↦ p.val.2.re
    let im : ↥overlapSet → ℝ := fun p ↦ p.val.2.im
    have hre : Continuous re := Complex.continuous_re.comp
      (continuous_snd.comp continuous_subtypeVal)
    have him : Continuous im := Complex.continuous_im.comp
      (continuous_snd.comp continuous_subtypeVal)
    rw [continuous_iff_continuousAt]
    intro p
    rcases lt_or_gt_of_ne p.property.2.2 with hp | hp
    · have him' : ∀ᶠ q in 𝓝 p, im q < 0 :=
        (isOpen_lt him continuous_const).mem_nhds hp
      rcases lt_or_gt_of_ne p.property.2.1 with hl | hr
      · have hre' : ∀ᶠ q in 𝓝 p, re q < 1 / 2 :=
          (isOpen_lt hre continuous_const).mem_nhds hl
        apply ((k.twistAngle 0 (-Real.pi)).continuous.comp overlapFiber.continuous).continuousAt
          |>.congr_of_eventuallyEq
        filter_upwards [him', hre'] with q hq hq'
        have hi : ¬ 0 < q.val.2.im := not_lt.mpr hq.le
        exact (ite_eq_right hi).trans (ite_eq_left hq')
      · have hre' : ∀ᶠ q in 𝓝 p, 1 / 2 < re q :=
          (isOpen_lt continuous_const hre).mem_nhds hr
        apply (k.cornerNormalizedAngle.continuous.comp overlapFiber.continuous).continuousAt
          |>.congr_of_eventuallyEq
        filter_upwards [him', hre'] with q hq hq'
        have hi : ¬ 0 < q.val.2.im := not_lt.mpr hq.le
        exact (ite_eq_right hi).trans (ite_eq_right (not_lt.mpr hq'.le))
    · have him' : ∀ᶠ q in 𝓝 p, 0 < im q :=
        (isOpen_lt continuous_const him).mem_nhds hp
      apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [him'] with q hq
      exact ite_eq_left hq

/-- Exponentiating the real comparison gives the ratio of the two winding
coordinates on every component of the slit overlap (X l.469–475). -/
theorem exp_overlapAngle (k : FiberWindingPunctures) (p : ↥overlapSet) :
    Circle.exp (k.overlapAngle p) =
      k.phase ⟨pw (-1) p.val.2 p.val.1, pw_notMem_punctures (.inr rfl) _ p.property.1⟩ /
        k.phase (overlapFiber p) := by
  rcases lt_or_gt_of_ne p.property.2.2 with hl | hu
  · rcases lt_or_gt_of_ne p.property.2.1 with hL | hR
    · simpa only [overlapAngle, ContinuousMap.coe_mk, ite_eq_right (not_lt.mpr hl.le),
        ite_eq_left hL, pw_of_lowerLeft _ hl hL, overlapFiber] using
        k.exp_halfTwistAngle (overlapFiber p)
    · simpa only [overlapAngle, ContinuousMap.coe_mk, ite_eq_right (not_lt.mpr hl.le),
        ite_eq_right (not_lt.mpr hR.le), pw_of_lowerRight _ hl hR, neg_neg,
        exp_cornerNormalizedAngle, overlapFiber] using
        k.exp_fullTwistAngle (overlapFiber p)
  · simp [overlapAngle, hu, pw_of_im_pos _ hu, overlapFiber]

/-- All the slit overlap corrections vanish on the part used to attach the
corner filling (X l.513–518). -/
theorem overlapAngle_zero_nearCorner (k : FiberWindingPunctures) (p : ↥overlapSet)
    (hw : 1 / 2 < p.val.2.re) (hf : ‖p.val.1 - 1‖ < 1 / 8) : k.overlapAngle p = 0 := by
  by_cases hi : 0 < p.val.2.im
  · simp only [overlapAngle, ContinuousMap.coe_mk, ite_eq_left hi]
  · simpa only [overlapAngle, ContinuousMap.coe_mk, ite_eq_right hi,
      ite_eq_right (not_lt.mpr hw.le)] using k.cornerNormalizedAngle_zero (overlapFiber p) hf

end FiberWindingPunctures
end ExoticS4.KnotBar
