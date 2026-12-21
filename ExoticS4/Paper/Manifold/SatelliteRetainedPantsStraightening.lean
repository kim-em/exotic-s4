import ExoticS4.Paper.Manifold.SatelliteBoundaryHandleComplement

/-! # Vertical coordinates for the retained planar annulus

The inner boundary left by the band cut at X l.1445–1451 has two circular
arcs joined by horizontal segments. Vertical reparametrization replaces
its narrow central part by a constant-width strip, while fixing the
original outer cuff. The product height is unchanged.
-/

open Set Topology CategoryTheory Limits
open scoped unitInterval

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.BandDisk

/-- Distance along the real segment to its nearer endpoint, extended by
zero outside that segment (X l.1445–1451). -/
def endpointDistance (x : ℝ) : ℝ := max 0 (min x (1 - x))

/-- Half-height of the removed planar region over the joining segment
(X l.1445–1451). -/
def bandHeight (x : ℝ) : ℝ := max (1 / 8) (Real.sqrt (1 / 16 - endpointDistance x ^ 2))

/-- The circular outer boundary height, with the real coordinate clamped
to the joining segment (X l.1445–1451). -/
def outerHeight (x : ℝ) : ℝ := Real.sqrt (4 - (max 0 (min x 1)) ^ 2)

private theorem bandHeight_pos (x : ℝ) : 0 < bandHeight x :=
  lt_of_lt_of_le (by norm_num) (le_max_left _ _)

private theorem bandHeight_le (x : ℝ) : bandHeight x ≤ 1 / 4 := by
  exact max_le (by norm_num)
    ((Real.sqrt_le_sqrt (sub_le_self _ (sq_nonneg _))).trans (by norm_num))

private theorem outerHeight_one_le (x : ℝ) : 1 ≤ outerHeight x := by
  exact Real.le_sqrt_of_sq_le (by
    nlinarith [le_max_left (0 : ℝ) (min x 1),
      max_le (show (0 : ℝ) ≤ 1 by norm_num) (min_le_right x 1)])

private def verticalSlope (x : ℝ) : ℝ :=
  (outerHeight x - 1 / 4) / (outerHeight x - bandHeight x)

private def verticalOffset (x : ℝ) : ℝ := 1 / 4 - verticalSlope x * bandHeight x

/-- The vertical coordinate change sends the inner half-height to `1/4`
and fixes the outer circular height (X l.1445–1451). -/
def verticalReparametrization (x y : ℝ) : ℝ :=
  max (min ((1 / 4 / bandHeight x) * y)
    (verticalSlope x * y + verticalOffset x))
    (verticalSlope x * y - verticalOffset x)

private theorem verticalSlope_pos (x : ℝ) : 0 < verticalSlope x := by
  exact div_pos (by linarith [outerHeight_one_le x])
    (by linarith [outerHeight_one_le x, bandHeight_le x])

private theorem strictMono_min {f g : ℝ → ℝ} (hf : StrictMono f) (hg : StrictMono g) :
    StrictMono fun y ↦ min (f y) (g y) :=
  fun _ _ h ↦ lt_min ((min_le_left _ _).trans_lt (hf h))
    ((min_le_right _ _).trans_lt (hg h))

private theorem strictMono_max {f g : ℝ → ℝ} (hf : StrictMono f) (hg : StrictMono g) :
    StrictMono fun y ↦ max (f y) (g y) :=
  fun _ _ h ↦ max_lt ((hf h).trans_le (le_max_left _ _))
    ((hg h).trans_le (le_max_right _ _))

/-- Each vertical fiber is reparametrized in strictly increasing order
(X l.1445–1451). -/
theorem verticalReparametrization_strictMono (x : ℝ) :
    StrictMono (verticalReparametrization x) := by
  exact strictMono_max
    (strictMono_min (strictMono_id.const_mul (div_pos (by norm_num) (bandHeight_pos x)))
      ((strictMono_id.const_mul (verticalSlope_pos x)).add_const _))
    (fun _ _ h ↦ sub_lt_sub_right (mul_lt_mul_of_pos_left h (verticalSlope_pos x)) _)

private theorem continuous_bandHeight : Continuous bandHeight := by
  unfold bandHeight endpointDistance
  fun_prop

private theorem continuous_outerHeight : Continuous outerHeight := by
  unfold outerHeight
  fun_prop

private theorem continuous_verticalSlope : Continuous verticalSlope := by
  exact (continuous_outerHeight.sub continuous_const).div
    (continuous_outerHeight.sub continuous_bandHeight)
    (fun x ↦ ne_of_gt (by linarith [outerHeight_one_le x, bandHeight_le x]))

private theorem continuous_verticalOffset : Continuous verticalOffset :=
  continuous_const.sub (continuous_verticalSlope.mul continuous_bandHeight)

/-- The coordinate change is jointly continuous, including at the two
junctions of its linear pieces (X l.1445–1451). -/
theorem continuous_verticalReparametrization :
    Continuous fun q : ℝ × ℝ ↦ verticalReparametrization q.1 q.2 := by
  exact (((continuous_const.div (continuous_bandHeight.comp continuous_fst)
    (fun q ↦ (bandHeight_pos q.1).ne')).mul continuous_snd).min
      (((continuous_verticalSlope.comp continuous_fst).mul continuous_snd).add
        (continuous_verticalOffset.comp continuous_fst))).max
    (((continuous_verticalSlope.comp continuous_fst).mul continuous_snd).sub
      (continuous_verticalOffset.comp continuous_fst))

private theorem verticalOffset_nonneg (x : ℝ) : 0 ≤ verticalOffset x := by
  unfold verticalOffset verticalSlope
  apply sub_nonneg.mpr
  rw [div_mul_eq_mul_div, div_le_iff₀ (show 0 < outerHeight x - bandHeight x by
    linarith [outerHeight_one_le x, bandHeight_le x])]
  nlinarith [mul_nonneg (show 0 ≤ outerHeight x by linarith [outerHeight_one_le x])
    (show 0 ≤ 1 / 4 - bandHeight x by linarith [bandHeight_le x])]

private theorem verticalReparametrization_bandHeight (x : ℝ) :
    verticalReparametrization x (bandHeight x) = 1 / 4 := by
  simp only [verticalReparametrization, div_mul_cancel₀ _ (bandHeight_pos x).ne',
    verticalOffset, add_sub_cancel, min_self]
  exact max_eq_left (by linarith [show 0 ≤ 1 / 4 - verticalSlope x * bandHeight x from
    verticalOffset_nonneg x])

private theorem verticalReparametrization_neg_bandHeight (x : ℝ) :
    verticalReparametrization x (-bandHeight x) = -(1 / 4) := by
  simp only [verticalReparametrization, mul_neg,
    div_mul_cancel₀ _ (bandHeight_pos x).ne', verticalOffset]
  rw [min_eq_left (by linarith [show 0 ≤ 1 / 4 - verticalSlope x * bandHeight x from
    verticalOffset_nonneg x])]
  rw [show -(verticalSlope x * bandHeight x) -
    (1 / 4 - verticalSlope x * bandHeight x) = -(1 / 4) by ring]
  exact max_self _

private theorem verticalSlope_outer (x : ℝ) :
    verticalSlope x * (outerHeight x - bandHeight x) = outerHeight x - 1 / 4 := by
  exact div_mul_cancel₀ _ (ne_of_gt (show 0 < outerHeight x - bandHeight x by
    linarith [outerHeight_one_le x, bandHeight_le x]))

private theorem verticalReparametrization_outerHeight (x : ℝ) :
    verticalReparametrization x (outerHeight x) = outerHeight x := by
  have hu : verticalSlope x * outerHeight x + verticalOffset x = outerHeight x := by
    dsimp only [verticalOffset]
    linear_combination verticalSlope_outer x
  rw [verticalReparametrization, hu, min_eq_right (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (show 1 ≤ 1 / 4 / bandHeight x from
        (le_div_iff₀ (bandHeight_pos x)).mpr (by simpa only [one_mul] using bandHeight_le x))
      (show 0 ≤ outerHeight x by linarith [outerHeight_one_le x])),
    max_eq_left (by linarith [verticalOffset_nonneg x])]

private theorem verticalReparametrization_neg_outerHeight (x : ℝ) :
    verticalReparametrization x (-outerHeight x) = -outerHeight x := by
  have hl : verticalSlope x * (-outerHeight x) - verticalOffset x = -outerHeight x := by
    dsimp only [verticalOffset]
    linear_combination -verticalSlope_outer x
  rw [verticalReparametrization, hl, max_eq_right (le_trans (min_le_left _ _) (by
    simpa only [one_mul] using mul_le_mul_of_nonpos_right
      (show 1 ≤ 1 / 4 / bandHeight x from
        (le_div_iff₀ (bandHeight_pos x)).mpr (by simpa only [one_mul] using bandHeight_le x))
      (show -outerHeight x ≤ 0 by linarith [outerHeight_one_le x])))]

private theorem endpointDistance_eq_zero {x : ℝ} (hx : x ≤ 0 ∨ 1 ≤ x) :
    endpointDistance x = 0 := by
  exact max_eq_left (hx.elim (fun h ↦ (min_le_left _ _).trans h)
    (fun h ↦ (min_le_right _ _).trans (by linarith)))

private theorem bandHeight_eq_quarter {x : ℝ} (hx : x ≤ 0 ∨ 1 ≤ x) :
    bandHeight x = 1 / 4 := by
  norm_num [bandHeight, endpointDistance_eq_zero hx]

private theorem verticalReparametrization_of_bandHeight {x : ℝ}
    (hx : bandHeight x = 1 / 4) (y : ℝ) : verticalReparametrization x y = y := by
  simp only [verticalReparametrization, verticalOffset, verticalSlope, hx,
    div_self (ne_of_gt (show 0 < outerHeight x - 1 / 4 by linarith [outerHeight_one_le x])),
    div_self (show (1 / 4 : ℝ) ≠ 0 by norm_num), one_mul, sub_self, add_zero, sub_zero,
    min_self, max_self]

/-- The change is the identity off the joining real segment
(X l.1445–1451). -/
theorem verticalReparametrization_outside {x : ℝ} (hx : x ≤ 0 ∨ 1 ≤ x) (y : ℝ) :
    verticalReparametrization x y = y :=
  verticalReparametrization_of_bandHeight (bandHeight_eq_quarter hx) y

private theorem outerHeight_sq {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    outerHeight x ^ 2 = 4 - x ^ 2 := by
  simp only [outerHeight, min_eq_left hx.2, max_eq_right hx.1]
  exact Real.sq_sqrt (by nlinarith [hx.1, hx.2])

private theorem norm_le_two_iff {z : ℂ} (hx : z.re ∈ Icc (0 : ℝ) 1) :
    ‖z‖ ≤ 2 ↔ |z.im| ≤ outerHeight z.re := by
  exact ⟨fun h ↦ by
    nlinarith [Complex.sq_norm_sub_sq_re z, outerHeight_sq hx,
      sq_abs z.im, abs_nonneg z.im, outerHeight_one_le z.re, norm_nonneg z],
    fun h ↦ by
      nlinarith [Complex.sq_norm_sub_sq_re z, outerHeight_sq hx,
        sq_abs z.im, abs_nonneg z.im, outerHeight_one_le z.re, norm_nonneg z]⟩

/-- The explicit planar change leaves the real coordinate unchanged
(X l.1445–1451). -/
def planarReparametrization (z : ℂ) : ℂ := ⟨z.re, verticalReparametrization z.re z.im⟩

private theorem continuous_planarReparametrization : Continuous planarReparametrization := by
  change Continuous fun z : ℂ ↦ Complex.mk z.re (verticalReparametrization z.re z.im)
  simp only [Complex.mk_eq_add_mul_I]
  exact (Complex.continuous_ofReal.comp Complex.continuous_re).add
    ((Complex.continuous_ofReal.comp (continuous_verticalReparametrization.comp
      (Complex.continuous_re.prodMk Complex.continuous_im))).mul continuous_const)

private theorem verticalReparametrization_abs_outer (x y : ℝ) :
    |verticalReparametrization x y| ≤ outerHeight x ↔ |y| ≤ outerHeight x := by
  simpa only [abs_le, verticalReparametrization_neg_outerHeight,
    verticalReparametrization_outerHeight] using
    (show (verticalReparametrization x (-outerHeight x) ≤ verticalReparametrization x y ∧
        verticalReparametrization x y ≤ verticalReparametrization x (outerHeight x)) ↔
      (-outerHeight x ≤ y ∧ y ≤ outerHeight x) from
      and_congr (verticalReparametrization_strictMono x).le_iff_le
        (verticalReparametrization_strictMono x).le_iff_le)

private theorem planarReparametrization_norm_le (z : ℂ) :
    ‖planarReparametrization z‖ ≤ 2 ↔ ‖z‖ ≤ 2 := by
  by_cases hx : z.re ∈ Icc (0 : ℝ) 1
  · exact (norm_le_two_iff (z := planarReparametrization z) hx).trans
      ((verticalReparametrization_abs_outer z.re z.im).trans (norm_le_two_iff hx).symm)
  · have ho : z.re ≤ 0 ∨ 1 ≤ z.re := by
      grind only [mem_Icc]
    simp only [planarReparametrization, verticalReparametrization_outside ho,
      Complex.eta]

/-- The planar reparametrization restricted to the original closed outer
disk; it uses that disk's original subspace topology (X l.1445–1451). -/
def outerDiskReparametrization :
    C(Metric.closedBall (0 : ℂ) 2, Metric.closedBall (0 : ℂ) 2) :=
  ⟨fun z ↦ ⟨planarReparametrization z,
      mem_closedBall_zero_iff.mpr ((planarReparametrization_norm_le z).mpr
        (mem_closedBall_zero_iff.mp z.property))⟩,
    (continuous_planarReparametrization.comp continuous_subtypeVal).subtype_mk _⟩

private theorem outerDiskReparametrization_injective :
    Function.Injective outerDiskReparametrization := by
  intro z w h
  have hx : z.val.re = w.val.re := congrArg (fun q ↦ q.val.re) h
  exact Subtype.ext (Complex.ext hx ((verticalReparametrization_strictMono w.val.re).injective
    (by simpa only [outerDiskReparametrization, ContinuousMap.coe_mk,
      planarReparametrization, hx] using congrArg (fun q ↦ q.val.im) h)))

private theorem outerDiskReparametrization_surjective :
    Function.Surjective outerDiskReparametrization := by
  intro z
  by_cases hx : z.val.re ∈ Icc (0 : ℝ) 1
  · have hz : |z.val.im| ≤ outerHeight z.val.re :=
      (norm_le_two_iff hx).mp (mem_closedBall_zero_iff.mp z.property)
    have hzc : z.val.im ∈ Icc
        (verticalReparametrization z.val.re (-outerHeight z.val.re))
        (verticalReparametrization z.val.re (outerHeight z.val.re)) := by
      simpa only [verticalReparametrization_neg_outerHeight,
        verticalReparametrization_outerHeight, mem_Icc] using abs_le.mp hz
    obtain ⟨y, hy, he⟩ := intermediate_value_Icc
      (show -outerHeight z.val.re ≤ outerHeight z.val.re by linarith [outerHeight_one_le z.val.re])
      ((continuous_verticalReparametrization.comp
        (continuous_const.prodMk continuous_id)).continuousOn) hzc
    exact ⟨⟨Complex.mk z.val.re y, mem_closedBall_zero_iff.mpr
      ((norm_le_two_iff (z := Complex.mk z.val.re y) hx).mpr (abs_le.mpr hy))⟩,
      Subtype.ext (Complex.ext rfl he)⟩
  · have ho : z.val.re ≤ 0 ∨ 1 ≤ z.val.re := by
      grind only [mem_Icc]
    exact ⟨z, Subtype.ext (Complex.ext rfl (verticalReparametrization_outside ho z.val.im))⟩

/-- A homeomorphism of the actual closed outer disk, obtained from the
explicit monotone vertical coordinates (X l.1445–1451). -/
def outerDiskHomeomorph : Metric.closedBall (0 : ℂ) 2 ≃ₜ Metric.closedBall (0 : ℂ) 2 :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective outerDiskReparametrization
      ⟨outerDiskReparametrization_injective, outerDiskReparametrization_surjective⟩)
    outerDiskReparametrization.continuous

/-- The homeomorphism uses the displayed planar map at every point
(X l.1445–1451). -/
@[simp] theorem outerDiskHomeomorph_apply_val (z : Metric.closedBall (0 : ℂ) 2) :
    (outerDiskHomeomorph z).val = planarReparametrization z.val := rfl

private theorem verticalReparametrization_outer_circle {z : ℂ} (hz : ‖z‖ = 2) :
    verticalReparametrization z.re z.im = z.im := by
  by_cases hx : z.re ∈ Icc (0 : ℝ) 1
  · have hs : z.im ^ 2 = outerHeight z.re ^ 2 := by
      nlinarith [Complex.sq_norm_sub_sq_re z, outerHeight_sq hx]
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp hs).elim
      (fun h ↦ h.symm ▸ verticalReparametrization_outerHeight z.re)
      (fun h ↦ h.symm ▸ verticalReparametrization_neg_outerHeight z.re)
  · exact verticalReparametrization_outside (by grind only [mem_Icc]) _

/-- The original outer cuff is fixed pointwise, including its circle
parameter (X l.1445–1451). -/
theorem planarReparametrization_outerCuff (w : Circle) :
    planarReparametrization (outerCuff w : ℂ) = (outerCuff w : ℂ) := by
  exact Complex.ext rfl (verticalReparametrization_outer_circle (by simp [outerCuff]))

private theorem verticalReparametrization_abs_inner (x y : ℝ) :
    1 / 4 ≤ |verticalReparametrization x y| ↔ bandHeight x ≤ |y| := by
  have h : |verticalReparametrization x y| < 1 / 4 ↔ |y| < bandHeight x := by
    simpa only [abs_lt, verticalReparametrization_neg_bandHeight,
      verticalReparametrization_bandHeight] using
      (show (verticalReparametrization x (-bandHeight x) < verticalReparametrization x y ∧
          verticalReparametrization x y < verticalReparametrization x (bandHeight x)) ↔
        (-bandHeight x < y ∧ y < bandHeight x) from
        and_congr (verticalReparametrization_strictMono x).lt_iff_lt
          (verticalReparametrization_strictMono x).lt_iff_lt)
  simpa only [not_lt] using not_congr h

private theorem norm_quarter_iff (z : ℂ) :
    1 / 4 ≤ ‖z‖ ↔ 1 / 16 - z.re ^ 2 ≤ z.im ^ 2 := by
  exact ⟨fun h ↦ by nlinarith [Complex.sq_norm_sub_sq_re z],
    fun h ↦ by nlinarith [Complex.sq_norm_sub_sq_re z, norm_nonneg z]⟩

private theorem bandHeight_le_abs_iff {z : ℂ} (hx : z.re ∈ Icc (0 : ℝ) 1) :
    bandHeight z.re ≤ |z.im| ↔
      1 / 8 ≤ |z.im| ∧ 1 / 4 ≤ ‖z‖ ∧ 1 / 4 ≤ ‖z - 1‖ := by
  rw [bandHeight, max_le_iff, Real.sqrt_le_left (abs_nonneg _)]
  simp only [norm_quarter_iff, Complex.sub_re, Complex.one_re, Complex.sub_im,
    Complex.one_im, sub_zero, sq_abs]
  rcases le_total z.re (1 - z.re) with h | h
  · rw [endpointDistance, min_eq_left h, max_eq_right hx.1]
    exact ⟨fun h0 ↦ ⟨h0.1, h0.2, by nlinarith [hx.1, hx.2]⟩,
      fun h0 ↦ ⟨h0.1, h0.2.1⟩⟩
  · rw [endpointDistance, min_eq_right h, max_eq_right (by linarith [hx.2])]
    exact ⟨fun h0 ↦ ⟨h0.1, by nlinarith [hx.1, hx.2], by nlinarith only [h0.2]⟩,
      fun h0 ↦ ⟨h0.1, by nlinarith only [h0.2.2]⟩⟩

/-- The retained annulus after straightening the joining strip to
half-width `1/4`. Its inner boundary consists of two semicircles and two
horizontal segments; its outer circle is unchanged (X l.1445–1451). -/
def straightenedRetainedPants : Set (Metric.closedBall (0 : ℂ) 2) :=
  {z | if z.val.re ≤ 0 then 1 / 4 ≤ ‖z.val‖ else
    if 1 ≤ z.val.re then 1 / 4 ≤ ‖z.val - 1‖ else 1 / 4 ≤ |z.val.im|}

private def retainedInOuterDisk : Set (Metric.closedBall (0 : ℂ) 2) :=
  {z | 1 / 4 ≤ ‖z.val‖ ∧ 1 / 4 ≤ ‖z.val - 1‖ ∧
    ¬ (z.val.im ∈ Ioo (-(1 / 8) : ℝ) (1 / 8) ∧ z.val.re ∈ Ioo (0 : ℝ) 1)}

private theorem outerDiskHomeomorph_mem_retained (z : Metric.closedBall (0 : ℂ) 2) :
    outerDiskHomeomorph z ∈ straightenedRetainedPants ↔ z ∈ retainedInOuterDisk := by
  simp only [straightenedRetainedPants, retainedInOuterDisk, mem_ofPred_eq,
    outerDiskHomeomorph_apply_val, planarReparametrization]
  by_cases hl : z.val.re ≤ 0
  · simp only [ite_eq_left hl, verticalReparametrization_outside (Or.inl hl), Complex.eta]
    exact ⟨fun h ↦ ⟨h, (norm_quarter_iff (z.val - 1)).mpr (by
      simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
      nlinarith [sq_nonneg z.val.im]), fun hb ↦ not_lt_of_ge hl hb.2.1⟩, fun h ↦ h.1⟩
  · by_cases hr : 1 ≤ z.val.re
    · simp only [ite_eq_right hl, ite_eq_left hr, verticalReparametrization_outside (Or.inr hr),
        Complex.eta]
      exact ⟨fun h ↦ ⟨(norm_quarter_iff z.val).mpr (by
        nlinarith [sq_nonneg z.val.im]), h, fun hb ↦ not_lt_of_ge hr hb.2.2⟩,
        fun h ↦ h.2.1⟩
    · simp only [ite_eq_right hl, ite_eq_right hr, verticalReparametrization_abs_inner]
      rw [bandHeight_le_abs_iff ⟨(not_le.mp hl).le, (not_le.mp hr).le⟩]
      simp only [mem_Ioo, not_le.mp hl, not_le.mp hr, and_true, ← abs_lt, not_lt]
      exact ⟨fun h ↦ ⟨h.2.1, h.2.2, h.1⟩, fun h ↦ ⟨h.2.2, h.1, h.2.1⟩⟩

private def retainedOuterDiskHomeomorph : retainedPants ≃ₜ retainedInOuterDisk where
  toFun z := ⟨⟨z.val.val, mem_closedBall_zero_iff.mpr z.val.property.2.2⟩,
    z.val.property.1, z.val.property.2.1, z.property⟩
  invFun z := ⟨⟨z.val.val, z.property.1, z.property.2.1,
    mem_closedBall_zero_iff.mp z.val.property⟩, z.property.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _).subtype_mk _
  continuous_invFun :=
    ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _).subtype_mk _

private theorem outerDiskHomeomorph_image_retained :
    outerDiskHomeomorph '' retainedInOuterDisk = straightenedRetainedPants := by
  exact Set.ext fun z ↦ ⟨fun ⟨x, hx, he⟩ ↦
    he ▸ (outerDiskHomeomorph_mem_retained x).mpr hx,
    fun hz ↦ ⟨outerDiskHomeomorph.symm z,
      (outerDiskHomeomorph_mem_retained _).mp (by
        simpa only [Homeomorph.apply_symm_apply] using hz),
      outerDiskHomeomorph.apply_symm_apply z⟩⟩

/-- Explicit straightening of the actual retained planar annulus. This is
a homeomorphism of subspaces of the original plane (X l.1445–1451). -/
def retainedPantsStraightening : retainedPants ≃ₜ straightenedRetainedPants :=
  retainedOuterDiskHomeomorph.trans ((outerDiskHomeomorph.image retainedInOuterDisk).trans
    (Homeomorph.setCongr outerDiskHomeomorph_image_retained))

/-- The straightening uses the displayed vertical map on the actual
planar coordinates (X l.1445–1451). -/
@[simp] theorem retainedPantsStraightening_apply_val (z : retainedPants) :
    (retainedPantsStraightening z).val.val = planarReparametrization z.val.val := rfl

/-- Straighten the retained planar factor while keeping the original
product height pointwise (X l.1445–1451). -/
def retainedProductStraightening :
    retainedPants × I ≃ₜ straightenedRetainedPants × I :=
  retainedPantsStraightening.prodCongr (Homeomorph.refl I)

/-- Original outer annulus coordinates after straightening
(X l.1445–1451). -/
def straightenedAnnulus : C(Circle × I, straightenedRetainedPants × I) :=
  retainedProductStraightening.toContinuousMap.comp retainedAnnulus

/-- Both outer parameters, including the original circle angle, are
unchanged by straightening (X l.1445–1451). -/
theorem straightenedAnnulus_coordinates (q : Circle × I) :
    (straightenedAnnulus q).1.val.val = (outerCuff q.1 : ℂ) ∧
      (straightenedAnnulus q).2 = q.2 := by
  exact ⟨planarReparametrization_outerCuff q.1, rfl⟩

/-- The actual feet transported through the explicit product
homeomorphism, with their original rectangular parameters (X l.1445–1451). -/
def straightenedFoot (i : Fin 2) : C(I × I, straightenedRetainedPants × I) :=
  retainedProductStraightening.toContinuousMap.comp (retainedFoot i)

private theorem retainedFoot_real_bounds (i : Fin 2) (q : I × I) :
    (retainedFoot i q).1.val.val.re ∈ Icc (0 : ℝ) 1 := by
  have hl : 0 ≤ lip (footLevel i) ∧ lip (footLevel i) ≤ 1 / 4 :=
    ⟨Real.sqrt_nonneg _,
      (Real.sqrt_le_sqrt (sub_le_self _ (sq_nonneg _))).trans (by norm_num)⟩
  change 0 ≤ lip (footLevel i) + q.1.val * (1 - 2 * lip (footLevel i)) ∧
    lip (footLevel i) + q.1.val * (1 - 2 * lip (footLevel i)) ≤ 1
  exact ⟨by nlinarith [hl.1, (mul_nonneg q.1.property.1
      (show 0 ≤ 1 - 2 * lip (footLevel i) by linarith [hl.2]))],
    by nlinarith [hl.1, (mul_le_mul_of_nonneg_right q.1.property.2
      (show 0 ≤ 1 - 2 * lip (footLevel i) by linarith [hl.2]))]⟩

private theorem retainedFoot_bandHeight (i : Fin 2) (q : I × I) :
    bandHeight (retainedFoot i q).1.val.val.re = 1 / 8 := by
  have hi : |(retainedFoot i q).1.val.val.im| = 1 / 8 := by
    fin_cases i <;> norm_num [retainedFoot, pantsBlock, arc, footLevel]
  exact le_antisymm (le_of_le_of_eq
    ((bandHeight_le_abs_iff (retainedFoot_real_bounds i q)).mpr
      ⟨by linarith [hi], (retainedFoot i q).1.val.property.1,
        (retainedFoot i q).1.val.property.2.1⟩) hi) (le_max_left _ _)

/-- The two feet become horizontal rectangles at imaginary coordinates
`-1/4` and `1/4`; their real and height parameters are preserved pointwise
(X l.1445–1451). -/
theorem straightenedFoot_coordinates (i : Fin 2) (q : I × I) :
    (straightenedFoot i q).1.val.val.re = (retainedFoot i q).1.val.val.re ∧
      (straightenedFoot i q).1.val.val.im = (if i = 0 then -(1 / 4) else 1 / 4) ∧
      (straightenedFoot i q).2 = q.2 := by
  refine ⟨rfl, ?_, rfl⟩
  change verticalReparametrization (retainedFoot i q).1.val.val.re (footLevel i).val = _
  fin_cases i
  · simpa [retainedFoot_bandHeight, footLevel] using
      verticalReparametrization_neg_bandHeight (retainedFoot 0 q).1.val.val.re
  · simpa [retainedFoot_bandHeight, footLevel] using
      verticalReparametrization_bandHeight (retainedFoot 1 q).1.val.val.re

variable (p : ℕ) (hp : Odd p)

/-- Inclusion in the actual cut complement in the straightened planar
coordinates (X l.1445–1451). -/
def straightenedInComplement : C(straightenedRetainedPants × I, cutComplement p hp) :=
  (retainedInComplement p hp).comp retainedProductStraightening.symm.toContinuousMap

/-- The straightened product meets the original exterior at the same
parametrized meridional annulus (X l.1445–1451). -/
theorem straightenedInComplement_annulus (q : Circle × I) :
    straightenedInComplement p hp (straightenedAnnulus q) =
      exteriorInComplement p hp (meridionalAnnulus p hp q) := by
  simpa only [straightenedInComplement, straightenedAnnulus, ContinuousMap.comp_apply,
    Homeomorph.coe_toContinuousMap, Homeomorph.symm_apply_apply] using
    retainedInComplement_annulus p hp q

/-- Each parametrized foot, including its edges, remains the actual foot
in the compact complement (X l.1445–1451). -/
@[simp] theorem straightenedInComplement_foot (i : Fin 2) (q : I × I) :
    straightenedInComplement p hp (straightenedFoot i q) = feetInComplement p hp (i, q) := by
  simp only [straightenedInComplement, straightenedFoot, ContinuousMap.comp_apply,
    Homeomorph.coe_toContinuousMap, Homeomorph.symm_apply_apply, retainedInComplement_foot]

/-- The exact pushout presentation of the actual cut complement survives
the explicit planar straightening (X l.1445–1451, 3532–3541). -/
theorem straightenedComplementSquare : IsPushout (TopCat.ofHom straightenedAnnulus)
    (TopCat.ofHom (meridionalAnnulus p hp))
    (TopCat.ofHom (straightenedInComplement p hp))
    (TopCat.ofHom (exteriorInComplement p hp)) := by
  apply (complementSquare p hp).of_iso (Iso.refl _)
    (TopCat.isoOfHomeo retainedProductStraightening) (Iso.refl _) (Iso.refl _)
  · rfl
  · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
  · exact TopCat.ext fun z ↦ (congrArg (retainedInComplement p hp)
      (retainedProductStraightening.symm_apply_apply z)).symm
  · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]

end ExoticS4.KnotBar.Satellite.MarkedSatellite.BandDisk
