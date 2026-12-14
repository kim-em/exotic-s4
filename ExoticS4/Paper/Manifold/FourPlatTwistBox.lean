import ExoticS4.Paper.Manifold.FourPlatCrossingDisk
import ExoticS4.Paper.Manifold.BarSelfTransport
import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup
import TauCeti.Analysis.Normed.Module.Ball.Radial.OrderIso

/-!
# The four-plat twist box

The physical height in the placed diagram is a quadratic in the imaginary
coordinate of the strand parameter. On the twist slab the two roots give the
inner and outer strand pairs. Reading the geometric phase as height decreases
gives two positive turns of the inner pair (X l.947–950, l.1034–1037).
-/

open TauCeti Manifold Set Topology Metric Filter unitInterval
open scoped Manifold ContDiff

namespace ExoticS4.KnotBar.Satellite.FourPlat

noncomputable section

attribute [local instance] finrank_euclideanSpace_fin_succ_fact finrank_real_complex_fact'

/-- Physical heights from the bottom of the twist box to its top. -/
abbrev TwistHeight := Icc (3 / 4 : ℝ) 1

/-- Imaginary coordinate of the inner strand pair at a given box height. -/
def innerParameter (h : TwistHeight) : ℝ := (1 + Real.sqrt (33 - 32 * (h : ℝ))) / 8

/-- Imaginary coordinate of the outer strand pair at a given box height. -/
def outerParameter (h : TwistHeight) : ℝ := (1 - Real.sqrt (33 - 32 * (h : ℝ))) / 8

private theorem discriminant_nonneg (h : TwistHeight) : 0 ≤ 33 - 32 * (h : ℝ) := by
  linarith [h.property.2]

private theorem discriminant_bounds (h : TwistHeight) :
    1 ≤ Real.sqrt (33 - 32 * (h : ℝ)) ∧ Real.sqrt (33 - 32 * (h : ℝ)) ≤ 3 := by
  have hc := Real.sq_sqrt (discriminant_nonneg h)
  have hs := Real.sqrt_nonneg (33 - 32 * (h : ℝ))
  constructor
  · by_contra! hx
    nlinarith [h.property.2, mul_pos (by linarith : 0 < Real.sqrt (33 - 32 * (h : ℝ)) + 1)
      (by linarith : 0 < 1 - Real.sqrt (33 - 32 * (h : ℝ)))]
  · by_contra! hx
    nlinarith [h.property.1, mul_pos (by linarith : 0 < Real.sqrt (33 - 32 * (h : ℝ)) + 3)
      (by linarith : 0 < Real.sqrt (33 - 32 * (h : ℝ)) - 3)]

theorem innerParameter_bounds (h : TwistHeight) :
    innerParameter h ∈ Icc (1 / 4 : ℝ) (1 / 2) := by
  obtain ⟨hl, hu⟩ := discriminant_bounds h
  exact ⟨by unfold innerParameter; linarith, by unfold innerParameter; linarith⟩

theorem outerParameter_bounds (h : TwistHeight) :
    outerParameter h ∈ Icc (-1 / 4 : ℝ) 0 := by
  obtain ⟨hl, hu⟩ := discriminant_bounds h
  exact ⟨by unfold outerParameter; linarith, by unfold outerParameter; linarith⟩

private theorem innerParameter_sq_lt (h : TwistHeight) : innerParameter h ^ 2 < 1 := by
  have hh := innerParameter_bounds h
  nlinarith [mul_nonneg (by linarith [hh.1] : 0 ≤ innerParameter h)
    (sub_nonneg.mpr hh.2)]

private theorem outerParameter_sq_lt (h : TwistHeight) : outerParameter h ^ 2 < 1 := by
  have hh := outerParameter_bounds h
  nlinarith [mul_nonneg (neg_nonneg.mpr hh.2) (sub_nonneg.mpr hh.1)]

/-- Normal radius of the two inner strands at this level. -/
def innerRadius (h : TwistHeight) : ℝ := Real.sqrt (1 - innerParameter h ^ 2)

/-- Normal radius of the two outer strands at this level. -/
def outerRadius (h : TwistHeight) : ℝ := Real.sqrt (1 - outerParameter h ^ 2)

theorem innerRadius_pos (h : TwistHeight) : 0 < innerRadius h :=
  Real.sqrt_pos.mpr (sub_pos.mpr (innerParameter_sq_lt h))

theorem innerRadius_lt_outerRadius (h : TwistHeight) : innerRadius h < outerRadius h := by
  have hsum : innerParameter h + outerParameter h = 1 / 4 := by
    unfold innerParameter outerParameter
    ring
  have hdiff : 0 < innerParameter h - outerParameter h := by
    linarith [(innerParameter_bounds h).1, (outerParameter_bounds h).2]
  apply Real.sqrt_lt_sqrt (sub_nonneg.mpr (innerParameter_sq_lt h).le)
  nlinarith [mul_pos hdiff (show 0 < innerParameter h + outerParameter h by linarith)]

theorem outerRadius_pos (h : TwistHeight) : 0 < outerRadius h :=
  (innerRadius_pos h).trans (innerRadius_lt_outerRadius h)

/-- The angular motion of the inner pair at the given physical height. -/
def innerPhase (h : TwistHeight) : Circle := turn (innerParameter h)

/-- The four punctures of a horizontal plane in the box, in left-to-right order
at the top. The two inner punctures rotate together, and the outer two stay
on the real axis (X l.947–950). -/
def twistPuncture (h : TwistHeight) : Fin 4 → ℂ :=
  ![-(outerRadius h : ℂ), -(innerRadius h : ℂ) * (innerPhase h : ℂ),
    (innerRadius h : ℂ) * (innerPhase h : ℂ), (outerRadius h : ℂ)]

/-- The physical position of the left inner strand as a function of height,
extended by the same formula off the twist slab (X l.947–950, l.1034–1035). -/
def leftInnerStrandProfile (h : ℝ) : ℂ :=
  let s := (1 + Real.sqrt (33 - 32 * h)) / 8
  (-(Real.sqrt (1 - s ^ 2) : ℂ)) * (turn s : ℂ)

/-- On the twist slab the physical profile is the actual left-inner puncture
(X l.947–950, l.1034–1035). -/
theorem leftInnerStrandProfile_eq (h : TwistHeight) :
    leftInnerStrandProfile h = twistPuncture h 1 := rfl

private theorem circleCoordinates_sq (z : Circle) :
    (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  simpa [Complex.normSq_apply, sq] using Circle.normSq_coe z

private theorem strand_height_iff (h : TwistHeight) (z : Circle) :
    (strand z).2 = (h : ℝ) ↔ (z : ℂ).im = innerParameter h ∨ (z : ℂ).im = outerParameter h := by
  have hs := circleCoordinates_sq z
  have hd := Real.sq_sqrt (discriminant_nonneg h)
  change 2 * (z : ℂ).re ^ 2 - 1 + (z : ℂ).im / 2 = (h : ℝ) ↔ _
  unfold innerParameter outerParameter
  constructor
  · intro he
    have hprod : ((z : ℂ).im - (1 + Real.sqrt (33 - 32 * (h : ℝ))) / 8) *
        ((z : ℂ).im - (1 - Real.sqrt (33 - 32 * (h : ℝ))) / 8) = 0 := by nlinarith
    simpa only [mul_eq_zero, sub_eq_zero] using hprod
  · rintro (he | he) <;> rw [he] at hs ⊢ <;> nlinarith

private theorem re_eq_radius_or_neg (z : Circle) {s : ℝ} (hs : s ^ 2 < 1)
    (he : (z : ℂ).im = s) :
    (z : ℂ).re = Real.sqrt (1 - s ^ 2) ∨ (z : ℂ).re = - Real.sqrt (1 - s ^ 2) := by
  have hCircle := circleCoordinates_sq z
  have hSqrt := Real.sq_sqrt (sub_nonneg.mpr hs.le)
  rw [he] at hCircle
  have hprod : ((z : ℂ).re - Real.sqrt (1 - s ^ 2)) *
      ((z : ℂ).re + Real.sqrt (1 - s ^ 2)) = 0 := by nlinarith
  exact (mul_eq_zero.mp hprod).imp sub_eq_zero.mp (fun h ↦ eq_neg_of_add_eq_zero_left h)

private def circlePoint (x s : ℝ) (h : x ^ 2 + s ^ 2 = 1) : Circle :=
  ⟨⟨x, s⟩, by
    apply mem_sphere_zero_iff_norm.mpr
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← Complex.normSq_eq_norm_sq]
    simpa [Complex.normSq_apply, sq] using h⟩

private theorem circlePoint_strand (h : TwistHeight) (x s : ℝ) (hp : x ^ 2 + s ^ 2 = 1)
    (hs : s = innerParameter h ∨ s = outerParameter h) :
    strand (circlePoint x s hp) = ((x : ℂ) * (turn s : ℂ), (h : ℝ)) :=
  Prod.ext rfl ((strand_height_iff h _).mpr hs)

/-- A horizontal section of the actual four-plat component is exactly the four
named punctures (X l.947–950, l.1034–1035). -/
theorem mem_twistPunctures_iff (h : TwistHeight) (w : ℂ) :
    w ∈ range (twistPuncture h) ↔ (w, (h : ℝ)) ∈ range strand := by
  have hi := Real.sq_sqrt (sub_nonneg.mpr (innerParameter_sq_lt h).le)
  have ho := Real.sq_sqrt (sub_nonneg.mpr (outerParameter_sq_lt h).le)
  have hphase : turn (outerParameter h) = 1 :=
    turn_low ((outerParameter_bounds h).2.trans (by norm_num))
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    · refine ⟨circlePoint (-(outerRadius h)) (outerParameter h)
        (by unfold outerRadius; nlinarith), ?_⟩
      rw [circlePoint_strand h _ _ _ (Or.inr rfl)]
      simp [twistPuncture, hphase]
    · refine ⟨circlePoint (-(innerRadius h)) (innerParameter h)
        (by unfold innerRadius; nlinarith), ?_⟩
      rw [circlePoint_strand h _ _ _ (Or.inl rfl)]
      simp [twistPuncture, innerPhase]
    · refine ⟨circlePoint (innerRadius h) (innerParameter h) (by unfold innerRadius; nlinarith), ?_⟩
      rw [circlePoint_strand h _ _ _ (Or.inl rfl)]
      rfl
    · refine ⟨circlePoint (outerRadius h) (outerParameter h) (by unfold outerRadius; nlinarith), ?_⟩
      rw [circlePoint_strand h _ _ _ (Or.inr rfl)]
      simp [twistPuncture, hphase]
  · rintro ⟨z, hz⟩
    have hh : (strand z).2 = (h : ℝ) := congrArg Prod.snd hz
    have hw : (z : ℂ).re * (turn (z : ℂ).im : ℂ) = w := congrArg Prod.fst hz
    rcases (strand_height_iff h z).mp hh with hi' | ho'
    · rcases re_eq_radius_or_neg z (innerParameter_sq_lt h) hi' with hr | hr
      · refine ⟨2, ?_⟩
        rw [hi', show (z : ℂ).re = innerRadius h from hr] at hw
        exact hw
      · refine ⟨1, ?_⟩
        rw [hi', show (z : ℂ).re = -innerRadius h from hr] at hw
        simpa [twistPuncture, innerPhase] using hw
    · rcases re_eq_radius_or_neg z (outerParameter_sq_lt h) ho' with hr | hr
      · refine ⟨3, ?_⟩
        rw [ho', hphase, show (z : ℂ).re = outerRadius h from hr] at hw
        simpa [twistPuncture] using hw
      · refine ⟨0, ?_⟩
        rw [ho', hphase, show (z : ℂ).re = -outerRadius h from hr] at hw
        simpa [twistPuncture] using hw

private theorem twistChart_embedding : IsSmoothEmbedding 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ chart := by
  unfold chart
  exact isSmoothEmbedding_comp_continuousLinearEquiv _ (isSmoothEmbedding_stereographic'_symm _)

/-- The horizontal planes of the box meet the full link exactly in the four
named punctures. The crossing circle lies at height zero (X l.947–953). -/
theorem chart_twistLevel_mem_linkComplement_iff (h : TwistHeight) (w : ℂ) :
    chart (w, h) ∈ LinkComplement ↔ w ∉ range (twistPuncture h) := by
  have he := twistChart_embedding.isEmbedding.injective
  change chart (w, h) ∉ ⋃ i, range (fun z : Circle ↦ link i z) ↔ _
  constructor
  · intro hn hw
    obtain ⟨z, hz⟩ := (mem_twistPunctures_iff h w).mp hw
    exact hn (mem_iUnion_of_mem 0 ⟨z, congrArg chart hz⟩)
  · intro hn hmem
    obtain ⟨i, z, hz⟩ := mem_iUnion.mp hmem
    fin_cases i
    · exact hn ((mem_twistPunctures_iff h w).mpr ⟨z, he hz⟩)
    · have ht : (0 : ℝ) = (h : ℝ) := congrArg Prod.snd (he hz)
      linarith [h.property.1]

/-- Physical height as time runs downwards through the box. -/
def twistBoxHeight (t : I) : TwistHeight :=
  ⟨1 - (t : ℝ) / 4, by constructor <;> linarith [t.property.1, t.property.2]⟩

private theorem twistBoxHeight_continuous : Continuous twistBoxHeight := by
  unfold twistBoxHeight
  fun_prop

private theorem innerParameter_continuous : Continuous innerParameter := by
  unfold innerParameter
  fun_prop

private theorem innerParameter_top : innerParameter (twistBoxHeight 0) = 1 / 4 := by
  change (1 + Real.sqrt (33 - 32 * (1 - (0 : ℝ) / 4))) / 8 = _
  norm_num

private theorem innerParameter_bottom : innerParameter (twistBoxHeight 1) = 1 / 2 := by
  change (1 + Real.sqrt (33 - 32 * (1 - (1 : ℝ) / 4))) / 8 = _
  norm_num

private def twistBoxAngle (t : I) : ℝ :=
  2 * Real.pi * (2 * Real.smoothTransition (4 * innerParameter (twistBoxHeight t) - 1))

private theorem twistBoxAngle_continuous : Continuous twistBoxAngle :=
  continuous_const.mul (continuous_const.mul
    (Real.smoothTransition.continuous.comp
      ((continuous_const.mul (innerParameter_continuous.comp twistBoxHeight_continuous)).sub
        continuous_const)))

/-- The phase loop of the actual middle strands as physical height decreases. -/
def twistBoxInnerPhase : Path (1 : Circle) 1 where
  toFun t := innerPhase (twistBoxHeight t)
  continuous_toFun := by
    change Continuous (fun t ↦ Circle.exp (twistBoxAngle t))
    exact (by fun_prop : Continuous Circle.exp).comp twistBoxAngle_continuous
  source' := turn_low innerParameter_top.le
  target' := turn_high innerParameter_bottom.ge

/-- The actual lower-directed motion of the middle strands makes two positive
turns (X l.947–950, l.1034). -/
theorem twistBoxInnerPhase_degree : Circle.degree twistBoxInnerPhase = 2 := by
  apply Circle.degree_eq_of_sub_eq _ twistBoxAngle_continuous (fun _ ↦ rfl)
  rw [twistBoxAngle, twistBoxAngle, innerParameter_bottom, innerParameter_top]
  norm_num [Real.smoothTransition.one_of_one_le, Real.smoothTransition.zero_of_nonpos]
  ring

/-- The fixed four-puncture plane used to read the braid box. -/
def boxModelPuncture : Fin 4 → ℂ := ![-1, -(1 / 2), 1 / 2, 1]

private def boxRadius (h : TwistHeight) (r : ℝ) : ℝ :=
  2 * innerRadius h * min r (1 / 2) +
    2 * (outerRadius h - innerRadius h) * min (max (r - 1 / 2) 0) (1 / 2) +
    max (r - 1) 0

private theorem continuous_boxRadius :
    Continuous (fun p : TwistHeight × ℝ ↦ boxRadius p.1 p.2) := by
  unfold boxRadius innerRadius outerRadius innerParameter outerParameter
  fun_prop

private theorem boxRadius_small (h : TwistHeight) {r : ℝ} (hr : r ≤ 1 / 2) :
    boxRadius h r = 2 * innerRadius h * r := by
  rw [boxRadius, min_eq_left hr, max_eq_right (sub_nonpos.mpr hr),
    max_eq_right (show r - 1 ≤ 0 by linarith)]
  simp

private theorem boxRadius_large (h : TwistHeight) {r : ℝ} (hr : 1 ≤ r) :
    boxRadius h r = r + outerRadius h - 1 := by
  rw [boxRadius, min_eq_right (show 1 / 2 ≤ r by linarith),
    max_eq_left (show 0 ≤ r - 1 / 2 by linarith),
    min_eq_right (show 1 / 2 ≤ r - 1 / 2 by linarith), max_eq_left (sub_nonneg.mpr hr)]
  ring

private theorem boxRadius_strictMono (h : TwistHeight) : StrictMono (boxRadius h) := by
  intro r s hrs
  have h₁ := min_le_min_right (1 / 2 : ℝ) hrs.le
  have h₂ : min (max (r - 1 / 2) 0) (1 / 2) ≤ min (max (s - 1 / 2) 0) (1 / 2) :=
    min_le_min_right _ (max_le_max (sub_le_sub_right hrs.le _) le_rfl)
  have h₃ : max (r - 1) 0 ≤ max (s - 1) 0 :=
    max_le_max (sub_le_sub_right hrs.le _) le_rfl
  have htotal (x : ℝ) : min x (1 / 2) + min (max (x - 1 / 2) 0) (1 / 2) +
      max (x - 1) 0 = x := by
    rcases le_or_gt x (1 / 2) with hx | hx
    · rw [min_eq_left hx, max_eq_right (sub_nonpos.mpr hx),
        max_eq_right (show x - 1 ≤ 0 by linarith)]
      simp
    · rcases le_or_gt x 1 with hy | hy
      · rw [min_eq_right hx.le, max_eq_left (sub_nonneg.mpr hx.le),
          min_eq_left (show x - 1 / 2 ≤ 1 / 2 by linarith), max_eq_right (sub_nonpos.mpr hy)]
        ring
      · rw [min_eq_right hx.le, max_eq_left (sub_nonneg.mpr hx.le),
          min_eq_right (show 1 / 2 ≤ x - 1 / 2 by linarith), max_eq_left (sub_nonneg.mpr hy.le)]
        ring
  have ha : 0 < 2 * innerRadius h := by linarith [innerRadius_pos h]
  have hb : 0 < 2 * (outerRadius h - innerRadius h) := by
    linarith [innerRadius_lt_outerRadius h]
  by_contra! he
  unfold boxRadius at he
  have hn₁ := mul_nonneg ha.le (sub_nonneg.mpr h₁)
  have hn₂ := mul_nonneg hb.le (sub_nonneg.mpr h₂)
  have he₁ : min r (1 / 2) = min s (1 / 2) := h₁.antisymm (by
    by_contra! hz
    nlinarith [mul_pos ha (sub_pos.mpr hz)])
  have he₂ : min (max (r - 1 / 2) 0) (1 / 2) = min (max (s - 1 / 2) 0) (1 / 2) :=
    h₂.antisymm (by
      by_contra! hz
      nlinarith [mul_pos hb (sub_pos.mpr hz)])
  have he₃ : max (r - 1) 0 = max (s - 1) 0 := h₃.antisymm (by nlinarith)
  linarith [htotal r, htotal s]

private theorem boxRadius_surjective (h : TwistHeight) : Function.Surjective (boxRadius h) := by
  have hc : Continuous (boxRadius h) := by
    unfold boxRadius
    fun_prop
  apply hc.surjective
  · have ht : Tendsto (fun r : ℝ ↦ r + (outerRadius h - 1)) atTop atTop :=
      tendsto_atTop_add_const_right _ (outerRadius h - 1) tendsto_id
    apply ht.congr'
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    rw [boxRadius_large h hr]
    ring
  · have ht : Tendsto (fun r : ℝ ↦ (2 * innerRadius h) * r) atBot atBot :=
      tendsto_id.const_mul_atBot (by linarith [innerRadius_pos h])
    apply ht.congr'
    filter_upwards [eventually_le_atBot (1 / 2 : ℝ)] with r hr
    rw [boxRadius_small h hr]

private def boxRadialOrderIso (h : TwistHeight) : ℝ ≃o ℝ :=
  (boxRadius_strictMono h).orderIsoOfSurjective (boxRadius h) (boxRadius_surjective h)

private theorem boxRadialOrderIso_zero (h : TwistHeight) : boxRadialOrderIso h 0 = 0 := by
  change boxRadius h 0 = 0
  rw [boxRadius_small h (by norm_num), mul_zero]

/-- The radial part of the plotted plane chart, without angular motion
(X l.947–950). -/
def twistBoxRadial (h : TwistHeight) : ℂ ≃ₜ ℂ :=
  (boxRadialOrderIso h).radialHomeomorph (boxRadialOrderIso_zero h)

private theorem boxRadial_apply (h : TwistHeight) (z : ℂ) :
    twistBoxRadial h z = (boxRadius h ‖z‖ / ‖z‖) • z := rfl

/-- The plotted radial chart preserves each ray with its positive direction
(X l.947–950). -/
theorem twistBoxRadial_pos_smul (h : TwistHeight) (z : ℂ) :
    ∃ k : ℝ, 0 < k ∧ twistBoxRadial h z = k • z := by
  rcases eq_or_ne z 0 with rfl | hz
  · exact ⟨1, zero_lt_one, by simp [boxRadial_apply]⟩
  · have hr := norm_pos_iff.mpr hz
    have hp : 0 < boxRadius h ‖z‖ := by
      rw [← boxRadialOrderIso_zero h]
      exact boxRadius_strictMono h hr
    exact ⟨_, div_pos hp hr, boxRadial_apply h z⟩

/-- The far left gate of the model cap lies beyond the left outer strand
(X l.947–950). -/
theorem twistBoxRadial_neg_two (h : TwistHeight) :
    twistBoxRadial h (-2) = (-1 - outerRadius h : ℝ) := by
  rw [boxRadial_apply, show ‖(-2 : ℂ)‖ = 2 by norm_num, boxRadius_large _ (by norm_num)]
  simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_neg]
  ring

private theorem boxRadial_of_small (h : TwistHeight) {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    twistBoxRadial h z = (2 * innerRadius h) • z := by
  rw [boxRadial_apply, boxRadius_small h hz]
  rcases eq_or_ne z 0 with rfl | hn
  · simp
  · rw [mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hn)]

private theorem continuous_boxRadial :
    Continuous (fun p : TwistHeight × ℂ ↦ twistBoxRadial p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  by_cases hz : p.2 = 0
  · have he : (fun q : TwistHeight × ℂ ↦ twistBoxRadial q.1 q.2) =ᶠ[𝓝 p]
        fun q ↦ (2 * innerRadius q.1) • q.2 := by
      have ht : (fun q : TwistHeight × ℂ ↦ ‖q.2‖) ⁻¹' Iio (1 / 2 : ℝ) ∈ 𝓝 p :=
        ((isOpen_Iio.preimage continuous_snd.norm).mem_nhds (by simp [hz]))
      filter_upwards [ht] with q hq
      exact boxRadial_of_small q.1 (le_of_lt hq)
    exact (by unfold innerRadius innerParameter; fun_prop :
      Continuous (fun q : TwistHeight × ℂ ↦ (2 * innerRadius q.1) • q.2)).continuousAt.congr he.symm
  · simp only [boxRadial_apply]
    exact (((continuous_boxRadius.comp (continuous_fst.prodMk continuous_snd.norm)).continuousAt.div
      continuous_snd.norm.continuousAt (norm_ne_zero_iff.mpr hz)).smul continuous_snd.continuousAt)

private def boxCutoff (r : ℝ) : ℝ := max 0 (min 1 (8 * (3 / 4 - r)))

private def twistAtRadius (a : ℝ) (z : ℂ) : ℂ :=
  z * (Circle.exp (a * boxCutoff ‖z‖) : ℂ)

private theorem norm_twistAtRadius (a : ℝ) (z : ℂ) : ‖twistAtRadius a z‖ = ‖z‖ := by
  rw [twistAtRadius, norm_mul, Circle.norm_coe, mul_one]

private theorem twistAtRadius_neg (a : ℝ) (z : ℂ) :
    twistAtRadius (-a) (twistAtRadius a z) = z := by
  rw [twistAtRadius, norm_twistAtRadius, twistAtRadius, mul_assoc,
    ← Circle.coe_mul, ← Circle.exp_add]
  simp

private def boxRotation (a : ℝ) : ℂ ≃ₜ ℂ where
  toFun := twistAtRadius a
  invFun := twistAtRadius (-a)
  left_inv := twistAtRadius_neg a
  right_inv z := by simpa using twistAtRadius_neg (-a) z
  continuous_toFun := by unfold twistAtRadius boxCutoff; fun_prop
  continuous_invFun := by unfold twistAtRadius boxCutoff; fun_prop

/-- A parametrized plane chart through the actual twist slab. The angle is
supported in the circle of model radius `3/4`. -/
def twistBoxPlane (t : I) : ℂ ≃ₜ ℂ :=
  (boxRotation (twistBoxAngle t)).trans (twistBoxRadial (twistBoxHeight t))

theorem continuous_twistBoxPlane :
    Continuous (fun p : I × ℂ ↦ twistBoxPlane p.1 p.2) := by
  have ha : Continuous (fun p : I × ℂ ↦ twistBoxAngle p.1) :=
    twistBoxAngle_continuous.comp continuous_fst
  have hc : Continuous (fun p : I × ℂ ↦ boxCutoff ‖p.2‖) := by
    unfold boxCutoff
    fun_prop
  have he : Continuous (fun p : I × ℂ ↦ twistAtRadius (twistBoxAngle p.1) p.2) :=
    continuous_snd.mul (continuous_subtypeVal.comp
      ((by fun_prop : Continuous Circle.exp).comp (ha.mul hc)))
  let G : C(I × ℂ, TwistHeight × ℂ) :=
    ⟨fun p ↦ (twistBoxHeight p.1, twistAtRadius (twistBoxAngle p.1) p.2),
      (twistBoxHeight_continuous.comp continuous_fst).prodMk he⟩
  change Continuous ((fun q : TwistHeight × ℂ ↦ twistBoxRadial q.1 q.2) ∘ G)
  exact continuous_boxRadial.comp G.continuous

private theorem norm_twistBoxRadial (h : TwistHeight) (z : ℂ) :
    ‖twistBoxRadial h z‖ = boxRadius h ‖z‖ := by
  rcases eq_or_ne z 0 with rfl | hz
  · rw [boxRadial_of_small h (show ‖(0 : ℂ)‖ ≤ 1 / 2 by simp), smul_zero, norm_zero,
      boxRadius_small h (show (0 : ℝ) ≤ 1 / 2 by norm_num), mul_zero]
  · have hp := norm_pos_iff.mpr hz
    have hpos : 0 < boxRadius h ‖z‖ := by
      exact (boxRadialOrderIso_zero h) ▸ boxRadius_strictMono h hp
    rw [boxRadial_apply, norm_smul, Real.norm_of_nonneg (div_nonneg hpos.le hp.le),
      div_mul_cancel₀ _ hp.ne']

private def interpolateTwistBoxRadial (s : I) (h : TwistHeight) (z : ℂ) : ℂ :=
  (1 - (s : ℝ)) • z + (s : ℝ) • twistBoxRadial h z

private theorem norm_interpolateTwistBoxRadial (s : I) (h : TwistHeight) (z : ℂ) :
    ‖interpolateTwistBoxRadial s h z‖ =
      (1 - (s : ℝ)) * ‖z‖ + (s : ℝ) * boxRadius h ‖z‖ := by
  obtain ⟨k, hk, hr⟩ := twistBoxRadial_pos_smul h z
  have hn := norm_twistBoxRadial h z
  rw [hr, norm_smul, Real.norm_of_nonneg hk.le] at hn
  rw [interpolateTwistBoxRadial, hr, smul_smul, ← add_smul, norm_smul,
    Real.norm_of_nonneg (add_nonneg (sub_nonneg.mpr s.property.2)
      (mul_nonneg s.property.1 hk.le)), add_mul, mul_assoc, hn]

private theorem interpolateTwistBoxRadial_injective (s : I) (h : TwistHeight) :
    Function.Injective (interpolateTwistBoxRadial s h) := by
  intro u v huv
  have hs : StrictMono (fun r : ℝ ↦ (1 - (s : ℝ)) * r + (s : ℝ) * boxRadius h r) := by
    intro x y hxy
    rcases eq_or_lt_of_le s.property.1 with h0 | hp
    · simpa only [← h0, sub_zero, one_mul, zero_mul, add_zero] using hxy
    · exact add_lt_add_of_le_of_lt
        (mul_le_mul_of_nonneg_left hxy.le (sub_nonneg.mpr s.property.2))
        (mul_lt_mul_of_pos_left (boxRadius_strictMono h hxy) hp)
  have he := congrArg norm huv
  rw [norm_interpolateTwistBoxRadial, norm_interpolateTwistBoxRadial] at he
  have hn : ‖u‖ = ‖v‖ := hs.injective he
  rcases eq_or_ne u 0 with rfl | hu
  · rw [norm_zero, eq_comm, norm_eq_zero] at hn
    exact hn.symm
  have hp : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hpos : 0 < boxRadius h ‖u‖ := by
    exact (boxRadialOrderIso_zero h) ▸ boxRadius_strictMono h hp
  have hc : 0 < 1 - (s : ℝ) + (s : ℝ) * (boxRadius h ‖u‖ / ‖u‖) := by
    rcases eq_or_lt_of_le s.property.1 with h0 | hs'
    · simp [← h0]
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr s.property.2)
        (mul_pos hs' (div_pos hpos hp))
  rw [interpolateTwistBoxRadial, interpolateTwistBoxRadial, boxRadial_apply, boxRadial_apply,
    ← hn, smul_smul, smul_smul, ← add_smul, ← add_smul] at huv
  exact smul_right_injective _ hc.ne' huv

/-- Deform the identity of each model plane to its actual motion by first
turning its angular parameter by the indicated fraction and using the same
fraction of the radial normalization (X l.947–950, l.1034–1035). -/
def twistBoxPlaneIsotopy (s t : I) (z : ℂ) : ℂ :=
  interpolateTwistBoxRadial s (twistBoxHeight t) (twistAtRadius ((s : ℝ) * twistBoxAngle t) z)

set_option maxHeartbeats 600000 in
-- Elaborating continuity of the composite must identify the subtype-valued height map.
/-- The deformation of the normalized moving plane is continuous in the
deformation parameter, time, and planar point (X l.947–950, l.1034–1035). -/
theorem continuous_twistBoxPlaneIsotopy :
    Continuous (fun p : I × I × ℂ ↦ twistBoxPlaneIsotopy p.1 p.2.1 p.2.2) := by
  let W (p : I × I × ℂ) :=
    twistAtRadius ((p.1 : ℝ) * twistBoxAngle p.2.1) p.2.2
  have ht : Continuous (fun p : I × I × ℂ ↦ p.2.1) := continuous_fst.comp continuous_snd
  have hA := twistBoxAngle_continuous.comp ht
  have hC := twistBoxHeight_continuous.comp ht
  have hs := continuous_subtypeVal.comp (continuous_fst : Continuous (Prod.fst : I × I × ℂ → I))
  have hz : Continuous (fun p : I × I × ℂ ↦ p.2.2) := continuous_snd.comp continuous_snd
  have hcut : Continuous (fun p : I × I × ℂ ↦ boxCutoff ‖p.2.2‖) := by
    unfold boxCutoff
    exact continuous_const.max
      (continuous_const.min (continuous_const.mul (continuous_const.sub hz.norm)))
  have he : Continuous Circle.exp := by fun_prop
  have hw : Continuous W := hz.mul
    (continuous_subtypeVal.comp (he.comp ((hs.mul hA).mul hcut)))
  let Z : C(I × I × ℂ, TwistHeight × ℂ) :=
    ⟨fun p ↦ (twistBoxHeight p.2.1, W p), hC.prodMk hw⟩
  let R : C(TwistHeight × ℂ, ℂ) :=
    ⟨fun q ↦ twistBoxRadial q.1 q.2, continuous_boxRadial⟩
  let RZ := R.comp Z
  change Continuous (fun p : I × I × ℂ ↦
    (1 - (p.1 : ℝ)) • W p + (p.1 : ℝ) • RZ p)
  exact ((continuous_const.sub hs).smul hw).add (hs.smul RZ.continuous)

/-- Distinct points remain distinct in each intermediate horizontal plane
(X l.947–950, l.1034–1035). -/
theorem twistBoxPlaneIsotopy_injective (s t : I) : Function.Injective (twistBoxPlaneIsotopy s t) :=
  (interpolateTwistBoxRadial_injective s (twistBoxHeight t)).comp
    (boxRotation ((s : ℝ) * twistBoxAngle t)).injective

/-- At parameter zero the plane isotopy is the identity (X l.947–950, l.1034–1035). -/
@[simp] theorem twistBoxPlaneIsotopy_zero (t : I) (z : ℂ) : twistBoxPlaneIsotopy 0 t z = z := by
  simp [twistBoxPlaneIsotopy, interpolateTwistBoxRadial, twistAtRadius]

/-- At parameter one the plane isotopy is the normalized placement (X l.947–950, l.1034–1035). -/
@[simp] theorem twistBoxPlaneIsotopy_one (t : I) (z : ℂ) :
    twistBoxPlaneIsotopy 1 t z = twistBoxPlane t z := by
  change interpolateTwistBoxRadial 1 (twistBoxHeight t)
      (twistAtRadius (((1 : I) : ℝ) * twistBoxAngle t) z) =
    twistBoxRadial (twistBoxHeight t) (twistAtRadius (twistBoxAngle t) z)
  simp [interpolateTwistBoxRadial]

private theorem twistBoxPlane_inner (t : I) {z : ℂ} (hz : ‖z‖ = 1 / 2) :
    twistBoxPlane t z = (2 * innerRadius (twistBoxHeight t)) •
      (z * (innerPhase (twistBoxHeight t) : ℂ)) := by
  change twistBoxRadial (twistBoxHeight t) (twistAtRadius (twistBoxAngle t) z) = _
  rw [boxRadial_of_small _ ((norm_twistAtRadius _ _).trans hz).le, twistAtRadius, hz]
  have hc : boxCutoff (1 / 2) = 1 := by norm_num [boxCutoff]
  rw [hc, mul_one]
  rfl

private theorem twistBoxPlane_outer (t : I) {z : ℂ} (hz : ‖z‖ = 1) :
    twistBoxPlane t z = outerRadius (twistBoxHeight t) • z := by
  have hc : boxCutoff 1 = 0 := by norm_num [boxCutoff]
  change twistBoxRadial (twistBoxHeight t) (twistAtRadius (twistBoxAngle t) z) = _
  rw [twistAtRadius, hz, hc, mul_zero, Circle.exp_zero, Circle.coe_one, mul_one,
    boxRadial_apply, hz, boxRadius_large _ le_rfl]
  simp

/-- The moving plane chart places the four model punctures on the actual
strands, with the same labels through the box (X l.947–950). -/
theorem twistBoxPlane_apply_puncture (t : I) (i : Fin 4) :
    twistBoxPlane t (boxModelPuncture i) = twistPuncture (twistBoxHeight t) i := by
  fin_cases i
  · change twistBoxPlane t (-1) = _
    rw [twistBoxPlane_outer t (by simp)]
    simp [twistPuncture, Complex.real_smul]
  · change twistBoxPlane t (-(1 / 2)) = _
    have hn : ‖(-(1 / 2) : ℂ)‖ = 1 / 2 := by norm_num
    rw [twistBoxPlane_inner t hn]
    simp [twistPuncture, Complex.real_smul]
    ring
  · change twistBoxPlane t (1 / 2) = _
    have hn : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [twistBoxPlane_inner t hn]
    simp [twistPuncture, Complex.real_smul]
    ring
  · change twistBoxPlane t 1 = _
    rw [twistBoxPlane_outer t (by simp)]
    simp [twistPuncture, Complex.real_smul]

private theorem boxModelPuncture_injective : Function.Injective boxModelPuncture := by
  intro i j he
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num [boxModelPuncture] at he

/-- The four labels identify four distinct punctures at every time. -/
theorem twistPuncture_injective (t : I) :
    Function.Injective (twistPuncture (twistBoxHeight t)) := by
  intro i j he
  apply boxModelPuncture_injective
  apply (twistBoxPlane t).injective
  rwa [twistBoxPlane_apply_puncture, twistBoxPlane_apply_puncture]

private theorem twistBoxAngle_zero : twistBoxAngle 0 = 0 := by
  unfold twistBoxAngle
  rw [innerParameter_top]
  norm_num [Real.smoothTransition.zero_of_nonpos]

private theorem twistBoxAngle_one : twistBoxAngle 1 = 4 * Real.pi := by
  unfold twistBoxAngle
  rw [innerParameter_bottom]
  norm_num [Real.smoothTransition.one_of_one_le]
  ring

/-- The endpoint of the angular motion in model coordinates, before rescaling
to the actual bottom level. -/
def twistBoxEndpoint : ℂ ≃ₜ ℂ := boxRotation (4 * Real.pi)

/-- In the source of the model plane the endpoint of the transport is supported
in the annulus between radii `5/8` and `3/4` (X l.1034–1037). -/
theorem twistBoxEndpoint_fixes (z : ℂ)
    (hz : ‖z‖ ≤ 5 / 8 ∨ 3 / 4 ≤ ‖z‖) : twistBoxEndpoint z = z := by
  change z * (Circle.exp ((4 * Real.pi) * boxCutoff ‖z‖) : ℂ) = z
  rcases hz with hl | hu
  · have hc : boxCutoff ‖z‖ = 1 := by
      rw [boxCutoff, min_eq_left (show 1 ≤ 8 * (3 / 4 - ‖z‖) by linarith)]
      norm_num
    rw [hc, mul_one, show Circle.exp (4 * Real.pi) = 1 by
      convert Circle.exp_two_pi_mul_int 2 using 2
      push_cast
      ring]
    simp
  · have hc : boxCutoff ‖z‖ = 0 := by
      rw [boxCutoff, max_eq_left (le_trans (min_le_right _ _) (by linarith))]
    simp [hc]

/-- Top radial normalization carries the identity in angular coordinates. -/
theorem twistBoxPlane_top (z : ℂ) : twistBoxPlane 0 z = twistBoxRadial (twistBoxHeight 0) z := by
  change twistBoxRadial (twistBoxHeight 0) (twistAtRadius (twistBoxAngle 0) z) = _
  simp [twistBoxAngle_zero, twistAtRadius]

/-- The radial normalization of the first slice maps the real axis into itself. -/
theorem twistBoxPlane_top_real (x : ℝ) : (twistBoxPlane 0 (x : ℂ)).im = 0 := by
  simp [twistBoxPlane_top, boxRadial_apply, Complex.real_smul]

/-- The normalized map at the bottom is exactly the annular twist. -/
theorem twistBoxPlane_bottom (z : ℂ) :
    twistBoxPlane 1 z = twistBoxRadial (twistBoxHeight 1) (twistBoxEndpoint z) := by
  change twistBoxRadial (twistBoxHeight 1) (twistAtRadius (twistBoxAngle 1) z) = _
  rw [twistBoxAngle_one]
  rfl

private theorem twistBoxComplement_mem (p : I × ↥((range boxModelPuncture)ᶜ)) :
    chart (twistBoxPlane p.1 p.2, twistBoxHeight p.1) ∈ LinkComplement := by
  apply (chart_twistLevel_mem_linkComplement_iff _ _).mpr
  rintro ⟨i, hi⟩
  exact p.2.property ⟨i, (twistBoxPlane p.1).injective
    ((twistBoxPlane_apply_puncture p.1 i).trans hi)⟩

/-- Passing through the physical slab gives a continuous family of punctured
planes in the link complement (X l.947–950, l.1034–1037). -/
def twistBoxComplement : C(I × ↥((range boxModelPuncture)ᶜ), LinkComplement) where
  toFun p := ⟨chart (twistBoxPlane p.1 p.2, twistBoxHeight p.1), twistBoxComplement_mem p⟩
  continuous_toFun := (twistChart_embedding.contMDiff.continuous.comp
    ((continuous_twistBoxPlane.comp (continuous_fst.prodMk
      (continuous_subtypeVal.comp continuous_snd))).prodMk
      (continuous_subtypeVal.comp (twistBoxHeight_continuous.comp continuous_fst)))).subtype_mk
      twistBoxComplement_mem

/-- The placement of the model punctured plane at a fixed time of the motion. -/
def twistBoxLevel (t : I) : C(↥((range boxModelPuncture)ᶜ), LinkComplement) :=
  twistBoxComplement.comp ⟨fun z ↦ (t, z), continuous_const.prodMk continuous_id⟩

private theorem twistBoxEndpoint_puncture (i : Fin 4) :
    twistBoxEndpoint (boxModelPuncture i) = boxModelPuncture i := by
  apply twistBoxEndpoint_fixes
  fin_cases i <;> norm_num [boxModelPuncture]

private theorem endpoint_mem (z : ↥((range boxModelPuncture)ᶜ)) :
    twistBoxEndpoint z ∈ (range boxModelPuncture)ᶜ := by
  rintro ⟨i, hi⟩
  exact z.property ⟨i, twistBoxEndpoint.injective ((twistBoxEndpoint_puncture i).trans hi)⟩

private theorem endpoint_inv_mem (z : ↥((range boxModelPuncture)ᶜ)) :
    twistBoxEndpoint.symm z ∈ (range boxModelPuncture)ᶜ := by
  rintro ⟨i, hi⟩
  exact z.property ⟨i, (twistBoxEndpoint_puncture i).symm.trans
    ((congrArg twistBoxEndpoint hi).trans (twistBoxEndpoint.apply_symm_apply z))⟩

/-- The terminal annular twist on the punctured model plane
(X l.1034–1035). -/
def twistBoxModelEndpoint : ↥((range boxModelPuncture)ᶜ) ≃ₜ ↥((range boxModelPuncture)ᶜ) where
  toFun z := ⟨twistBoxEndpoint z, endpoint_mem z⟩
  invFun z := ⟨twistBoxEndpoint.symm z, endpoint_inv_mem z⟩
  left_inv z := Subtype.ext (twistBoxEndpoint.symm_apply_apply z)
  right_inv z := Subtype.ext (twistBoxEndpoint.apply_symm_apply z)
  continuous_toFun :=
    (twistBoxEndpoint.continuous.comp continuous_subtypeVal).subtype_mk endpoint_mem
  continuous_invFun :=
    (twistBoxEndpoint.symm.continuous.comp continuous_subtypeVal).subtype_mk endpoint_inv_mem

/-- The bottom slice with straight radial coordinates (X l.947–950, l.1034–1037). -/
def twistBoxStraightBottom : C(↥((range boxModelPuncture)ᶜ), LinkComplement) :=
  (twistBoxLevel 1).comp twistBoxModelEndpoint.symm.toContinuousMap

/-- Reading the bottom in straight coordinates removes the annular twist from its chart
(X l.1034–1037). -/
theorem twistBoxStraightBottom_apply (z : ↥((range boxModelPuncture)ᶜ)) :
    (twistBoxStraightBottom z).val =
      chart (twistBoxRadial (twistBoxHeight 1) z, 3 / 4) := by
  change chart (twistBoxPlane 1 (twistBoxEndpoint.symm z), (twistBoxHeight 1 : ℝ)) = _
  rw [twistBoxPlane_bottom, twistBoxEndpoint.apply_symm_apply]
  norm_num [twistBoxHeight]

/-- The based paths through the actual box are obtained by evaluating this
homotopy at the chosen basepoints (X l.1034–1037). -/
def twistBoxLevelHomotopy : (twistBoxLevel 0).Homotopy (twistBoxLevel 1) where
  toFun := twistBoxComplement
  continuous_toFun := twistBoxComplement.continuous
  map_zero_left _ := rfl
  map_one_left _ := rfl

/-- Transport through the geometric twist box along the exact basepoint track
(X l.1034–1037). -/
theorem twistBoxLevel_map_trans_evalAt {x : ↥((range boxModelPuncture)ᶜ)} (γ : Path x x) :
    ((γ.map (twistBoxLevel 0).continuous).trans (twistBoxLevelHomotopy.evalAt x)).Homotopic
      ((twistBoxLevelHomotopy.evalAt x).trans (γ.map (twistBoxLevel 1).continuous)) :=
  Path.Homotopic.map_trans_evalAt twistBoxLevelHomotopy γ

private theorem boxModel_mem_of_annulus {z : ℂ} (hl : 5 / 8 ≤ ‖z‖) (hu : ‖z‖ ≤ 3 / 4) :
    z ∈ (range boxModelPuncture)ᶜ := by
  rintro ⟨i, rfl⟩
  fin_cases i <;> (norm_num [boxModelPuncture] at hl) <;> norm_num [boxModelPuncture] at hu

private def boxAnnulusRay (s : I) : ℂ :=
  (3 / 4 - (s : ℝ) / 8 : ℝ) • Complex.I

private theorem norm_boxAnnulusRay (s : I) : ‖boxAnnulusRay s‖ = 3 / 4 - (s : ℝ) / 8 := by
  rw [boxAnnulusRay, norm_smul, Real.norm_of_nonneg (by linarith [s.property.2]),
    Complex.norm_I, mul_one]

private theorem boxAnnulusRay_continuous : Continuous boxAnnulusRay := by
  unfold boxAnnulusRay
  fun_prop

private theorem boxAnnulusSquare_mem (p : I × I) :
    twistAtRadius (twistBoxAngle p.1) (boxAnnulusRay p.2) ∈ (range boxModelPuncture)ᶜ := by
  apply boxModel_mem_of_annulus <;> rw [norm_twistAtRadius, norm_boxAnnulusRay]
  · linarith [p.2.property.2]
  · linarith [p.2.property.1]

/-- The sweep of a radial basing arc inside the supporting annulus. The first
coordinate is twist time and the second goes inward from radius `3/4` to
radius `5/8`. -/
def twistBoxAnnularSquare : C(I × I, ↥((range boxModelPuncture)ᶜ)) where
  toFun p := ⟨twistAtRadius (twistBoxAngle p.1) (boxAnnulusRay p.2), boxAnnulusSquare_mem p⟩
  continuous_toFun := by
    have ha : Continuous (fun p : I × I ↦ twistBoxAngle p.1) :=
      twistBoxAngle_continuous.comp continuous_fst
    have hq : Continuous (fun p : I × I ↦ boxAnnulusRay p.2) :=
      boxAnnulusRay_continuous.comp continuous_snd
    have hc : Continuous (fun p : I × I ↦ boxCutoff ‖boxAnnulusRay p.2‖) := by
      unfold boxCutoff
      fun_prop
    exact (hq.mul (continuous_subtypeVal.comp
      ((by fun_prop : Continuous Circle.exp).comp (ha.mul hc)))).subtype_mk boxAnnulusSquare_mem

/-- The radial basing arc at the given twist time. -/
def twistBoxAnnularArc (t : I) : C(I, ↥((range boxModelPuncture)ᶜ)) :=
  twistBoxAnnularSquare.comp ⟨fun s ↦ (t, s), continuous_const.prodMk continuous_id⟩

/-- The square in the puncture-free annulus between the original basing arc
and its twisted image. -/
def twistBoxAnnularSweep : (twistBoxAnnularArc 0).Homotopy (twistBoxAnnularArc 1) where
  toFun := twistBoxAnnularSquare
  continuous_toFun := twistBoxAnnularSquare.continuous
  map_zero_left _ := rfl
  map_one_left _ := rfl

/-- The outside end of the basing arc stays fixed through the twist. -/
theorem twistBoxAnnularSweep_eval_outer (t : I) :
    (twistBoxAnnularSweep.evalAt 0 t : ℂ) = (3 / 4 : ℝ) • Complex.I := by
  change twistAtRadius (twistBoxAngle t) (boxAnnulusRay 0) = _
  simp [twistAtRadius, boxCutoff, boxAnnulusRay]

/-- The inside end of the basing arc follows the positive phase loop of
degree two (X l.1034–1037). -/
theorem twistBoxAnnularSweep_eval_inner (t : I) :
    (twistBoxAnnularSweep.evalAt 1 t : ℂ) =
      ((5 / 8 : ℝ) • Complex.I) * (twistBoxInnerPhase t : ℂ) := by
  change twistAtRadius (twistBoxAngle t) (boxAnnulusRay 1) = _
  have hn : ‖boxAnnulusRay 1‖ = 5 / 8 := by rw [norm_boxAnnulusRay]; norm_num
  have hc : boxCutoff (5 / 8) = 1 := by norm_num [boxCutoff]
  rw [twistAtRadius, hn, hc, mul_one]
  change boxAnnulusRay 1 * (Circle.exp (twistBoxAngle t) : ℂ) =
    ((5 / 8 : ℝ) • Complex.I) * (Circle.exp (twistBoxAngle t) : ℂ)
  norm_num [boxAnnulusRay]

/-- The transported basing arc differs from the incoming arc by the inside
boundary track. The exact endpoint tracks are given by
`twistBoxAnnularSweep_eval_outer` and `twistBoxAnnularSweep_eval_inner`. -/
theorem twistBoxAnnularArc_transport :
    ((Path.id.map (twistBoxAnnularArc 0).continuous).trans
      (twistBoxAnnularSweep.evalAt 1)).Homotopic
    ((twistBoxAnnularSweep.evalAt 0).trans (Path.id.map (twistBoxAnnularArc 1).continuous)) :=
  Path.Homotopic.map_trans_evalAt twistBoxAnnularSweep Path.id

private theorem twistBoxInnerBoundary_mem (u : Circle) :
    ((5 / 8 : ℝ) • Complex.I) * (u : ℂ) ∈ (range boxModelPuncture)ᶜ := by
  have hn : ‖((5 / 8 : ℝ) • Complex.I) * (u : ℂ)‖ = 5 / 8 := by
    rw [norm_mul, Circle.norm_coe, mul_one, norm_smul, Complex.norm_I]
    norm_num
  exact boxModel_mem_of_annulus (by rw [hn]) (by rw [hn]; norm_num)

/-- The positive boundary circle at the inner edge of the supporting annulus. -/
def twistBoxInnerBoundary : C(Circle, ↥((range boxModelPuncture)ᶜ)) where
  toFun u := ⟨((5 / 8 : ℝ) • Complex.I) * (u : ℂ), twistBoxInnerBoundary_mem u⟩
  continuous_toFun :=
    (continuous_const.mul continuous_subtypeVal).subtype_mk twistBoxInnerBoundary_mem

/-- The original basepoint outside the active rotation. -/
abbrev twistBoxAnnularBase := twistBoxAnnularArc 0 0

/-- The point on the inner circle reached by the basing arc. -/
abbrev twistBoxInnerAnnularBase := twistBoxInnerBoundary 1

private theorem twistBoxAnnularArc_outer (t : I) :
    twistBoxAnnularArc t 0 = twistBoxAnnularBase := by
  apply Subtype.ext
  exact (twistBoxAnnularSweep_eval_outer t).trans (twistBoxAnnularSweep_eval_outer 0).symm

private theorem twistBoxAnnularArc_inner_zero :
    twistBoxAnnularArc 0 1 = twistBoxInnerAnnularBase := by
  apply Subtype.ext
  rw [show ((twistBoxAnnularArc 0 1 : _) : ℂ) =
      (twistBoxAnnularSweep.evalAt 1 0 : ℂ) from rfl, twistBoxAnnularSweep_eval_inner,
    twistBoxInnerPhase.source]
  rfl

private theorem twistBoxAnnularArc_inner_one :
    twistBoxAnnularArc 1 1 = twistBoxInnerAnnularBase := by
  apply Subtype.ext
  rw [show ((twistBoxAnnularArc 1 1 : _) : ℂ) =
      (twistBoxAnnularSweep.evalAt 1 1 : ℂ) from rfl, twistBoxAnnularSweep_eval_inner,
    twistBoxInnerPhase.target]
  rfl

/-- The positive single circuit of the inner boundary, based at the end of
the incoming basing arc. -/
def twistBoxInnerBoundaryLoop : Path twistBoxInnerAnnularBase twistBoxInnerAnnularBase :=
  Circle.expLoop.map twistBoxInnerBoundary.continuous

/-- The basing arc before the angular twist. -/
def twistBoxIncomingBasing : Path twistBoxAnnularBase twistBoxInnerAnnularBase :=
  (Path.id.map (twistBoxAnnularArc 0).continuous).cast rfl twistBoxAnnularArc_inner_zero.symm

/-- The incoming whisker is the straight radial segment across the annulus
(X l.1034–1035). -/
theorem twistBoxIncomingBasing_apply (t : I) :
    (twistBoxIncomingBasing t : ℂ) = (3 / 4 - (t : ℝ) / 8 : ℝ) • Complex.I := by
  change twistAtRadius (twistBoxAngle 0) (boxAnnulusRay t) = boxAnnulusRay t
  simp [twistAtRadius, twistBoxAngle_zero]

/-- The image of the same basing arc after the angular twist. -/
def twistBoxOutgoingBasing : Path twistBoxAnnularBase twistBoxInnerAnnularBase :=
  (Path.id.map (twistBoxAnnularArc 1).continuous).cast
    (twistBoxAnnularArc_outer 1).symm twistBoxAnnularArc_inner_one.symm

/-- The outgoing basing arc is the pointwise image of the incoming one
under the normalized angular endpoint map (X l.1034–1037). -/
theorem twistBoxOutgoingBasing_apply (t : I) :
    (twistBoxOutgoingBasing t : ℂ) = twistBoxEndpoint (twistBoxIncomingBasing t : ℂ) := by
  change twistAtRadius (twistBoxAngle 1) (boxAnnulusRay t) =
    twistBoxEndpoint (twistAtRadius (twistBoxAngle 0) (boxAnnulusRay t))
  rw [twistBoxAngle_one, twistBoxAngle_zero]
  have h : twistAtRadius 0 (boxAnnulusRay t) = boxAnnulusRay t := by simp [twistAtRadius]
  rw [h]
  rfl

private theorem twistBoxInnerPhase_homotopic_double :
    twistBoxInnerPhase.Homotopic (Circle.expLoop.trans Circle.expLoop) := by
  have hh : Circle.fundamentalGroupMulEquiv 1
      (FundamentalGroup.fromPath (.mk twistBoxInnerPhase)) =
        Circle.fundamentalGroupMulEquiv 1
          (FundamentalGroup.fromPath (.mk (Circle.expLoop.trans Circle.expLoop))) := by
    rw [Circle.fundamentalGroupMulEquiv_fromPath, Circle.fundamentalGroupMulEquiv_fromPath,
      twistBoxInnerPhase_degree, Circle.degree_trans, Circle.degree_expLoop]
    rfl
  exact Path.Homotopic.Quotient.eq.mp
    (congrArg FundamentalGroup.toPath ((Circle.fundamentalGroupMulEquiv 1).injective hh))

/-- In the normalized plane the outgoing basing arc is the incoming arc
followed by two positive circuits of the inner boundary (X l.1034–1037). -/
theorem twistBoxOutgoingBasing_homotopic :
    (twistBoxIncomingBasing.trans (twistBoxInnerBoundaryLoop.trans
      twistBoxInnerBoundaryLoop)).Homotopic twistBoxOutgoingBasing := by
  have houter : (twistBoxAnnularSweep.evalAt 0).cast rfl (twistBoxAnnularArc_outer 1).symm =
      Path.refl twistBoxAnnularBase := by
    apply Path.ext
    funext t
    apply Subtype.ext
    exact (twistBoxAnnularSweep_eval_outer t).trans (twistBoxAnnularSweep_eval_outer 0).symm
  have hinner : (twistBoxAnnularSweep.evalAt 1).cast twistBoxAnnularArc_inner_zero.symm
      twistBoxAnnularArc_inner_one.symm =
      twistBoxInnerPhase.map twistBoxInnerBoundary.continuous := by
    apply Path.ext
    funext t
    apply Subtype.ext
    change (twistBoxAnnularSweep.evalAt 1 t : ℂ) =
      ((5 / 8 : ℝ) • Complex.I) * (twistBoxInnerPhase t : ℂ)
    exact twistBoxAnnularSweep_eval_inner t
  have h := twistBoxAnnularArc_transport.pathCast rfl twistBoxAnnularArc_inner_one.symm
  rw [Path.cast_trans _ _ rfl twistBoxAnnularArc_inner_zero.symm,
    Path.cast_trans _ _ rfl (twistBoxAnnularArc_outer 1).symm, houter, hinner] at h
  have hd := twistBoxInnerPhase_homotopic_double.map twistBoxInnerBoundary
  rw [Path.map_trans] at hd
  exact ((Path.Homotopic.refl twistBoxIncomingBasing).hcomp hd.symm).trans
    (h.trans (Path.Homotopic.refl_trans twistBoxOutgoingBasing))

/-- Transporting a basing arc through the box conjugates a loop at the inner
endpoint by the square of the based boundary loop (X l.1034–1037). -/
theorem twistBox_conj_inner_loop
    (γ : Path twistBoxInnerAnnularBase twistBoxInnerAnnularBase) :
    pathClass ((twistBoxOutgoingBasing.trans γ).trans twistBoxOutgoingBasing.symm) =
      (pathClass ((twistBoxIncomingBasing.trans twistBoxInnerBoundaryLoop).trans
        twistBoxIncomingBasing.symm)) ^ 2 *
      pathClass ((twistBoxIncomingBasing.trans γ).trans twistBoxIncomingBasing.symm) *
      ((pathClass ((twistBoxIncomingBasing.trans twistBoxInnerBoundaryLoop).trans
        twistBoxIncomingBasing.symm)) ^ 2)⁻¹ := by
  have h := twistBoxOutgoingBasing_homotopic
  rw [pow_two, ← pathClass_trans, ← pathClass_symm, ← pathClass_trans, ← pathClass_trans]
  have hc : ((twistBoxOutgoingBasing.trans γ).trans twistBoxOutgoingBasing.symm).Homotopic
      ((((twistBoxIncomingBasing.trans
        (twistBoxInnerBoundaryLoop.trans twistBoxInnerBoundaryLoop)).trans γ).trans
        (twistBoxIncomingBasing.trans
          (twistBoxInnerBoundaryLoop.trans twistBoxInnerBoundaryLoop)).symm)) :=
    (h.symm.hcomp (Path.Homotopic.refl γ)).hcomp h.symm.symm₂
  rw [pathClass_eq hc]
  apply pathClass_eq
  rw [← Path.Homotopic.Quotient.eq]
  simp only [Path.trans_symm, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.symm_symm]
  simp only [← Path.Homotopic.Quotient.trans_assoc
    (Path.Homotopic.Quotient.mk twistBoxIncomingBasing).symm
    (Path.Homotopic.Quotient.mk twistBoxIncomingBasing),
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

private theorem twistBox_circle_exp_pi : Circle.exp Real.pi = -1 :=
  Circle.ext (by simp [Circle.coe_exp, Complex.exp_pi_mul_I])

/-- The counterclockwise left half of the inner boundary, in circle parameters. -/
def twistBoxLeftHalfCircle : Path (1 : Circle) (-1) where
  toFun t := Circle.exp (Real.pi * (t : ℝ))
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simpa using twistBox_circle_exp_pi

/-- The counterclockwise right half of the inner boundary, in circle parameters. -/
def twistBoxRightHalfCircle : Path (-1 : Circle) 1 where
  toFun t := Circle.exp (Real.pi + Real.pi * (t : ℝ))
  continuous_toFun := by fun_prop
  source' := by simpa using twistBox_circle_exp_pi
  target' := by
    convert Circle.exp_two_pi_mul_int 1 using 2
    norm_num
    ring

/-- A positive turn beginning at the upper base is the left and then the right semicircle
(X l.1034–1035). -/
theorem twistBox_halfCircles :
    Circle.expLoop = twistBoxLeftHalfCircle.trans twistBoxRightHalfCircle := by
  apply Path.ext
  funext t
  rw [Path.trans_apply]
  split_ifs
  · change Circle.exp (2 * Real.pi * (t : ℝ)) =
      Circle.exp (Real.pi * (2 * (t : ℝ)))
    congr 1
    ring
  · change Circle.exp (2 * Real.pi * (t : ℝ)) =
      Circle.exp (Real.pi + Real.pi * (2 * (t : ℝ) - 1))
    congr 1
    ring

private def twistBoxReturningDiameter (t : I) : ℂ :=
  ((2 * (t : ℝ) - 1) * (5 / 8 : ℝ)) • Complex.I

private theorem twistBoxReturningDiameter_mem (t : I) :
    twistBoxReturningDiameter t ∈ (range boxModelPuncture)ᶜ := by
  rintro ⟨i, hi⟩
  have he := congrArg Complex.re hi
  have hz : (twistBoxReturningDiameter t).re = 0 := by
    simp [twistBoxReturningDiameter, Complex.real_smul]
  rw [hz] at he
  fin_cases i <;> norm_num [boxModelPuncture] at he

/-- The returning vertical chord common to the two inner disk loops. -/
def twistBoxDiameter : Path (twistBoxInnerBoundary (-1)) twistBoxInnerAnnularBase where
  toFun t := ⟨twistBoxReturningDiameter t, twistBoxReturningDiameter_mem t⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    unfold twistBoxReturningDiameter
    fun_prop
  source' := by
    apply Subtype.ext
    change twistBoxReturningDiameter 0 = ((5 / 8 : ℝ) • Complex.I) * (↑(-1 : Circle) : ℂ)
    norm_num [twistBoxReturningDiameter, Complex.real_smul]
  target' := by
    apply Subtype.ext
    change twistBoxReturningDiameter 1 = ((5 / 8 : ℝ) • Complex.I) * (↑(1 : Circle) : ℂ)
    norm_num [twistBoxReturningDiameter, Complex.real_smul]

/-- The left inner puncture loop, following the counterclockwise semicircle
and returning along the vertical diameter. -/
def twistBoxLeftDiskLoop : Path twistBoxInnerAnnularBase twistBoxInnerAnnularBase :=
  (twistBoxLeftHalfCircle.map twistBoxInnerBoundary.continuous).trans twistBoxDiameter

/-- The right inner puncture loop, following the diameter and then the
counterclockwise semicircle back to the common basepoint. -/
def twistBoxRightDiskLoop : Path twistBoxInnerAnnularBase twistBoxInnerAnnularBase :=
  twistBoxDiameter.symm.trans (twistBoxRightHalfCircle.map twistBoxInnerBoundary.continuous)

private theorem diameter_norm_le (t : I) : ‖(twistBoxDiameter t : ℂ)‖ ≤ 5 / 8 := by
  change ‖twistBoxReturningDiameter t‖ ≤ _
  rw [twistBoxReturningDiameter, norm_smul, Complex.norm_I, mul_one, Real.norm_eq_abs, abs_le]
  constructor <;> linarith [t.property.1, t.property.2]

private theorem innerBoundary_norm (u : Circle) : ‖(twistBoxInnerBoundary u : ℂ)‖ = 5 / 8 := by
  change ‖((5 / 8 : ℝ) • Complex.I) * (u : ℂ)‖ = _
  rw [norm_mul, Circle.norm_coe, mul_one, norm_smul, Complex.norm_I, mul_one]
  norm_num

/-- Both semicircle-and-chord meridians lie inside the supporting annulus
(X l.1034–1035). -/
theorem twistBoxDiskLoops_norm_le (t : I) :
    ‖(twistBoxLeftDiskLoop t : ℂ)‖ ≤ 5 / 8 ∧
      ‖(twistBoxRightDiskLoop t : ℂ)‖ ≤ 5 / 8 := by
  constructor
  · rw [twistBoxLeftDiskLoop, Path.trans_apply]
    split_ifs
    · exact (innerBoundary_norm _).le
    · exact diameter_norm_le _
  · rw [twistBoxRightDiskLoop, Path.trans_apply]
    split_ifs
    · exact diameter_norm_le _
    · exact (innerBoundary_norm _).le

/-- The positive inner boundary is the ordered product of the two disk loops
around the middle strands (X l.1034–1035). -/
theorem twistBoxInnerBoundaryLoop_product :
    pathClass twistBoxInnerBoundaryLoop =
      pathClass twistBoxLeftDiskLoop * pathClass twistBoxRightDiskLoop := by
  rw [← pathClass_trans]
  apply pathClass_eq
  unfold twistBoxInnerBoundaryLoop
  rw [twistBox_halfCircles, Path.map_trans, ← Path.Homotopic.Quotient.eq]
  simp only [twistBoxLeftDiskLoop, twistBoxRightDiskLoop, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk twistBoxDiameter),
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]

/-- The two positive turns conjugate by the square of the ordered product of
the two based inner disk loops (X l.1034–1035). -/
theorem twistBox_conj_disk_product
    (γ : Path twistBoxInnerAnnularBase twistBoxInnerAnnularBase) :
    let incoming := PathGroup.conjPath twistBoxIncomingBasing
    let c := (incoming (pathClass twistBoxLeftDiskLoop) *
      incoming (pathClass twistBoxRightDiskLoop)) ^ 2
    PathGroup.conjPath twistBoxOutgoingBasing (pathClass γ) =
      c * incoming (pathClass γ) * c⁻¹ := by
  simpa only [← PathGroup.conjPath_pathClass, twistBoxInnerBoundaryLoop_product, map_mul] using
    twistBox_conj_inner_loop γ

end

end ExoticS4.KnotBar.Satellite.FourPlat
