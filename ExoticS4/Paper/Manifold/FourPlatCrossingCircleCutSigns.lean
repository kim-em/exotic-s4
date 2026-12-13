import ExoticS4.Paper.Manifold.FourPlatCrossingCircleSubdivision

/-!
# Transverse signs of the native crossing circle

The two inner intersections of the counterclockwise crossing circle with the twisting
annulus are on opposite sides of the real axis. The quarter-turn and three-quarter-turn
points split the unrotated arcs into the transverse open sets of either round half.
See X, lines 947–955 and 1034–1039.
-/

open Complex Set
open scoped unitInterval

namespace ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap

/-- The imaginary coordinate of the counterclockwise circle based at its top point. -/
theorem crossingCircleSlice_im (h : Height) (t : I) :
    (crossingCircleSlice h t).val.im = 13 / 12 * Real.cos (2 * Real.pi * (t : ℝ)) := by
  change (crossingCirclePoint (Circle.expLoop t)).im = _
  have him (z : Circle) : (crossingCirclePoint z).im = 13 / 12 * (z : ℂ).re := by
    simp [crossingCirclePoint, Complex.mul_im, Complex.mul_re]
  rw [him, Circle.expLoop_apply, Circle.coe_exp]
  congr 1
  simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat] using
    Complex.exp_ofReal_mul_I_re (2 * Real.pi * (t : ℝ))

/-- The first real intersection of the counterclockwise crossing circle. -/
noncomputable def crossingCircleLeftTime : I := ⟨1 / 4, by norm_num, by norm_num⟩

/-- The second real intersection of the counterclockwise crossing circle. -/
noncomputable def crossingCircleRightTime : I := ⟨3 / 4, by norm_num, by norm_num⟩

private theorem normSq_crossingCircle_right (h : Height) :
    normSq (crossingCircleSlice h crossingCircleRightTime).val = 1 / 144 := by
  rw [normSq_crossingCircleSlice]
  have he : 2 * Real.pi * (crossingCircleRightTime : ℝ) = Real.pi / 2 + Real.pi := by
    change 2 * Real.pi * (3 / 4) = _
    ring
  rw [he, Real.sin_add_pi, Real.sin_pi_div_two]
  norm_num

/-- The annular intersections are ordered, with the two inward intersections before
the right real point and the two outward intersections after it. -/
theorem CrossingCircleSubdivision.time_order {h : Height} (s : CrossingCircleSubdivision h) :
    (1 / 2 : ℝ) < s.t₁ ∧ s.t₁ < s.t₂ ∧ s.t₂ < crossingCircleRightTime ∧
      crossingCircleRightTime < s.t₃ ∧ s.t₃ < s.t₄ ∧ (s.t₄ : ℝ) < 1 := by
  let γ := crossingCircleSlice h
  let r := crossingCircleRightTime
  have hr := normSq_crossingCircle_right h
  have hl := h.property.1
  have hu := h.property.2
  have before_right {a b : I} (ha : a ≤ r) (hb : r ≤ b)
      (hbound : ∀ t, h.val / 2 + 3 / 8 ≤ normSq ((γ.subpath a b t).val)) : False := by
    have hm : γ r ∈ range (γ.subpath a b) := by
      rw [Path.range_subpath_of_le _ _ _ (ha.trans hb)]
      exact ⟨r, ⟨ha, hb⟩, rfl⟩
    obtain ⟨t, ht⟩ := hm
    have hbound' := hbound t
    rw [ht, hr] at hbound'
    linarith
  have h₁r : s.t₁ < r := by
    by_contra! hle
    exact before_right zero_le hle (fun t => by linarith [s.outside_first t])
  have hr₄ : r < s.t₄ := by
    by_contra! hle
    exact before_right hle (show r ≤ (1 : I) from r.property.2)
      (fun t => by linarith [s.outside_last t])
  have h₂r : s.t₂ < r := by
    by_contra! hle
    exact before_right h₁r.le hle (fun t => (s.inward t).1)
  have hr₃ : r < s.t₃ := by
    by_contra! hle
    exact before_right hle hr₄.le (fun t => (s.outward t).1)
  have e₁ : CrossingCircleTimes.f s.t₁ = h.val / 2 + 7 / 16 :=
    (normSq_crossingCircleSlice h s.t₁).symm.trans s.first_eq
  have e₂ : CrossingCircleTimes.f s.t₂ = h.val / 2 + 3 / 8 :=
    (normSq_crossingCircleSlice h s.t₂).symm.trans s.second_eq
  have e₃ : CrossingCircleTimes.f s.t₃ = h.val / 2 + 3 / 8 :=
    (normSq_crossingCircleSlice h s.t₃).symm.trans s.third_eq
  have e₄ : CrossingCircleTimes.f s.t₄ = h.val / 2 + 7 / 16 :=
    (normSq_crossingCircleSlice h s.t₄).symm.trans s.fourth_eq
  have h₁ : (1 / 2 : ℝ) < s.t₁ := by
    by_contra! hle
    linarith [CrossingCircleTimes.f_ge_of_le_half s.t₁.property.1 hle]
  have h₂ : (1 / 2 : ℝ) < s.t₂ := by
    by_contra! hle
    linarith [CrossingCircleTimes.f_ge_of_le_half s.t₂.property.1 hle]
  have h₄ : (s.t₄ : ℝ) < 1 := by
    refine lt_of_le_of_ne s.t₄.property.2 ?_
    intro he
    rw [he, CrossingCircleTimes.f, mul_one, Real.sin_two_pi] at e₄
    linarith
  refine ⟨h₁, ?_, h₂r, hr₃, ?_, h₄⟩
  · by_contra! hle
    change (s.t₂ : ℝ) ≤ s.t₁ at hle
    have hcomp := CrossingCircleTimes.f_strictAntiOn.antitoneOn
      ⟨h₂.le, h₂r.le⟩ ⟨h₁.le, h₁r.le⟩ hle
    linarith
  · by_contra! hle
    change (s.t₄ : ℝ) ≤ s.t₃ at hle
    have hcomp := CrossingCircleTimes.f_strictMonoOn.monotoneOn
      ⟨hr₄.le, h₄.le⟩ ⟨hr₃.le, s.t₃.property.2⟩ hle
    linarith

/-- The inward inner-edge point of the counterclockwise circle has negative imaginary part. -/
theorem CrossingCircleSubdivision.inward_im_neg {h : Height} (s : CrossingCircleSubdivision h) :
    (crossingCircleSlice h s.t₂).val.im < 0 := by
  obtain ⟨h₁, h₁₂, h₂, _, _, _⟩ := s.time_order
  rw [crossingCircleSlice_im]
  have hlt : (1 / 2 : ℝ) < s.t₂ := h₁.trans h₁₂
  have hgt : (s.t₂ : ℝ) < 3 / 4 := h₂
  have hpi := Real.pi_pos
  exact mul_neg_of_pos_of_neg (by norm_num)
    (Real.cos_neg_of_pi_div_two_lt_of_lt (by nlinarith) (by nlinarith))

/-- The outward inner-edge point of the counterclockwise circle has positive imaginary part. -/
theorem CrossingCircleSubdivision.outward_im_pos {h : Height} (s : CrossingCircleSubdivision h) :
    0 < (crossingCircleSlice h s.t₃).val.im := by
  obtain ⟨_, _, _, h₃, h₃₄, h₄⟩ := s.time_order
  rw [crossingCircleSlice_im, ← Real.cos_sub_two_pi]
  have hlt : (3 / 4 : ℝ) < s.t₃ := h₃
  have hlt₄ : (s.t₃ : ℝ) < s.t₄ := h₃₄
  have hgt : (s.t₃ : ℝ) < 1 := hlt₄.trans h₄
  have hpi := Real.pi_pos
  exact mul_pos (by norm_num) (Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩)

private theorem roundCrossingCircle_subpath_mem (b side : Bool) (h : Height)
    (hh : cutoff ≤ directed b h.val) {a c : I} (hac : a ≤ c)
    (hmem : ∀ t ∈ Icc a c, roundCrossingCircle b h hh t ∈ roundCover b side) (t : I) :
    (roundCrossingCircle b h hh).subpath a c t ∈ roundCover b side := by
  let γ := roundCrossingCircle b h hh
  have ht : γ.subpath a c t ∈ range (γ.subpath a c) := mem_range_self t
  rw [Path.range_subpath_of_le γ a c hac] at ht
  obtain ⟨u, hu, he⟩ := ht
  exact he ▸ hmem u hu

/-- Subarcs in the first quarter turn lie in the positive transverse open set. -/
theorem roundCrossingCircle_subpath_first_mem (b : Bool) (h : Height)
    (hh : cutoff ≤ directed b h.val) {a c : I} (hac : a ≤ c)
    (hc : c ≤ crossingCircleLeftTime) (t : I) :
    (roundCrossingCircle b h hh).subpath a c t ∈ roundCover b true :=
  roundCrossingCircle_subpath_mem b true h hh hac
    (fun u hu => roundCrossingCircle_first_mem b h hh u (hu.2.trans hc)) t

/-- Subarcs between the two real intersections lie in the negative transverse open set. -/
theorem roundCrossingCircle_subpath_middle_mem (b : Bool) (h : Height)
    (hh : cutoff ≤ directed b h.val) {a c : I} (hac : a ≤ c)
    (ha : crossingCircleLeftTime ≤ a) (hc : c ≤ crossingCircleRightTime) (t : I) :
    (roundCrossingCircle b h hh).subpath a c t ∈ roundCover b false :=
  roundCrossingCircle_subpath_mem b false h hh hac
    (fun u hu => roundCrossingCircle_middle_mem b h hh u (ha.trans hu.1) (hu.2.trans hc)) t

/-- Subarcs in the last quarter turn lie in the positive transverse open set. -/
theorem roundCrossingCircle_subpath_final_mem (b : Bool) (h : Height)
    (hh : cutoff ≤ directed b h.val) {a c : I} (hac : a ≤ c)
    (ha : crossingCircleRightTime ≤ a) (t : I) :
    (roundCrossingCircle b h hh).subpath a c t ∈ roundCover b true :=
  roundCrossingCircle_subpath_mem b true h hh hac
    (fun u hu => roundCrossingCircle_final_mem b h hh u (ha.trans hu.1)) t

/-- Split the first and central unrotated arcs at their real intersections. Each of the
seven resulting arcs lies in the indicated transverse open set, including its endpoints. -/
theorem CrossingCircleSubdivision.subpath_cover {h : Height} (s : CrossingCircleSubdivision h)
    (b : Bool) (hh : cutoff ≤ directed b h.val) (t : I) :
    let γ := roundCrossingCircle b h hh
    γ.subpath 0 crossingCircleLeftTime t ∈ roundCover b true ∧
    γ.subpath crossingCircleLeftTime s.t₁ t ∈ roundCover b false ∧
    γ.subpath s.t₁ s.t₂ t ∈ roundCover b false ∧
    γ.subpath s.t₂ crossingCircleRightTime t ∈ roundCover b false ∧
    γ.subpath crossingCircleRightTime s.t₃ t ∈ roundCover b true ∧
    γ.subpath s.t₃ s.t₄ t ∈ roundCover b true ∧
    γ.subpath s.t₄ 1 t ∈ roundCover b true := by
  obtain ⟨h₁, h₁₂, h₂, h₃, h₃₄, h₄⟩ := s.time_order
  have hl₁ : crossingCircleLeftTime ≤ s.t₁ := by
    change (1 / 4 : ℝ) ≤ s.t₁
    linarith
  exact ⟨roundCrossingCircle_subpath_first_mem b h hh zero_le le_rfl t,
    roundCrossingCircle_subpath_middle_mem b h hh hl₁ le_rfl (h₁₂.le.trans h₂.le) t,
    roundCrossingCircle_subpath_middle_mem b h hh h₁₂.le hl₁ h₂.le t,
    roundCrossingCircle_subpath_middle_mem b h hh h₂.le (hl₁.trans h₁₂.le) le_rfl t,
    roundCrossingCircle_subpath_final_mem b h hh h₃.le le_rfl t,
    roundCrossingCircle_subpath_final_mem b h hh h₃₄.le h₃.le t,
    roundCrossingCircle_subpath_final_mem b h hh h₄.le (h₃.le.trans h₃₄.le) t⟩

end ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap
