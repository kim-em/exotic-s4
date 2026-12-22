import ExoticS4.Paper.Manifold.FourPlatCrossingInnerCircuit

/-!
# Transport of inner boundary circuits along the inner boundary circle

The inner boundary circle `normSq w = h/2 + 3/8` of the untwisting annulus (paper X,
lines 947–955 and 1034–1039) is parameterized by `z ↦ sliceAnnularPoint h (1, z)`. For a path `p`
of phases in the unit circle, the image path conjugates the positive circuit of the inner boundary
circle based at its initial point into the positive circuit based at its final point.
-/

open TauCeti Set Topology Complex
open OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen unitInterval

noncomputable section

namespace ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap

/-- The points `sliceAnnularPoint h (1, z)` lie on the inner boundary circle (X, lines 947–955). -/
theorem sliceAnnularPoint_one_normSq (h : Height) (z : Circle) :
    Complex.normSq (sliceAnnularPoint h (1, z)).val = h.val / 2 + 3 / 8 := by
  change Complex.normSq (((Real.sqrt (sliceAnnulusRadiusSq h 1) : ℝ) : ℂ) * Complex.I * (z : ℂ)) = _
  rw [Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_I,
    Circle.normSq_coe, ← pow_two, Real.sq_sqrt (sliceAnnulusRadiusSq_pos h 1).le]
  unfold sliceAnnulusRadiusSq
  simp only [Set.Icc.coe_one]
  ring

/-- The path `t ↦ sliceAnnularPoint h (1, p t)` on the inner boundary circle (X, lines 947–955). -/
def innerArc (h : Height) {z₀ z₁ : Circle} (p : Path z₀ z₁) :
    Path (sliceAnnularPoint h (1, z₀)) (sliceAnnularPoint h (1, z₁)) :=
  p.map ((sliceAnnularPoint h).continuous.comp (continuous_const.prodMk continuous_id))

/-- **Transport of inner boundary circuits.** Along the inner boundary circle, the path
`t ↦ sliceAnnularPoint h (1, p t)` conjugates the positive circuit based at its initial point into
the positive circuit based at its final point (X, lines 947–955 and 1034–1039). -/
theorem innerCircuitAt_trans_innerArc (h : Height) {z₀ z₁ : Circle} (p : Path z₀ z₁) :
    ((innerCircuitAt h _ (sliceAnnularPoint_one_normSq h z₀)).trans (innerArc h p)).Homotopic
      ((innerArc h p).trans (innerCircuitAt h _ (sliceAnnularPoint_one_normSq h z₁))) := by
  let A : C(Circle, Slice h) :=
    ⟨fun z ↦ sliceAnnularPoint h (1, z),
      (sliceAnnularPoint h).continuous.comp (continuous_const.prodMk continuous_id)⟩
  let Ψ₀ : C(Circle, Slice h) :=
    ⟨fun v ↦ A (z₀ * v), A.continuous.comp (continuous_const.mul continuous_id)⟩
  let Ψ₁ : C(Circle, Slice h) :=
    ⟨fun v ↦ A (z₁ * v), A.continuous.comp (continuous_const.mul continuous_id)⟩
  let F : ContinuousMap.Homotopy Ψ₀ Ψ₁ :=
    { toFun := fun sv ↦ A (p sv.1 * sv.2)
      continuous_toFun := A.continuous.comp
        ((p.continuous.comp continuous_fst).mul continuous_snd)
      map_zero_left := fun v ↦ by
        change A (p 0 * v) = A (z₀ * v)
        rw [p.source]
      map_one_left := fun v ↦ by
        change A (p 1 * v) = A (z₁ * v)
        rw [p.target] }
  have hs := Path.Homotopic.map_trans_evalAt F Circle.expLoop
  have e₀ : sliceAnnularPoint h (1, z₀) = Ψ₀ 1 := by
    change _ = A (z₀ * 1)
    simp [A]
  have e₁ : sliceAnnularPoint h (1, z₁) = Ψ₁ 1 := by
    change _ = A (z₁ * 1)
    simp [A]
  have hc : ∀ (z : Circle) (e : sliceAnnularPoint h (1, z) = A (z * 1)),
      innerCircuitAt h _ (sliceAnnularPoint_one_normSq h z) =
        (Circle.expLoop.map (A.continuous.comp (continuous_const.mul continuous_id) :
          Continuous fun v ↦ A (z * v))).cast e e := by
    intro z e
    apply Path.ext
    funext t
    apply Subtype.ext
    change (sliceAnnularPoint h (1, z)).val * (Circle.expLoop t : ℂ) =
      (sliceAnnularPoint h (1, z * Circle.expLoop t)).val
    change ((Real.sqrt (sliceAnnulusRadiusSq h 1) : ℝ) : ℂ) * Complex.I * (z : ℂ) *
        (Circle.expLoop t : ℂ) =
      ((Real.sqrt (sliceAnnulusRadiusSq h 1) : ℝ) : ℂ) * Complex.I *
        ((z * Circle.expLoop t : Circle) : ℂ)
    rw [Circle.coe_mul, mul_assoc]
  have ha : innerArc h p = (F.evalAt 1).cast e₀ e₁ := by
    apply Path.ext
    funext t
    change A (p t) = A (p t * 1)
    rw [mul_one]
  rw [hc z₀ e₀, hc z₁ e₁, ha]
  exact hs.pathCast e₀ e₁

/-- The transport of inner boundary circuits, after the inclusion `roundSliceLevel b h hh` of the
slice into the round crossing half (X, lines 947–955 and 1034–1039). -/
theorem innerCircuitAt_trans_innerArc_round (b : Bool) (h : Height)
    (hh : cutoff ≤ directed b h.val) {z₀ z₁ : Circle} (p : Path z₀ z₁) :
    ((((innerCircuitAt h _ (sliceAnnularPoint_one_normSq h z₀)).map
        (roundSliceLevel b h hh).continuous)).trans
        ((innerArc h p).map (roundSliceLevel b h hh).continuous)).Homotopic
      (((innerArc h p).map (roundSliceLevel b h hh).continuous).trans
        ((innerCircuitAt h _ (sliceAnnularPoint_one_normSq h z₁)).map
          (roundSliceLevel b h hh).continuous)) := by
  rw [← Path.map_trans, ← Path.map_trans]
  exact (innerCircuitAt_trans_innerArc h p).map _

private theorem exists_circlePath_directed_re (side : Bool) (z₀ z₁ : Circle)
    (h₀ : 0 ≤ directed side (z₀ : ℂ).re) (h₁ : 0 ≤ directed side (z₁ : ℂ).re) :
    ∃ p : Path z₀ z₁, ∀ t, 0 ≤ directed side (p t : ℂ).re := by
  have hnorm (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
    simpa [pow_two, Complex.normSq_apply] using Circle.normSq_coe z
  have hb (z : Circle) : -(1 : ℝ) ≤ (z : ℂ).im ∧ (z : ℂ).im ≤ 1 := by
    have hs : (z : ℂ).im ^ 2 ≤ (1 : ℝ) ^ 2 := by nlinarith [hnorm z, sq_nonneg (z : ℂ).re]
    exact abs_le.mp (by simpa using sq_le_sq.mp hs)
  let x (t : I) := (1 - (t : ℝ)) * (z₀ : ℂ).im + (t : ℝ) * (z₁ : ℂ).im
  have hx (t : I) : -(1 : ℝ) ≤ x t ∧ x t ≤ 1 := by
    have ht := t.property.1
    have htc := sub_nonneg.mpr t.property.2
    constructor
    · nlinarith [mul_nonneg htc (show 0 ≤ (z₀ : ℂ).im + 1 by linarith [(hb z₀).1]),
        mul_nonneg ht (show 0 ≤ (z₁ : ℂ).im + 1 by linarith [(hb z₁).1])]
    · nlinarith [mul_nonneg htc (sub_nonneg.mpr (hb z₀).2),
        mul_nonneg ht (sub_nonneg.mpr (hb z₁).2)]
  let w (t : I) : ℂ := ⟨directed side (Real.sqrt (1 - x t ^ 2)), x t⟩
  have hw (t : I) : w t ∈ Metric.sphere (0 : ℂ) 1 := by
    have hs : 0 ≤ 1 - x t ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr (hx t).2)
        (show 0 ≤ 1 + x t by linarith [(hx t).1])]
    have hc : (w t).re ^ 2 = 1 - x t ^ 2 := by
      cases side <;> simpa [w, directed] using Real.sq_sqrt hs
    have hsq : normSq (w t) = 1 := by
      rw [Complex.normSq_apply]
      change (w t).re * (w t).re + x t * x t = 1
      nlinarith
    rw [mem_sphere_zero_iff_norm, Complex.norm_def, hsq, Real.sqrt_one]
  have hre (z : Circle) (hz : 0 ≤ directed side (z : ℂ).re) :
      directed side (Real.sqrt (1 - (z : ℂ).im ^ 2)) = (z : ℂ).re := by
    have he : 1 - (z : ℂ).im ^ 2 = (z : ℂ).re ^ 2 := by linarith [hnorm z]
    rw [he, Real.sqrt_sq_eq_abs]
    cases side
    · change 0 ≤ -(z : ℂ).re at hz
      simp [directed, abs_of_nonpos (by linarith : (z : ℂ).re ≤ 0)]
    · exact abs_of_nonneg hz
  let p : Path z₀ z₁ :=
    { toFun := fun t => ⟨w t, hw t⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        change Continuous fun t => Complex.equivRealProdCLM.symm
          (directed side (Real.sqrt (1 - x t ^ 2)), x t)
        apply Complex.equivRealProdCLM.symm.continuous.comp
        cases side <;> simp only [directed, Bool.false_eq_true, ite_false, ite_true, x] <;> fun_prop
      source' := by
        apply Subtype.ext
        exact Complex.ext (by simpa [w, x] using hre z₀ h₀) (by simp [w, x])
      target' := by
        apply Subtype.ext
        exact Complex.ext (by simpa [w, x] using hre z₁ h₁) (by simp [w, x]) }
  refine ⟨p, fun t => ?_⟩
  change 0 ≤ directed side (directed side (Real.sqrt (1 - x t ^ 2)))
  cases side <;> simp [directed]

private theorem exists_sliceAnnularPoint_inner (h : Height) (q : Slice h)
    (hq : normSq q.val = h.val / 2 + 3 / 8) :
    ∃ z : Circle, sliceAnnularPoint h (1, z) = q := by
  let r := Real.sqrt (sliceAnnulusRadiusSq h 1)
  have hr : 0 < r := Real.sqrt_pos.mpr (sliceAnnulusRadiusSq_pos h 1)
  have hqr : ‖q.val‖ = r := by
    rw [Complex.norm_def, hq]
    unfold r sliceAnnulusRadiusSq
    congr 1
    simp only [Set.Icc.coe_one]
    ring
  have hrI : (r : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') Complex.I_ne_zero
  let z : Circle := ⟨q.val / ((r : ℂ) * Complex.I), by
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr, hqr, div_self hr.ne']⟩
  refine ⟨z, Subtype.ext ?_⟩
  change (r : ℂ) * Complex.I * (q.val / ((r : ℂ) * Complex.I)) = q.val
  field_simp

private theorem sliceAnnularPoint_one_directed_im (side : Bool) (h : Height) (z : Circle) :
    0 ≤ directed side (sliceAnnularPoint h (1, z)).val.im ↔ 0 ≤ directed side (z : ℂ).re := by
  let r := Real.sqrt (sliceAnnulusRadiusSq h 1)
  have hr : 0 < r := Real.sqrt_pos.mpr (sliceAnnulusRadiusSq_pos h 1)
  have him : (sliceAnnularPoint h (1, z)).val.im = r * (z : ℂ).re := by
    change ((r : ℂ) * Complex.I * (z : ℂ)).im = _
    simp [Complex.mul_im, Complex.mul_re]
  have hd : directed side (r * (z : ℂ).re) = r * directed side (z : ℂ).re := by
    cases side <;> simp [directed, mul_neg]
  rw [him, hd, mul_nonneg_iff_of_pos_left hr]

/-- A slice point of weak transverse sign lies in the corresponding member of the round cover.
At a real point the positive radial gap gives strict cover membership (X, lines 947–955). -/
theorem roundSliceLevel_mem_cover_of_weak_sign (b side : Bool) (h : Height)
    (hh : cutoff ≤ directed b h.val) (w : Slice h) (hw : 0 ≤ directed side w.val.im) :
    roundSliceLevel b h hh w ∈ roundCover b side := by
  let q := roundSliceLevel b h hh w
  have hq : 0 ≤ directed side q.val.1 := hw
  change 0 < directed side q.val.1 + roundGap q.val.2
  by_cases hz : q.val.1 = 0
  · have hn : roundRadius q.val.2 ≠ 1 := q.property.2.resolve_left (by simp [hz])
    exact add_pos_of_nonneg_of_pos hq (abs_pos.mpr (sub_ne_zero.mpr hn))
  · have hp : 0 < directed side q.val.1 := by
      refine lt_of_le_of_ne hq ?_
      cases side
      · intro he
        exact hz (by linarith [show 0 = -q.val.1 from he])
      · exact fun he => hz he.symm
    exact add_pos_of_pos_of_nonneg hp (abs_nonneg _)

/-- Two inner-edge points in the same closed transverse semicircle can be joined in that
semicircle. The image of this path in either round half transports the positive circuit class
at the first point to the positive circuit class at the second (X, lines 947–955 and 1034–1039). -/
theorem exists_innerCircuitAt_semicircle_transport (b side : Bool) (h : Height)
    (hh : cutoff ≤ directed b h.val) (q₀ q₁ : Slice h)
    (hr₀ : normSq q₀.val = h.val / 2 + 3 / 8) (hr₁ : normSq q₁.val = h.val / 2 + 3 / 8)
    (hs₀ : 0 ≤ directed side q₀.val.im) (hs₁ : 0 ≤ directed side q₁.val.im) :
    ∃ p : Path q₀ q₁,
      (∀ t, normSq (p t).val = h.val / 2 + 3 / 8 ∧ 0 ≤ directed side (p t).val.im) ∧
      (∀ t, roundSliceLevel b h hh (p t) ∈ roundCover b side) ∧
      (((innerCircuitAt h q₀ hr₀).map (roundSliceLevel b h hh).continuous).trans
        (p.map (roundSliceLevel b h hh).continuous)).Homotopic
        ((p.map (roundSliceLevel b h hh).continuous).trans
          ((innerCircuitAt h q₁ hr₁).map (roundSliceLevel b h hh).continuous)) := by
  obtain ⟨z₀, rfl⟩ := exists_sliceAnnularPoint_inner h q₀ hr₀
  obtain ⟨z₁, rfl⟩ := exists_sliceAnnularPoint_inner h q₁ hr₁
  obtain ⟨p, hp⟩ := exists_circlePath_directed_re side z₀ z₁
    ((sliceAnnularPoint_one_directed_im side h z₀).mp hs₀)
    ((sliceAnnularPoint_one_directed_im side h z₁).mp hs₁)
  have hsign (t : I) : 0 ≤ directed side (innerArc h p t).val.im :=
    (sliceAnnularPoint_one_directed_im side h (p t)).mpr (hp t)
  exact ⟨innerArc h p, fun t => ⟨sliceAnnularPoint_one_normSq h (p t), hsign t⟩,
    fun t => roundSliceLevel_mem_cover_of_weak_sign b side h hh _ (hsign t),
    innerCircuitAt_trans_innerArc_round b h hh p⟩

end ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap
