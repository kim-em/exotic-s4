import ExoticS4.Paper.Manifold.FourPlatCrossingSideRetract

/-!
# Planar coordinates on the strict crossing halves

A height-preserving ambient homeomorphism undoes the rotation on the four-plat
strand. On either strict half, the crossing circle has already been excluded
by height. The remaining complement is that of an explicit planar curve.
-/

open TauCeti Set Topology Complex Metric

noncomputable section

namespace ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap

private def heightShear : (ℂ × ℝ) ≃ₜ ℂ × ℝ where
  toFun q := (q.1, 2 * normSq q.1 - 1 + q.2 / 2)
  invFun q := (q.1, 2 * (q.2 - 2 * normSq q.1 + 1))
  left_inv q := by
    refine Prod.ext ?_ ?_
    · rfl
    · change 2 * (2 * normSq q.1 - 1 + q.2 / 2 - 2 * normSq q.1 + 1) = q.2
      ring
  right_inv q := by
    refine Prod.ext ?_ ?_
    · rfl
    · change 2 * normSq q.1 - 1 + 2 * (q.2 - 2 * normSq q.1 + 1) / 2 = q.2
      ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Undo the twist while keeping the actual crossing height. -/
def planarize : (ℂ × ℝ) ≃ₜ ℂ × ℝ := straightenCoordinates.symm.trans heightShear

@[simp]
theorem planarize_height (q : ℂ × ℝ) : (planarize q).2 = q.2 := by
  change (straightenCoordinates (straightenCoordinates.symm q)).2 = q.2
  rw [Homeomorph.apply_symm_apply]

@[simp]
theorem planarize_symm_height (q : ℂ × ℝ) : (planarize.symm q).2 = q.2 := by
  simpa using (planarize_height (planarize.symm q)).symm

/-- The same strand parameter with no angular rotation. -/
def planarStrand (z : Circle) : ℂ × ℝ :=
  ((z : ℂ).re, 2 * (z : ℂ).re ^ 2 - 1 + (z : ℂ).im / 2)

@[simp]
theorem planarize_strand (z : Circle) : planarize (strand z) = planarStrand z := by
  apply Prod.ext
  · rw [← straightenCoordinates_circle z]
    change (heightShear (straightenCoordinates.symm
      (straightenCoordinates ((↑(z : ℂ).re : ℂ), (z : ℂ).im)))).1 = _
    rw [Homeomorph.symm_apply_apply]
    rfl
  · rw [planarize_height]
    rfl

/-- In planar coordinates the excluded curve has a single explicit real equation. -/
theorem mem_range_planarStrand (q : ℂ × ℝ) :
    q ∈ range planarStrand ↔ q.1.im = 0 ∧
      q.1.re ^ 2 + (2 * (q.2 - 2 * q.1.re ^ 2 + 1)) ^ 2 = 1 := by
  constructor
  · rintro ⟨z,rfl⟩
    refine ⟨rfl,?_⟩
    have hz : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
      simpa [Complex.normSq_apply,sq] using Circle.normSq_coe z
    have hs : 2 * ((planarStrand z).2 - 2 * (planarStrand z).1.re ^ 2 + 1) =
        (z : ℂ).im := by
      simp only [planarStrand, Complex.ofReal_re]
      ring
    rw [hs]
    exact hz
  · rintro ⟨him,heq⟩
    let s := 2 * (q.2 - 2 * q.1.re ^ 2 + 1)
    let w : ℂ := ⟨q.1.re,s⟩
    have hw : w ∈ sphere (0 : ℂ) 1 := by
      apply mem_sphere_zero_iff_norm.mpr
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← Complex.normSq_eq_norm_sq]
      simpa [Complex.normSq_apply,w,s,sq] using heq
    refine ⟨⟨w,hw⟩,Prod.ext ?_ ?_⟩
    · apply Complex.ext
      · rfl
      · exact him.symm
    · change 2 * q.1.re ^ 2 - 1 + s / 2 = q.2
      dsimp [s]
      ring

/-- The explicit planar strand complement on the selected closed height half. -/
def planarHalf (b : Bool) : Set (ℂ × ℝ) :=
  {q | cutoff ≤ directed b q.2 ∧ q ∉ range planarStrand}

private theorem planarize_not_strand_iff (q : ℂ × ℝ) :
    planarize q ∉ range planarStrand ↔ q ∉ range strand := by
  simp only [Set.mem_range, ← planarize_strand, planarize.injective.eq_iff]

private theorem far_from_crossing (b : Bool) {q : ℂ × ℝ}
    (h : cutoff ≤ directed b q.2) : q ∉ range crossing := by
  rintro ⟨z,rfl⟩
  have hh : directed b (crossing z).2 = 0 := by cases b <;> simp [crossing,directed]
  rw [hh] at h
  norm_num [cutoff] at h

/-- Actual strict halves are homeomorphic to the complements of the planar strands. -/
def heightHalfPlanar (b : Bool) : heightHalf b ≃ₜ planarHalf b where
  toFun x := ⟨planarize x.val.val, by
    refine ⟨?_,(planarize_not_strand_iff _).2 (fun h ↦ x.val.property (Or.inl h))⟩
    have h : cutoff ≤ directed b x.val.val.2 := x.property
    simpa only [planarize_height] using h⟩
  invFun q := ⟨⟨planarize.symm q.val, by
    rintro (h | h)
    · apply q.property.2
      obtain ⟨z,hz⟩ := h
      exact ⟨z, by rw [← planarize_strand,hz,Homeomorph.apply_symm_apply]⟩
    · apply far_from_crossing b (q := planarize.symm q.val) _ h
      simpa only [planarize_symm_height] using q.property.1⟩,
    by
      change cutoff ≤ directed b (planarize.symm q.val).2
      simpa only [planarize_symm_height] using q.property.1⟩
  left_inv x := Subtype.ext (Subtype.ext (planarize.symm_apply_apply x.val.val))
  right_inv q := Subtype.ext (planarize.apply_symm_apply q.val)
  continuous_toFun :=
    (planarize.continuous.comp (continuous_subtypeVal.comp continuous_subtypeVal)).subtype_mk _
  continuous_invFun :=
    ((planarize.symm.continuous.comp continuous_subtypeVal).subtype_mk _).subtype_mk _

/-- The real height expressed in the round planar parameters `(x,s)`. -/
def roundHeight (u : ℝ × ℝ) : ℝ := 2 * u.1 ^ 2 - 1 + u.2 / 2

/-- A planar cross-section cut off at the fixed height on one chosen side. -/
def roundBase (b : Bool) : Set (ℝ × ℝ) := {u | cutoff ≤ directed b (roundHeight u)}

/-- In round parameters, only the unit circle at zero transverse coordinate is deleted. -/
def roundHalf (b : Bool) : Set (ℝ × (ℝ × ℝ)) :=
  {q | q.2 ∈ roundBase b ∧ (q.1 ≠ 0 ∨ q.2.1 ^ 2 + q.2.2 ^ 2 ≠ 1)}

private def roundCoordinates : (ℂ × ℝ) ≃ₜ ℝ × (ℝ × ℝ) where
  toFun q := (q.1.im, (q.1.re, 2 * (q.2 - 2 * q.1.re ^ 2 + 1)))
  invFun q := (⟨q.2.1,q.1⟩, roundHeight q.2)
  left_inv q := by
    refine Prod.ext (Complex.ext rfl rfl) ?_
    change 2 * q.1.re ^ 2 - 1 + (2 * (q.2 - 2 * q.1.re ^ 2 + 1)) / 2 = q.2
    ring
  right_inv q := by
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · rfl
      · change 2 * (roundHeight q.2 - 2 * q.2.1 ^ 2 + 1) = q.2.2
        unfold roundHeight
        ring
  continuous_toFun := by fun_prop
  continuous_invFun := by
    have hc : Continuous (fun q : ℝ × (ℝ × ℝ) ↦ (⟨q.2.1,q.1⟩ : ℂ)) := by
      have h : Continuous (fun q : ℝ × (ℝ × ℝ) ↦
          (q.2.1 : ℂ) + (q.1 : ℂ) * Complex.I) := by fun_prop
      refine h.congr fun q ↦ Complex.ext ?_ ?_ <;> simp
    exact hc.prodMk (by unfold roundHeight; fun_prop)

private theorem round_mem (b : Bool) (q : ℂ × ℝ) :
    roundCoordinates q ∈ roundHalf b ↔ q ∈ planarHalf b := by
  have he : roundHeight (roundCoordinates q).2 = q.2 := by
    change 2 * q.1.re ^ 2 - 1 + (2 * (q.2 - 2 * q.1.re ^ 2 + 1)) / 2 = q.2
    ring
  change (cutoff ≤ directed b (roundHeight (roundCoordinates q).2) ∧
    (q.1.im ≠ 0 ∨ q.1.re ^ 2 + (2 * (q.2 - 2 * q.1.re ^ 2 + 1)) ^ 2 ≠ 1)) ↔
      (cutoff ≤ directed b q.2 ∧ q ∉ range planarStrand)
  rw [he,mem_range_planarStrand,not_and_or]

/-- The height half in coordinates split into a transverse line and a round planar base. -/
def heightHalfRound (b : Bool) : heightHalf b ≃ₜ roundHalf b :=
  (heightHalfPlanar b).trans (roundCoordinates.subtype (fun q ↦ (round_mem b q).symm))

end ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap
