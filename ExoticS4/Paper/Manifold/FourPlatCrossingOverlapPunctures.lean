import ExoticS4.Paper.Manifold.FourPlatCrossingCoverMarking

/-!
# The four moving punctures in the crossing overlap

The two imaginary parameters on this band are the two quadratic roots
of the original height equation. Their positive real coordinates are
strictly ordered. Thus each slice of the inside region loses two negative
points and each slice of the outside region loses two positive points.
-/

open TauCeti Set Topology Metric
open scoped Real

noncomputable section

namespace ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap

/-- The height interval of the original crossing overlap. -/
abbrev Height := Ioo (-1 / 12 : ℝ) (1 / 12)

private def discriminant (h : Height) : ℝ := √(33 - 32 * h.val)

private theorem discriminant_sq (h : Height) : discriminant h ^ 2 = 33 - 32 * h.val := by
  exact Real.sq_sqrt (by linarith [h.property.2])

private theorem discriminant_bounds (h : Height) : 5 < discriminant h ∧ discriminant h < 6 := by
  have hn : 0 ≤ discriminant h := Real.sqrt_nonneg _
  have hlo : (5 : ℝ) ^ 2 < discriminant h ^ 2 := by rw [discriminant_sq]; linarith [h.property.2]
  have hhi : discriminant h ^ 2 < (6 : ℝ) ^ 2 := by rw [discriminant_sq]; linarith [h.property.1]
  exact ⟨(sq_lt_sq₀ (by norm_num) hn).1 hlo, (sq_lt_sq₀ hn (by norm_num)).1 hhi⟩

private def upperRoot (h : Height) : ℝ := (1 + discriminant h) / 8
private def lowerRoot (h : Height) : ℝ := (1 - discriminant h) / 8

private theorem upperRoot_bounds (h : Height) : 3 / 4 < upperRoot h ∧ upperRoot h < 7 / 8 := by
  constructor <;> unfold upperRoot <;> linarith [discriminant_bounds h |>.1, discriminant_bounds h |>.2]

private theorem lowerRoot_bounds (h : Height) : -5 / 8 < lowerRoot h ∧ lowerRoot h < -1 / 2 := by
  constructor <;> unfold lowerRoot <;> linarith [discriminant_bounds h |>.1, discriminant_bounds h |>.2]

/-- The positive inner strand coordinate in the horizontal crossing band. -/
def inner (h : Height) : ℝ := √(1 - upperRoot h ^ 2)

/-- The positive outer strand coordinate in the horizontal crossing band. -/
def outer (h : Height) : ℝ := √(1 - lowerRoot h ^ 2)

private theorem inner_sq (h : Height) : inner h ^ 2 = 1 - upperRoot h ^ 2 :=
  Real.sq_sqrt (by nlinarith [(upperRoot_bounds h).1, (upperRoot_bounds h).2])

private theorem outer_sq (h : Height) : outer h ^ 2 = 1 - lowerRoot h ^ 2 :=
  Real.sq_sqrt (by nlinarith [(lowerRoot_bounds h).1, (lowerRoot_bounds h).2])

theorem continuous_inner : Continuous inner := by unfold inner upperRoot discriminant; fun_prop

theorem continuous_outer : Continuous outer := by unfold outer lowerRoot discriminant; fun_prop

theorem inner_outer_bounds (h : Height) : 0 < inner h ∧ inner h < outer h ∧ outer h < 1 := by
  have hi : 0 ≤ inner h := Real.sqrt_nonneg _
  have ho : 0 ≤ outer h := Real.sqrt_nonneg _
  have hu := upperRoot_bounds h
  have hl := lowerRoot_bounds h
  have hsq : lowerRoot h ^ 2 < upperRoot h ^ 2 := by
    have hh : -lowerRoot h < upperRoot h := by linarith [hu.1, hl.1]
    have he := (sq_lt_sq₀ (by linarith [hl.2]) (by linarith [hu.1])).2 hh
    simpa only [neg_sq] using he
  refine ⟨?_, ?_, ?_⟩
  · apply (sq_lt_sq₀ (le_refl 0) hi).1
    have hh := (sq_lt_sq₀ (by linarith [hu.1]) zero_le_one).2 (show upperRoot h < 1 by linarith [hu.2])
    rw [inner_sq]
    norm_num only [zero_pow (by decide : 2 ≠ 0)] at ⊢
    linarith
  · apply (sq_lt_sq₀ hi ho).1
    rw [inner_sq, outer_sq]
    linarith
  · apply (sq_lt_sq₀ ho (by norm_num)).1
    have hh : 0 < lowerRoot h ^ 2 := sq_pos_of_ne_zero (ne_of_lt (by linarith [hl.2]))
    rw [outer_sq, one_pow]
    linarith

/-- Uniform radial windows separating the four strand tracks throughout the crossing band. -/
theorem strand_windows (h : Height) :
    2 / 5 < inner h ∧ inner h < 7 / 10 ∧ 3 / 4 < outer h ∧ outer h < 9 / 10 := by
  obtain ⟨hi,hio,_⟩ := inner_outer_bounds h
  have hn := (hi.trans hio).le
  obtain ⟨hu₀,hu₁⟩ := upperRoot_bounds h
  obtain ⟨hl₀,hl₁⟩ := lowerRoot_bounds h
  have hs₀ := (sq_lt_sq₀ (by norm_num : 0 ≤ (3 / 4 : ℝ)) (by linarith : 0 ≤ upperRoot h)).2 hu₀
  have hs₁ := (sq_lt_sq₀ (by linarith : 0 ≤ upperRoot h) (by norm_num)).2 hu₁
  have ht₀ := (sq_lt_sq₀ (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by linarith : 0 ≤ -lowerRoot h)).2
    (by linarith : (1 / 2 : ℝ) < -lowerRoot h)
  have ht₁ := (sq_lt_sq₀ (by linarith : 0 ≤ -lowerRoot h) (by norm_num)).2
    (by linarith : -lowerRoot h < 5 / 8)
  rw [neg_sq] at ht₀ ht₁
  refine ⟨?_,?_,?_,?_⟩
  · exact (sq_lt_sq₀ (by norm_num) hi.le).1 (by rw [inner_sq]; linarith)
  · exact (sq_lt_sq₀ hi.le (by norm_num)).1 (by rw [inner_sq]; linarith)
  · exact (sq_lt_sq₀ (by norm_num) hn).1 (by rw [outer_sq]; linarith)
  · exact (sq_lt_sq₀ hn (by norm_num)).1 (by rw [outer_sq]; linarith)

private theorem heightEq (h : Height) {y : ℝ}
    (hy : y = upperRoot h ∨ y = lowerRoot h) :
    2 * (1 - y ^ 2) - 1 + y / 2 = h.val := by
  rcases hy with rfl | rfl <;> simp only [upperRoot, lowerRoot] <;> nlinarith [discriminant_sq h]

private theorem parameter_root (h : Height) {z : Circle} (hz : (strand z).2 = h.val) :
    (z : ℂ).im = upperRoot h ∨ (z : ℂ).im = lowerRoot h := by
  have hn : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
    simpa [Complex.normSq_apply, sq] using Circle.normSq_coe z
  change 2 * (z : ℂ).re ^ 2 - 1 + (z : ℂ).im / 2 = h.val at hz
  have he : (8 * (z : ℂ).im - 1) ^ 2 = discriminant h ^ 2 := by
    rw [discriminant_sq]
    nlinarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he | he
  · left
    unfold upperRoot
    linarith
  · right
    unfold lowerRoot
    linarith

private theorem strand_at (h : Height) {x y : ℝ} (hxy : x ^ 2 + y ^ 2 = 1)
    (hy : y = upperRoot h ∨ y = lowerRoot h) : (x : ℂ) ∈ strandSlice h.val := by
  let z : Circle := ⟨⟨x,y⟩, mem_sphere_zero_iff_norm.mpr (by
    have hn : ‖(⟨x,y⟩ : ℂ)‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      change x * x + y * y = 1
      simpa only [pow_two] using hxy
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by simpa using hn))⟩
  have hheight : (strand z).2 = h.val := by
    change 2 * x ^ 2 - 1 + y / 2 = h.val
    have he := heightEq h hy
    linarith
  exact ⟨z, Prod.ext (lowerStrand_real (hheight.le.trans (by linarith [h.property.2]))) hheight⟩

/-- Every horizontal slice in the crossing overlap has exactly the four indicated punctures. -/
theorem strandSlice_eq (h : Height) :
    strandSlice h.val = {((-(outer h) : ℝ) : ℂ), ((-(inner h) : ℝ) : ℂ), (inner h : ℂ), (outer h : ℂ)} := by
  ext w
  constructor
  · rintro ⟨z,hz⟩
    have hh : (strand z).2 = h.val := congrArg Prod.snd hz
    have hw : w = ((z : ℂ).re : ℂ) := (congrArg Prod.fst hz).symm.trans
      (lowerStrand_real (hh.le.trans (by linarith [h.property.2])))
    have hn : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
      simpa [Complex.normSq_apply, sq] using Circle.normSq_coe z
    rcases parameter_root h hh with hi | ho
    · have he : (z : ℂ).re ^ 2 = inner h ^ 2 := by rw [inner_sq]; rw [hi] at hn; linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he | he <;> simp [hw, he]
    · have he : (z : ℂ).re ^ 2 = outer h ^ 2 := by rw [outer_sq]; rw [ho] at hn; linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he | he <;> simp [hw, he]
  · simp only [mem_insert_iff, mem_singleton_iff]
    rintro (rfl | rfl | rfl | rfl)
    · exact strand_at h (by rw [neg_sq, outer_sq]; ring) (Or.inr rfl)
    · exact strand_at h (by rw [neg_sq, inner_sq]; ring) (Or.inl rfl)
    · exact strand_at h (by rw [inner_sq]; ring) (Or.inl rfl)
    · exact strand_at h (by rw [outer_sq]; ring) (Or.inr rfl)

private theorem norm_neg_add_one {x : ℝ} (hx : x < 1) :
    ‖(((-x : ℝ) : ℂ)) + 1‖ = 1 - x := by
  rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
    Real.norm_of_nonneg (by linarith)]
  ring

private theorem norm_pos_add_one {x : ℝ} (hx : 0 < x) :
    ‖(x : ℂ) + 1‖ = 1 + x := by
  rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  ring

/-- The actual inside slice has the two negative strand punctures. -/
theorem inside_punctures (h : Height) :
    ball (-1 : ℂ) 1 ∩ strandSlice h.val = {((-(outer h) : ℝ) : ℂ), ((-(inner h) : ℝ) : ℂ)} := by
  obtain ⟨hi,hio,ho⟩ := inner_outer_bounds h
  have hoi : 0 < outer h := hi.trans hio
  rw [strandSlice_eq]
  ext w
  simp only [mem_inter_iff, mem_ball, dist_eq_norm, sub_neg_eq_add, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hw, (rfl | rfl | rfl | rfl)⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · rw [norm_pos_add_one hi] at hw
      linarith
    · rw [norm_pos_add_one hoi] at hw
      linarith
  · rintro (rfl | rfl)
    · exact ⟨by rw [norm_neg_add_one ho]; linarith, Or.inl rfl⟩
    · exact ⟨by rw [norm_neg_add_one (hio.trans ho)]; linarith, Or.inr (Or.inl rfl)⟩

/-- The actual outside slice has the two positive strand punctures. -/
theorem outside_punctures (h : Height) :
    (closedBall (-1 : ℂ) 1)ᶜ ∩ strandSlice h.val = {(inner h : ℂ), (outer h : ℂ)} := by
  obtain ⟨hi,hio,ho⟩ := inner_outer_bounds h
  have hoi : 0 < outer h := hi.trans hio
  rw [strandSlice_eq]
  ext w
  simp only [mem_inter_iff, mem_compl_iff, mem_closedBall, dist_eq_norm, sub_neg_eq_add,
    not_le, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hw, (rfl | rfl | rfl | rfl)⟩
    · rw [norm_neg_add_one ho] at hw
      linarith
    · rw [norm_neg_add_one (hio.trans ho)] at hw
      linarith
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨by rw [norm_pos_add_one hi]; linarith, Or.inr (Or.inr (Or.inl rfl))⟩
    · exact ⟨by rw [norm_pos_add_one hoi]; linarith, Or.inr (Or.inr (Or.inr rfl))⟩

end ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap
