import ExoticS4.Paper.Manifold.SatelliteCutRegions

/-!
# Polar annuli of the two satellite end-pants halves

In an end pants cut by the chord of real coordinate one half, the two closed
halves are annuli about their original strand centers. On a polar ray the outer
endpoint is the first of the chord and the boundary circle of radius two
(X l.652–656, 864–883).
-/

open Set Topology
open scoped unitInterval

noncomputable section
namespace ExoticS4.KnotBar.Satellite.MarkedSatellite
namespace EndPantsAnnuli

/-- The center of the marked hole in the zero or one half. -/
def center : Bool → ℂ
  | false => 0
  | true => 1

/-- The closed strand half-plane in the original pants coordinates. -/
def inHalf (b : Bool) (z : ℂ) : Prop := if b then 1/2 ≤ z.re else z.re ≤ 1/2

/-- The original compact end pants on the indicated closed side of its separating chord. -/
def halfPants (b : Bool) := {z : Pants | inHalf b z.val}

/-- The ray of original meridian argument `w`, based at the selected strand. -/
def ray (b : Bool) (w : Circle) (r : ℝ) : ℂ := center b + (r : ℂ) * (w : ℂ)

private theorem dist_ray (b : Bool) (w : Circle) {r : ℝ} (hr : 0 ≤ r) :
    ‖ray b w r - center b‖ = r := by
  rw [ray, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr, Circle.norm_coe, mul_one]

private theorem disk_sq (w : Circle) (r : ℝ) : ‖ray true w r‖^2 = 1+r^2+2*r*(w : ℂ).re := by
  have hw : Complex.normSq (w : ℂ) = 1 := by rw [← Complex.sq_norm, Circle.norm_coe, one_pow]
  rw [ray, center, Complex.sq_norm, Complex.normSq_add, Complex.normSq_mul, Complex.normSq_ofReal, hw]
  simp
  ring

private def diskRadius (b : Bool) (w : Circle) : ℝ := if b then
    √((w : ℂ).re^2+3) - (w : ℂ).re else 2

private theorem root_bounds (x : ℝ) : |x| < √(x^2+3) := by
  have h := Real.sq_sqrt (show 0 ≤ x^2+3 by positivity)
  have hn := Real.sqrt_nonneg (x^2+3)
  rw [abs_lt]
  constructor <;> nlinarith [sq_nonneg x]

private theorem diskRadius_pos (b : Bool) (w : Circle) : 0 < diskRadius b w := by
  cases b
  · norm_num [diskRadius]
  · have h := (abs_lt.mp (root_bounds (w : ℂ).re)).2
    simpa [diskRadius] using sub_pos.mpr h

private theorem disk_poly (w : Circle) (r : ℝ) :
    ‖ray true w r‖^2 - 4 = (r - diskRadius true w) * (r + (w : ℂ).re + √((w : ℂ).re^2+3)) := by
  rw [disk_sq]
  simp only [diskRadius, ite_true]
  nlinarith [Real.sq_sqrt (show 0 ≤ (w : ℂ).re^2+3 by positivity)]

private theorem disk_mem (b : Bool) (w : Circle) {r : ℝ} (hr : 0 ≤ r) :
    ‖ray b w r‖ ≤ 2 ↔ r ≤ diskRadius b w := by
  cases b
  · simp only [ray, center, zero_add, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr,
      Circle.norm_coe, mul_one, diskRadius, Bool.false_eq_true, ite_false]
  · have hp : 0 < r + (w : ℂ).re + √((w : ℂ).re^2+3) := by
      linarith [(abs_lt.mp (root_bounds (w : ℂ).re)).1]
    have h := disk_poly w r
    constructor
    · intro he
      by_contra! hlt
      have hh := mul_pos (sub_pos.mpr hlt) hp
      nlinarith [norm_nonneg (ray true w r)]
    · intro he
      have hh := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he) hp.le
      nlinarith [norm_nonneg (ray true w r)]

private theorem disk_edge (b : Bool) (w : Circle) :
    ‖ray b w (diskRadius b w)‖ = 2 := by
  cases b
  · norm_num [ray, center, diskRadius]
  · have hh := disk_poly w (diskRadius true w)
    rw [sub_self, zero_mul] at hh
    nlinarith [norm_nonneg (ray true w (diskRadius true w))]

private def chordSlope (b : Bool) (w : Circle) := if b then -2*(w : ℂ).re else 2*(w : ℂ).re

private theorem ray_half (b : Bool) (w : Circle) (r : ℝ) :
    inHalf b (ray b w r) ↔ r * chordSlope b w ≤ 1 := by
  cases b <;> simp [chordSlope, inHalf, ray, center] <;> constructor <;> intro h <;> linarith

private def slope (b : Bool) (w : Circle) := max (1 / diskRadius b w) (chordSlope b w)

private theorem slope_pos (b : Bool) (w : Circle) : 0 < slope b w :=
  (one_div_pos.mpr (diskRadius_pos b w)).trans_le (le_max_left _ _)

/-- Distance from the strand center to the first intersection with the separating chord or outer rim. -/
def outerRadius (b : Bool) (w : Circle) := 1 / slope b w

private theorem radius_iff (b : Bool) (w : Circle) {r : ℝ} (hr : 0 ≤ r) :
    r ≤ outerRadius b w ↔ ‖ray b w r‖ ≤ 2 ∧ inHalf b (ray b w r) := by
  rw [outerRadius, le_div_iff₀ (slope_pos b w), slope, mul_max_of_nonneg _ _ hr, max_le_iff,
    disk_mem b w hr, ray_half]
  have h : r * (1 / diskRadius b w) ≤ 1 ↔ r ≤ diskRadius b w := by
    rw [← mul_div_assoc, mul_one, div_le_iff₀ (diskRadius_pos b w), one_mul]
  rw [h]

private theorem half_radius (b : Bool) (w : Circle) : 1/2 ≤ outerRadius b w := by
  apply (radius_iff b w (by norm_num)).2
  have hnorm := norm_add_le (center b) (((1/2 : ℝ) : ℂ)*(w : ℂ))
  have hre := abs_le.mp (Complex.abs_re_le_norm (w : ℂ))
  rw [Circle.norm_coe] at hre
  constructor
  · unfold ray
    cases b <;> norm_num [center] at hnorm ⊢
    linarith
  · cases b <;> simp [inHalf, ray, center] <;> linarith

private theorem radius_cont (b : Bool) : Continuous (outerRadius b) := by
  have hd : Continuous (diskRadius b) := by cases b <;> unfold diskRadius <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> fun_prop
  have hc : Continuous (chordSlope b) := by cases b <;> unfold chordSlope <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> fun_prop
  exact continuous_const.div ((continuous_const.div hd (fun w ↦ (diskRadius_pos b w).ne')).max hc) fun w ↦ (slope_pos b w).ne'

private theorem half_pants_mem (b : Bool) {z : ℂ} (h : inHalf b z) (hout : ‖z‖ ≤ 2)
    (hin : 1/4 ≤ ‖z - center b‖) : z ∈ StandardMarking.compactPants := by
  cases b
  · have hh : z.re ≤ 1/2 := h
    have hc := (abs_le.mp (Complex.abs_re_le_norm (z-1))).1
    rw [Complex.sub_re, Complex.one_re] at hc
    exact ⟨by simpa [center] using hin, by linarith, hout⟩
  · have hh : 1/2 ≤ z.re := h
    have hc := (abs_le.mp (Complex.abs_re_le_norm z)).2
    exact ⟨by linarith, hin, hout⟩

private def radiusAt (b : Bool) (w : Circle) (t : I) := 1/4 + t.val * (outerRadius b w - 1/4)

private theorem radiusAt_bounds (b : Bool) (w : Circle) (t : I) :
    radiusAt b w t ∈ Icc (1/4) (outerRadius b w) := by
  have hw : 0 ≤ outerRadius b w - 1/4 := by linarith [half_radius b w]
  exact ⟨le_add_of_nonneg_right (mul_nonneg t.property.1 hw), by
    unfold radiusAt
    linarith [mul_nonneg (sub_nonneg.mpr t.property.2) hw]⟩

private def annulusMap (b : Bool) (q : Circle × I) : halfPants b := by
  let r := radiusAt b q.1 q.2
  have hb := radiusAt_bounds b q.1 q.2
  have hr : 0 ≤ r := by dsimp [r]; linarith [hb.1]
  obtain ⟨ho, hh⟩ := (radius_iff b q.1 hr).mp hb.2
  exact ⟨⟨ray b q.1 r, half_pants_mem b hh ho (by rw [dist_ray b q.1 hr]; exact hb.1)⟩, hh⟩

private theorem annulus_cont (b : Bool) : Continuous (annulusMap b) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  change Continuous (fun q : Circle × I ↦ center b + ((radiusAt b q.1 q.2 : ℝ) : ℂ) * (q.1 : ℂ))
  have hr : Continuous (fun q : Circle × I ↦ radiusAt b q.1 q.2) :=
    continuous_const.add ((continuous_subtypeVal.comp continuous_snd).mul ((radius_cont b).comp continuous_fst |>.sub continuous_const))
  exact continuous_const.add ((Complex.continuous_ofReal.comp hr).mul (continuous_subtypeVal.comp continuous_fst))

private theorem annulus_inj (b : Bool) : Function.Injective (annulusMap b) := by
  rintro ⟨w, s⟩ ⟨v, t⟩ he
  let r := radiusAt b w s
  let u := radiusAt b v t
  have hr : 0 < r := by dsimp [r]; linarith [(radiusAt_bounds b w s).1]
  have hu : 0 < u := by dsimp [u]; linarith [(radiusAt_bounds b v t).1]
  have h : ray b w r = ray b v u := congrArg (fun z : halfPants b ↦ z.val.val) he
  have hdist := congrArg (fun z : ℂ ↦ ‖z - center b‖) h
  change ‖ray b w r - center b‖ = ‖ray b v u - center b‖ at hdist
  rw [dist_ray b w hr.le, dist_ray b v hu.le] at hdist
  have hw : w = v := by
    apply Subtype.ext
    unfold ray at h
    rw [← hdist] at h
    exact mul_left_cancel₀ (by exact_mod_cast hr.ne') (add_left_cancel h)
  subst v
  refine Prod.ext rfl (Subtype.ext ?_)
  change 1/4 + s.val * (outerRadius b w - 1/4) = 1/4 + t.val * (outerRadius b w - 1/4) at hdist
  exact mul_right_cancel₀ (by linarith [half_radius b w]) (add_left_cancel hdist)

private theorem annulus_surj (b : Bool) : Function.Surjective (annulusMap b) := by
  intro z
  let a := z.val.val - center b
  let r := ‖a‖
  have hil : 1/4 ≤ r := by
    cases b
    · simpa [r, a, center] using z.val.property.1
    · exact z.val.property.2.1
  have hr : 0 < r := by linarith
  let w : Circle := ⟨a / (r : ℂ), mem_sphere_zero_iff_norm.mpr (by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact div_self hr.ne')⟩
  have hz : ray b w r = z.val.val := by
    change center b + (r : ℂ) * (a / (r : ℂ)) = _
    rw [mul_comm (r : ℂ), div_mul_cancel₀ _ (by exact_mod_cast hr.ne')]
    dsimp [a]
    abel
  have hur : r ≤ outerRadius b w := (radius_iff b w hr.le).2 (hz ▸ ⟨z.val.property.2.2, z.property⟩)
  have hd : 0 < outerRadius b w - 1/4 := by linarith [half_radius b w]
  let t : I := ⟨(r-1/4)/(outerRadius b w-1/4), div_nonneg (sub_nonneg.mpr hil) hd.le,
    (div_le_one hd).mpr (by linarith)⟩
  refine ⟨(w, t), Subtype.ext (Subtype.ext ?_)⟩
  change ray b w (1/4 + (r-1/4)/(outerRadius b w-1/4)*(outerRadius b w-1/4)) = _
  rw [div_mul_cancel₀ _ hd.ne', add_sub_cancel]
  exact hz

/-- Polar coordinates give a homeomorphism of the whole annulus onto the actual closed half-pants. -/
def halfAnnulus (b : Bool) : Circle × I ≃ₜ halfPants b :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective (annulusMap b) ⟨annulus_inj b, annulus_surj b⟩)
    (annulus_cont b)

/-- Radius zero in the annular coordinate is the original meridian parametrized in positive angle. -/
theorem halfAnnulus_inner (b : Bool) (w : Circle) :
    (halfAnnulus b (w, 0)).val.val = center b + (w : ℂ)/4 := by
  change center b + ((1/4 + (0 : I).val * (outerRadius b w - 1/4) : ℝ) : ℂ) * (w : ℂ) = _
  push_cast
  ring

/-- The other boundary is the full polar locus where the chord or outer radius binds. -/
theorem halfAnnulus_outer (b : Bool) (w : Circle) :
    (halfAnnulus b (w, 1)).val.val = ray b w (outerRadius b w) := by
  change ray b w (1/4 + (1 : I).val * (outerRadius b w - 1/4)) = _
  congr 1
  change 1/4 + 1 * _ = _
  ring

/-- The angular coordinate facing the separating chord has the same cutoff on both strands. -/
def facing (b : Bool) (w : Circle) : ℝ := if b then -(w : ℂ).re else (w : ℂ).re

private theorem chordSlope_eq (b : Bool) (w : Circle) : chordSlope b w = 2 * facing b w := by
  cases b <;> simp [chordSlope, facing]

private theorem diskRadius_cmp (b : Bool) (w : Circle) :
    (1/4 ≤ facing b w → 2 ≤ diskRadius b w) ∧ (facing b w ≤ 1/4 → diskRadius b w ≤ 2) := by
  cases b
  · exact ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  · have hp : 0 < 2+(w : ℂ).re+√((w : ℂ).re^2+3) := by linarith [(abs_lt.mp (root_bounds (w : ℂ).re)).1]
    have h := disk_poly w 2
    rw [disk_sq] at h
    change (1/4 ≤ -(w : ℂ).re → _) ∧ (-(w : ℂ).re ≤ 1/4 → _)
    constructor
    · intro he
      by_contra! hlt
      have hh := mul_pos (sub_pos.mpr hlt) hp
      nlinarith
    · intro he
      by_contra! hlt
      have hh := mul_neg_of_neg_of_pos (sub_neg.mpr hlt) hp
      nlinarith

private theorem slope_order (b : Bool) (w : Circle) :
    (1 / diskRadius b w ≤ chordSlope b w ↔ 1/4 ≤ facing b w) ∧
    (chordSlope b w ≤ 1 / diskRadius b w ↔ facing b w ≤ 1/4) := by
  have hd := diskRadius_pos b w
  have ha (h : 1/4 ≤ facing b w) : 1 / diskRadius b w ≤ 1/2 :=
    one_div_le_one_div_of_le (by norm_num) ((diskRadius_cmp b w).1 h)
  have hc (h : facing b w ≤ 1/4) : (1/2 : ℝ) ≤ 1 / diskRadius b w :=
    one_div_le_one_div_of_le hd ((diskRadius_cmp b w).2 h)
  rw [chordSlope_eq]
  constructor <;> constructor
  · intro h
    by_contra! hlt
    linarith [hc hlt.le]
  · intro h
    linarith [ha h]
  · intro h
    by_contra! hlt
    linarith [ha hlt.le]
  · intro h
    linarith [hc h]

private theorem disk_eq (b : Bool) (w : Circle) {r : ℝ} (hr : 0 ≤ r) :
    ‖ray b w r‖ = 2 ↔ r = diskRadius b w := by
  refine ⟨?_, fun h ↦ h ▸ disk_edge b w⟩
  intro h
  cases b
  · simpa [ray, center, diskRadius, Real.norm_of_nonneg hr] using h
  · have hp : 0 < r + (w : ℂ).re + √((w : ℂ).re^2+3) := by
      linarith [(abs_lt.mp (root_bounds (w : ℂ).re)).1]
    have hh := disk_poly w r
    rw [h] at hh
    have hz : (r - diskRadius true w) * (r + (w : ℂ).re + √((w : ℂ).re^2+3)) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hp.ne')

private theorem chord_eq (b : Bool) (w : Circle) (r : ℝ) :
    (ray b w r).re = 1/2 ↔ r * chordSlope b w = 1 := by
  cases b <;> simp [chordSlope, ray, center] <;> constructor <;> intro h <;> linarith

private theorem radius_times_slope (b : Bool) (w : Circle) : outerRadius b w * slope b w = 1 :=
  div_mul_cancel₀ _ (slope_pos b w).ne'

private theorem radius_disk_eq (b : Bool) (w : Circle) :
    outerRadius b w = diskRadius b w ↔ chordSlope b w ≤ 1 / diskRadius b w := by
  have hd := diskRadius_pos b w
  constructor
  · intro h
    have hh := radius_times_slope b w
    rw [h] at hh
    apply (le_div_iff₀ hd).mpr
    rw [mul_comm, ← hh]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hd.le
  · intro h
    rw [outerRadius, slope, max_eq_left h]
    simp

/-- Exactly the `facing ≤ 1/4` angular arc of the outer annulus circle is on the physical radius-two rim. -/
theorem halfAnnulus_on_rim (b : Bool) (w : Circle) :
    ‖(halfAnnulus b (w, 1)).val.val‖ = 2 ↔ facing b w ≤ 1/4 := by
  rw [halfAnnulus_outer, disk_eq b w (by linarith [half_radius b w]), radius_disk_eq, (slope_order b w).2]

/-- The complementary angular arc, including the two common endpoints, is the separating chord. -/
theorem halfAnnulus_on_chord (b : Bool) (w : Circle) :
    (halfAnnulus b (w, 1)).val.val.re = 1/2 ↔ 1/4 ≤ facing b w := by
  rw [halfAnnulus_outer, chord_eq, ← (slope_order b w).1]
  have hr : 0 < outerRadius b w := by linarith [half_radius b w]
  constructor
  · intro h
    have he := radius_times_slope b w
    rw [← h] at he
    have hs := mul_left_cancel₀ hr.ne' he
    exact (le_max_left (1/diskRadius b w) (chordSlope b w)).trans_eq hs
  · intro h
    have he := radius_times_slope b w
    rwa [slope, max_eq_right h] at he

/-- The polar interpolation hits the inner radius precisely on the zero boundary of the annulus. -/
theorem halfAnnulus_on_inner (b : Bool) (w : Circle) (u : I) :
    ‖(halfAnnulus b (w, u)).val.val - center b‖ = 1/4 ↔ u = 0 := by
  change ‖ray b w (radiusAt b w u) - center b‖ = 1/4 ↔ _
  rw [dist_ray b w (by linarith [(radiusAt_bounds b w u).1])]
  have h : 0 < outerRadius b w - 1/4 := by linarith [half_radius b w]
  unfold radiusAt
  constructor
  · intro he
    apply Subtype.ext
    apply (mul_eq_zero.mp (show u.val * (outerRadius b w - 1/4) = 0 by linarith)).resolve_right h.ne'
  · rintro rfl
    simp

private theorem radiusAt_lt (b : Bool) (w : Circle) {u : I} (hu : u ≠ 1) :
    radiusAt b w u < outerRadius b w := by
  have ht : u.val < 1 := lt_of_le_of_ne u.property.2 (fun h ↦ hu (Subtype.ext h))
  unfold radiusAt
  nlinarith [mul_pos (sub_pos.mpr ht) (show 0 < outerRadius b w - 1/4 by linarith [half_radius b w])]

/-- At every intermediate annulus radius the point lies strictly inside the outer disk and off the chord. -/
theorem halfAnnulus_before_outer (b : Bool) (w : Circle) {u : I} (hu : u ≠ 1) :
    ‖(halfAnnulus b (w, u)).val.val‖ < 2 ∧ (halfAnnulus b (w, u)).val.val.re ≠ 1/2 := by
  let r := radiusAt b w u
  have hr : 0 ≤ r := by dsimp [r]; linarith [(radiusAt_bounds b w u).1]
  have hlt : r < outerRadius b w := radiusAt_lt b w hu
  have hh := (radius_iff b w (by linarith [half_radius b w] : 0 ≤ outerRadius b w)).1 le_rfl
  change ‖ray b w r‖ < 2 ∧ (ray b w r).re ≠ 1/2
  constructor
  · apply lt_of_le_of_ne ((disk_mem b w hr).2 (hlt.le.trans ((disk_mem b w (by linarith [half_radius b w])).1 hh.1)))
    intro h
    linarith [(disk_eq b w hr).1 h, (disk_mem b w (by linarith [half_radius b w])).1 hh.1]
  · intro h
    have hc := (chord_eq b w r).1 h
    have hp : 0 < chordSlope b w := by
      by_contra! hle
      linarith [mul_nonpos_of_nonneg_of_nonpos hr hle]
    have hn := mul_lt_mul_of_pos_right hlt hp
    linarith [(ray_half b w _).1 hh.2]

open DrilledTube
variable (p : ℕ) (hp : Odd p)

/-- The closed polar annulus placed in the specified actual end of the compact satellite boundary. -/
def endAnnulus (b : Bool) (t : I) (ht : t = 0 ∨ t = 1) : C(Circle × I, boundaryFaces p hp) :=
  (endPantsOnBoundary p hp t ht).comp ((ContinuousMap.subtypeVal _).comp (halfAnnulus b).toContinuousMap)

/-- Each polar annulus embeds as a closed subset of the actual drilled boundary. -/
theorem endAnnulus_closed (b : Bool) (t : I) (ht : t = 0 ∨ t = 1) :
    IsClosedEmbedding (endAnnulus p hp b t ht) := by
  apply (endAnnulus p hp b t ht).continuous.isClosedEmbedding
  intro u v h
  have he := (physicalBar p hp).injective (congrArg Subtype.val h)
  have hz := congrArg Prod.fst ((fromPants_closed p hp).injective he)
  exact (halfAnnulus b).injective (Subtype.ext hz)

/-- The end annulus covers precisely its marked closed half in the physical boundary. -/
theorem endAnnulus_range (b : Bool) (t : I) (ht : t = 0 ∨ t = 1) :
    range (endAnnulus p hp b t ht) = endPantsOnBoundary p hp t ht '' halfPants b := by
  ext q
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨_, (halfAnnulus b u).property, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨u, hu⟩ := (halfAnnulus b).surjective ⟨z, hz⟩
    exact ⟨u, congrArg (fun q : halfPants b ↦ endPantsOnBoundary p hp t ht q.val) hu⟩

/-- On the zero strand the inner annulus traverses the actual originally based meridian. -/
theorem endAnnulus_zero_meridian (t : I) (ht : t = 0 ∨ t = 1) (u : I) :
    endAnnulus p hp false t ht (Circle.exp (-Real.arccos (1/6)+2*Real.pi*u), 0) =
      endPantsOnBoundary p hp t ht (zeroCuffLoop u) := by
  apply congrArg (endPantsOnBoundary p hp t ht)
  apply Subtype.ext
  change (halfAnnulus false (Circle.exp (-Real.arccos (1/6)+2*Real.pi*u), 0)).val.val = _
  rw [halfAnnulus_inner, zeroCuffLoop_angle]
  simp [center]

/-- On the one strand the inner annulus traverses the actual positive meridian with its marked phase. -/
theorem endAnnulus_one_meridian (t : I) (ht : t = 0 ∨ t = 1) (u : I) :
    endAnnulus p hp true t ht (Circle.expLoop u, 0) =
      endPantsOnBoundary p hp t ht (oneCuffLoop u) := by
  apply congrArg (endPantsOnBoundary p hp t ht)
  exact Subtype.ext ((halfAnnulus_inner true _).trans (oneCuffLoop_apply u).symm)

end EndPantsAnnuli
end ExoticS4.KnotBar.Satellite.MarkedSatellite
