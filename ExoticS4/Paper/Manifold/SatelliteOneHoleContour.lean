import ExoticS4.Paper.Manifold.SatelliteSelfCuffs

/-!
# The oriented one-hole contour in the end pants

Cut the disk of radius two along the chord with real coordinate `1/2`. Rays from the
hole at one meet the outer circle on one range of directions and the chord on the other.
Their first exits give a positive contour based at the marked outer point two. Radial
contraction to the inner strand follows the access path of X l.864–873.
-/

open Set Topology
open scoped unitInterval

noncomputable section
namespace ExoticS4.KnotBar.Satellite.MarkedSatellite
namespace OneHoleContour

private def diskExit (a : ℝ) := √(a ^ 2 + 3) - a

/-- The first exit radius from the right half of the closed outer disk, measured from one
along a unit direction of real part `a`. -/
def radius (a : ℝ) := if -(1 / 4) ≤ a then diskExit a else 1 / (-2 * a)

private theorem diskExit_spec (a : ℝ) :
    0 < diskExit a ∧ diskExit a ^ 2 + 2 * a * diskExit a = 3 := by
  have hs := Real.sq_sqrt (by positivity : 0 ≤ a ^ 2 + 3)
  have hn := Real.sqrt_nonneg (a ^ 2 + 3)
  constructor <;> unfold diskExit <;> nlinarith

@[fun_prop] private theorem radius_continuous : Continuous radius := by
  unfold radius
  apply continuous_if_le (f := fun _ : ℝ ↦ -(1 / 4)) (g := fun a : ℝ ↦ a)
    continuous_const continuous_id
  · unfold diskExit
    fun_prop
  · apply continuousOn_const.div (show ContinuousOn (fun a : ℝ ↦ -2 * a) _ from
      (continuous_const.mul continuous_id).continuousOn)
    intro a ha
    change a ≤ -(1 / 4) at ha
    linarith
  · intro a ha
    change -(1 / 4) = a at ha
    subst a
    norm_num [diskExit]

private theorem diskExit_bounds {a : ℝ} (ha : -(1 / 4) ≤ a) (h₁ : a ≤ 1) :
    1 ≤ diskExit a ∧ diskExit a ≤ 2 := by
  have hs := diskExit_spec a
  constructor
  · by_contra! h
    nlinarith only [hs.2, mul_le_mul_of_nonneg_right h₁ hs.1.le,
      mul_pos (sub_pos.mpr h) (by linarith [hs.1] : 0 < diskExit a + 3)]
  · by_contra! h
    nlinarith only [hs.2, mul_le_mul_of_nonneg_right ha hs.1.le,
      mul_pos (sub_pos.mpr h) (by linarith [hs.1] : 0 < diskExit a + 3 / 2)]

private theorem radius_bounds {a : ℝ} (ha : |a| ≤ 1) : 1 / 2 ≤ radius a ∧ radius a ≤ 2 := by
  unfold radius
  split_ifs with h
  · have hb := diskExit_bounds h (abs_le.mp ha).2
    exact ⟨le_trans (by norm_num) hb.1, hb.2⟩
  · have hd : 0 < -2 * a := by linarith
    constructor
    · apply (le_div_iff₀ hd).mpr; linarith [(abs_le.mp ha).1]
    · apply (div_le_iff₀ hd).mpr; linarith

private theorem radius_chord {a : ℝ} (h : a ≤ -(1 / 4)) : 1 + radius a * a = 1 / 2 := by
  rcases h.lt_or_eq with h | rfl
  · rw [radius, ite_eq_right h.not_ge]
    field_simp [show a ≠ 0 by linarith]
    ring
  · norm_num [radius, diskExit]

private theorem radius_circle {a : ℝ} (h : -(1 / 4) ≤ a) :
    (radius a) ^ 2 + 2 * a * radius a = 3 := by
  simpa only [radius, ite_eq_left h] using (diskExit_spec a).2

private def point (w : Circle) (u : ℝ) : ℂ := 1 + (u : ℂ) * (w : ℂ)

private theorem point_re (w : Circle) (u : ℝ) : (point w u).re = 1 + u * (w : ℂ).re := by
  simp [point, Complex.mul_re]

private theorem point_norm_sq (w : Circle) (u : ℝ) :
    ‖point w u‖ ^ 2 = 1 + 2 * (w : ℂ).re * u + u ^ 2 := by
  rw [Complex.sq_norm, point, Complex.normSq_add]
  simp [Complex.normSq_eq_norm_sq, Complex.mul_re]
  ring

private theorem direction_bound (w : Circle) : |(w : ℂ).re| ≤ 1 := by
  simpa using Complex.abs_re_le_norm (w : ℂ)

private theorem exit_bounds (w : Circle) :
    1 / 2 ≤ (point w (radius (w : ℂ).re)).re ∧ ‖point w (radius (w : ℂ).re)‖ ≤ 2 := by
  let a := (w : ℂ).re
  have hr := radius_bounds (direction_bound w)
  have hn := point_norm_sq w (radius a)
  have hr₂ := mul_nonneg (sub_nonneg.mpr hr.2) (by linarith [hr.1] : 0 ≤ 2 + radius a)
  rw [point_re]
  rcases le_total (-(1 / 4)) a with ha | ha
  · have he := radius_circle ha
    constructor
    · nlinarith only [he, hr₂]
    · nlinarith only [hn, he, norm_nonneg (point w (radius a))]
  · have he := radius_chord ha
    exact ⟨he.ge, by nlinarith only [hn, he, hr₂, norm_nonneg (point w (radius a))]⟩

private theorem ray_mem (w : Circle) (u : ℝ) (hu : 1 / 4 ≤ u) (hr : u ≤ radius (w : ℂ).re) :
    point w u ∈ StandardMarking.compactPants := by
  let a := (w : ℂ).re
  let r := radius a
  have hp := exit_bounds w
  have h₀ : 0 ≤ u := by linarith
  have h₁ : 1 / 2 ≤ (point w u).re := by
    rw [point_re] at hp ⊢
    rcases le_total 0 a with ha | ha
    · linarith [mul_nonneg h₀ ha]
    · linarith [mul_le_mul_of_nonpos_right hr ha]
  refine ⟨by linarith [(le_abs_self _).trans (Complex.abs_re_le_norm (point w u))],
    ?_, ?_⟩
  · simpa [point, abs_of_nonneg h₀] using hu
  · have hnorm := point_norm_sq w u
    have hexit := point_norm_sq w r
    by_contra! h
    have hpos : 0 < 2 * a + u := by
      by_contra! ha
      nlinarith only [hnorm, mul_nonpos_of_nonneg_of_nonpos h₀ ha,
        mul_pos (sub_pos.mpr h) (by linarith : 0 < ‖point w u‖ + 2)]
    nlinarith only [hnorm, hexit, mul_nonneg (sub_nonneg.mpr hr) (add_nonneg hpos.le (h₀.trans hr)),
      mul_nonneg (sub_nonneg.mpr hp.2) (by linarith [norm_nonneg (point w r)] : 0 ≤ 2 + ‖point w r‖),
      mul_pos (sub_pos.mpr h) (by linarith : 0 < ‖point w u‖ + 2)]

/-- The contour follows the boundary of the one-hole side, in positive polar angle about one. -/
def contour : C(Circle, Pants) :=
  ⟨fun w ↦ ⟨point w (radius (w : ℂ).re), ray_mem w _ (by linarith [(radius_bounds (direction_bound w)).1]) le_rfl⟩,
    Continuous.subtype_mk (by unfold point; fun_prop (disch := exact radius_continuous)) _⟩

/-- The rightward rays hit the outer cuff before the chord. -/
theorem contour_outer {w : Circle} (hw : -(1 / 4) ≤ (w : ℂ).re) : ‖(contour w : ℂ)‖ = 2 := by
  change ‖point w (radius (w : ℂ).re)‖ = 2
  nlinarith only [point_norm_sq w (radius (w : ℂ).re), radius_circle hw,
    norm_nonneg (point w (radius (w : ℂ).re))]

/-- The leftward rays hit the chord before the outer cuff. -/
theorem contour_chord {w : Circle} (hw : (w : ℂ).re ≤ -(1 / 4)) : (contour w : ℂ).re = 1 / 2 :=
  (point_re _ _).trans (radius_chord hw)

private theorem point_distance (w : Circle) {u : ℝ} (hu : 0 ≤ u) :
    ‖point w u - 1‖ = u := by simp [point, abs_of_nonneg hu]

/-- Every direction gives a distinct point on the chord-and-rim contour. -/
theorem contour_closed : IsClosedEmbedding contour := by
  refine contour.continuous.isClosedEmbedding fun w v h ↦ ?_
  let r (a : Circle) := radius (a : ℂ).re
  have pos (a : Circle) : 0 < r a := lt_of_lt_of_le (by norm_num) (radius_bounds (direction_bound a)).1
  have hpt : point w (r w) = point v (r v) := congrArg Subtype.val h
  have hr : r w = r v :=
    (point_distance w (pos w).le).symm.trans <| (congrArg (fun z ↦ ‖z - 1‖) hpt).trans
      (point_distance v (pos v).le)
  rw [hr] at hpt
  exact Subtype.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (pos v).ne')
    (add_left_cancel hpt))

private theorem before_exit (w : Circle) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v)
    (hv : 1 / 2 ≤ (point w v).re) (hn : ‖point w v‖ ≤ 2) :
    1 / 2 < (point w u).re ∧ ‖point w u‖ < 2 := by
  let a := (w : ℂ).re
  constructor
  · rw [point_re] at hv ⊢
    rcases lt_or_ge a 0 with ha | ha
    · linarith [mul_lt_mul_of_neg_right huv ha]
    · linarith [mul_nonneg hu ha]
  · by_contra! h
    have hsq : 4 ≤ ‖point w u‖ ^ 2 := by nlinarith only [h, sq_nonneg (‖point w u‖ - 2)]
    have hsq' : ‖point w v‖ ^ 2 ≤ 4 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hn)
        (by linarith [norm_nonneg (point w v)] : 0 ≤ 2 + ‖point w v‖)]
    have hpos : 0 < 2 * a + u := by
      by_contra! ha
      nlinarith only [point_norm_sq w u, hsq, mul_nonpos_of_nonneg_of_nonpos hu ha]
    nlinarith only [point_norm_sq w u, point_norm_sq w v, hsq, hsq',
      mul_pos (sub_pos.mpr huv) (add_pos hpos (hu.trans_lt huv))]

/-- The contour covers the full chord and the part of the outer cuff on the one-hole side. -/
theorem contour_range : range contour =
    {z : Pants | 1 / 2 ≤ (z : ℂ).re ∧ ((z : ℂ).re = 1 / 2 ∨ ‖(z : ℂ)‖ = 2)} := by
  ext z
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨(exit_bounds w).1, (le_total (w : ℂ).re (-(1 / 4))).imp contour_chord contour_outer⟩
  · rintro ⟨hz, hedge⟩
    let u := ‖(z : ℂ) - 1‖
    have hu : 0 < u := lt_of_lt_of_le (by norm_num) z.property.2.1
    let w : Circle := ⟨((z : ℂ) - 1) / (u : ℂ), mem_sphere_zero_iff_norm.mpr (by
      simp [u, hu.ne'])⟩
    have hpt : point w u = (z : ℂ) := by
      change 1 + (u : ℂ) * (((z : ℂ) - 1) / (u : ℂ)) = _
      field_simp [Complex.ofReal_ne_zero.mpr hu.ne']
      ring
    let r := radius (w : ℂ).re
    have hr : 0 ≤ r := le_trans (by norm_num) (radius_bounds (direction_bound w)).1
    have eq : u = r := by
      rcases lt_trichotomy u r with h | he | h
      · have hb := before_exit w hu.le h (exit_bounds w).1 (exit_bounds w).2
        rw [hpt] at hb
        exact (hedge.elim hb.1.ne' hb.2.ne).elim
      · exact he
      · have hb := before_exit w hr h (hpt ▸ hz) (hpt ▸ z.property.2.2)
        rcases le_total (w : ℂ).re (-(1 / 4)) with ha | ha
        · exact (hb.1.ne' (contour_chord ha)).elim
        · exact (hb.2.ne (contour_outer ha)).elim
    exact ⟨w, Subtype.ext (show point w r = z.val from eq ▸ hpt)⟩

private theorem radius_one : radius 1 = 1 := by norm_num [radius, diskExit]

private def sweepRadius (w : Circle) (s : I) :=
  ((1 - s.val) * radius (w : ℂ).re + s.val) / (1 + 3 * s.val)

private theorem sweepRadius_bounds (w : Circle) (s : I) :
    1 / 4 ≤ sweepRadius w s ∧ sweepRadius w s ≤ radius (w : ℂ).re := by
  have hr := (radius_bounds (direction_bound w)).1
  have hd : 0 < 1 + 3 * s.val := by linarith [s.property.1]
  constructor
  · apply (le_div_iff₀ hd).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr s.property.2)
      (by linarith : 0 ≤ radius (w : ℂ).re - 1 / 4)]
  · apply (div_le_iff₀ hd).mpr
    nlinarith only [mul_nonneg s.property.1 (by linarith : 0 ≤ 4 * radius (w : ℂ).re - 1)]

private def sweep : C(Circle × I, Pants) :=
  ⟨fun q ↦ ⟨point q.1 (sweepRadius q.1 q.2), ray_mem _ _ (sweepRadius_bounds _ _).1
      (sweepRadius_bounds _ _).2⟩, Continuous.subtype_mk (by
    unfold point sweepRadius
    fun_prop (disch := first | exact radius_continuous | intro q; linarith [q.2.property.1])) _⟩

private theorem base_eq : outerCuff 1 = contour 1 := by
  apply Subtype.ext
  change 2 * ((1 : Circle) : ℂ) = point 1 (radius ((1 : Circle) : ℂ).re)
  norm_num [point, radius_one]

/-- The positively oriented loop on the right-hand contour, based at the marked outer cuff. -/
def loop : Path (outerCuff 1) (outerCuff 1) :=
  (Circle.expLoop.map contour.continuous).cast base_eq base_eq

private theorem sweep_start (w : Circle) : sweep (w, 0) = contour w := by
  apply Subtype.ext
  change point w (sweepRadius w 0) = _
  simp [sweepRadius]
  rfl

private theorem sweep_end (t : I) : sweep (Circle.expLoop t, 1) = oneCuffLoop t := by
  apply Subtype.ext
  rw [oneCuffLoop_apply]
  change point _ (sweepRadius _ 1) = _
  simp [sweepRadius, point]
  ring

private theorem sweep_access (s : I) : sweep (1, s) = oneCuffAccess s := by
  apply Subtype.ext
  rw [oneCuffAccess_apply]
  change point _ (sweepRadius 1 s) = _
  simp [point, sweepRadius, radius_one]

/-- Contracting radially carries the contour once around the actual positive one-strand
meridian and traces its specified access path at the basepoint. -/
theorem loop_class : pathClass loop = innerMeridianOne := by
  refine (conjPath_eq_of_homotopic (homotopic_of_square
    (sweep.comp (Circle.expLoop.toContinuousMap.prodMap (ContinuousMap.id I)))
    loop oneCuffAccess oneCuffAccess oneCuffLoop ?_ ?_ ?_ ?_)).symm.trans oneCuff_based
  · exact fun t ↦ (sweep_start _).symm
  · intro s
    change oneCuffAccess s = sweep (Circle.expLoop 1, s)
    rw [Circle.expLoop.target, sweep_access]
  · intro s
    change oneCuffAccess s = sweep (Circle.expLoop 0, s)
    rw [Circle.expLoop.source, sweep_access]
  · exact fun t ↦ (sweep_end t).symm

end OneHoleContour
end ExoticS4.KnotBar.Satellite.MarkedSatellite
