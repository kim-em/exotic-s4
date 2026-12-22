import ExoticS4.Paper.Manifold.FourPlatCrossingLocalMeridians

/-!
# Continuous families of meridian circles in the crossing band

The meridian circles on both sides of the crossing disk use the same height
parameter and vary their radii with the separation of the punctures of the
same sign (X, lines 947–955 and 1034–1039).
-/

open TauCeti Set Metric Complex Topology
open OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen unitInterval

noncomputable section

namespace ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap

/-- Given a point on a strand in the physical slice, its imaginary coordinate is zero
(X, lines 947–955). -/
theorem strandSlice_im_zero (h : Height) {w : ℂ} (hw : w ∈ strandSlice h.val) :
    w.im = 0 := by
  rw [strandSlice_eq h] at hw
  rcases hw with he | he | he | he <;> rw [he] <;> simp

namespace MeridianFamily

/-- The height and the fraction in `(0, 1]` of half the separation of adjacent
same-sign punctures
(X, lines 947–955 and 1034–1039). -/
abbrev Params := Height × Ioc (0 : ℝ) 1

/-- The physical circle radius at the given height and radius fraction
(X, lines 947–955 and 1034–1039). -/
def radius (p : Params) : ℝ := p.2.val * (outer p.1 - inner p.1) / 2

private theorem radius_pos (p : Params) : 0 < radius p :=
  half_pos (mul_pos p.2.property.1 (sub_pos.mpr (inner_outer_bounds p.1).2.1))

/-- The circle radius is at most half the separation of adjacent same-sign punctures
(X, lines 947–955 and 1034–1039). -/
theorem radius_le (p : Params) : radius p ≤ (outer p.1 - inner p.1) / 2 := by
  unfold radius
  have := mul_le_mul_of_nonneg_right p.2.property.2
    (sub_nonneg.mpr (inner_outer_bounds p.1).2.1.le)
  linarith

/-- The physical circle radius varies continuously with the parameters
(X, lines 947–955 and 1034–1039). -/
theorem continuous_radius : Continuous radius := by
  unfold radius
  exact (((continuous_subtypeVal.comp continuous_snd).mul
    ((continuous_outer.comp continuous_fst).sub
      (continuous_inner.comp continuous_fst))).div_const _)

/-- Each physical puncture varies continuously with height
(X, lines 947–955 and 1034–1039). -/
theorem continuous_puncture (i : Fin 4) : Continuous (fun h => slicePuncture h i) := by
  fin_cases i
  · exact Complex.continuous_ofReal.comp continuous_outer.neg
  · exact Complex.continuous_ofReal.comp continuous_inner.neg
  · exact Complex.continuous_ofReal.comp continuous_inner
  · exact Complex.continuous_ofReal.comp continuous_outer

/-- The distance between real points viewed in the physical complex coordinate
(X, lines 947–955 and 1034–1039). -/
theorem real_dist (a b : ℝ) : dist (a : ℂ) (b : ℂ) = |a - b| := by
  rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

private theorem radius_lt_puncture_dist (p : Params) (i j : Fin 4)
    (hne : j ≠ i) : radius p < dist (slicePuncture p.1 j) (slicePuncture p.1 i) := by
  have hr := radius_le p
  obtain ⟨ha, hb, hc, hd⟩ := strand_windows p.1
  unfold slicePuncture
  rw [real_dist]
  fin_cases i <;> fin_cases j <;> try contradiction
  all_goals
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.reduceFinMk, Matrix.cons_val, gt_iff_lt]
    first | apply lt_abs.mpr; left; linarith | apply lt_abs.mpr; right; linarith

/-- The positively oriented physical circle at the given height and radius fraction
(X, lines 947–955 and 1034–1039). -/
def circleCoord (p : Params) (i : Fin 4) (z : Circle) : ℂ :=
  slicePuncture p.1 i + (radius p : ℂ) * (z : ℂ)

/-- The distance from the meridian circle to its center is the chosen radius
(X, lines 947–955 and 1034–1039). -/
theorem circle_dist (p : Params) (i : Fin 4) (z : Circle) :
    dist (circleCoord p i z) (slicePuncture p.1 i) = radius p := by
  simp [circleCoord, dist_eq_norm, Real.norm_of_nonneg (radius_pos p).le]

/-- The physical meridian circle avoids the four strand punctures
(X, lines 947–955 and 1034–1039). -/
theorem circleCoord_not_mem_strandSlice (p : Params) (i : Fin 4) (z : Circle) :
    circleCoord p i z ∉ strandSlice p.1.val := by
  intro hm
  have h : ∃ j, circleCoord p i z = slicePuncture p.1 j := by
    rw [strandSlice_eq] at hm
    rcases hm with he | he | he | he
    · exact ⟨0, he⟩
    · exact ⟨1, he⟩
    · exact ⟨2, he⟩
    · exact ⟨3, he⟩
  obtain ⟨j, hj⟩ := h
  have hd := circle_dist p i z
  rw [hj] at hd
  by_cases he : j = i
  · subst j
    rw [dist_self] at hd
    exact (radius_pos p).ne hd
  · exact (radius_lt_puncture_dist p i j he).ne hd.symm

private theorem ball_radius_le {h : Height} {i : Fin 4}
    (B : StrandMeridianBall h i) : B.radius ≤ outer h - inner h := by
  have hio := (inner_outer_bounds h).2.1
  by_contra! hlt
  fin_cases i
  · have hm : slicePuncture h 1 ∈ ball (slicePuncture h 0) B.radius := by
      change dist ((-inner h : ℝ) : ℂ) ((-outer h : ℝ) : ℂ) < _
      rw [real_dist, abs_of_nonneg (by linarith)]
      linarith
    have := congrArg Complex.re (B.only_puncture _ hm (slicePuncture_mem h 1))
    simp [slicePuncture] at this
    linarith
  · have hm : slicePuncture h 0 ∈ ball (slicePuncture h 1) B.radius := by
      change dist ((-outer h : ℝ) : ℂ) ((-inner h : ℝ) : ℂ) < _
      rw [real_dist, abs_of_nonpos (by linarith)]
      linarith
    have := congrArg Complex.re (B.only_puncture _ hm (slicePuncture_mem h 0))
    simp [slicePuncture] at this
    linarith
  · have hm : slicePuncture h 3 ∈ ball (slicePuncture h 2) B.radius := by
      change dist ((outer h : ℝ) : ℂ) ((inner h : ℝ) : ℂ) < _
      rw [real_dist, abs_of_nonneg (by linarith)]
      linarith
    have := congrArg Complex.re (B.only_puncture _ hm (slicePuncture_mem h 3))
    simp [slicePuncture] at this
    linarith
  · have hm : slicePuncture h 2 ∈ ball (slicePuncture h 3) B.radius := by
      change dist ((inner h : ℝ) : ℂ) ((outer h : ℝ) : ℂ) < _
      rw [real_dist, abs_of_nonpos (by linarith)]
      linarith
    have := congrArg Complex.re (B.only_puncture _ hm (slicePuncture_mem h 2))
    simp [slicePuncture] at this
    linarith

/-- The height and radius fraction for a given physical meridian ball
(X, lines 947–955 and 1034–1039). -/
def ballParams {h : Height} {i : Fin 4} (B : StrandMeridianBall h i) :
    Params := (h, ⟨B.radius / (outer h - inner h),
      div_pos B.radius_pos (sub_pos.mpr (inner_outer_bounds h).2.1),
      (div_le_one (sub_pos.mpr (inner_outer_bounds h).2.1)).mpr (ball_radius_le B)⟩)

/-- Given a physical meridian ball, its circle has half the ball radius
(X, lines 947–955 and 1034–1039). -/
theorem radius_ballParams {h : Height} {i : Fin 4}
    (B : StrandMeridianBall h i) : radius (ballParams B) = B.radius / 2 := by
  exact congrArg (· / 2) (div_mul_cancel₀ _ (sub_ne_zero.mpr (inner_outer_bounds h).2.1.ne'))

/-- The loop obtained by adjoining a given access path and its reverse to a loop
(X, lines 947–955 and 1034–1039). -/
def basedPath {X : Type*} [TopologicalSpace X] {x y : X} (a : Path x y)
    (c : Path y y) : Path x x := a.trans (c.trans a.symm)

private instance : PathConnectedSpace Params := by
  let : PathConnectedSpace Height := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Ioo (𝕜 := ℝ) _ _).isPathConnected ⟨0, by norm_num⟩)
  let : PathConnectedSpace (Ioc (0 : ℝ) 1) := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Ioc (𝕜 := ℝ) _ _).isPathConnected ⟨1, by norm_num⟩)
  infer_instance

private instance : LocallyCompactSpace Params := by
  let : LocallyCompactSpace Height := isOpen_Ioo.locallyCompactSpace
  let : LocallyCompactSpace (Ioc (0 : ℝ) 1) := isLocallyClosed_Ioc.locallyCompactSpace
  infer_instance

/-- Given a continuous family of loops with a fixed basepoint, evaluation at any
two height and radius parameters gives based homotopic loops
(X, lines 947–955 and 1034–1039). -/
theorem eval_homotopic {Y : Type*} [TopologicalSpace Y] {y : Y}
    (γ : Path (ContinuousMap.const Params y) (ContinuousMap.const Params y)) (p q : Params) :
    (γ.map (continuous_eval_const p)).Homotopic (γ.map (continuous_eval_const q)) := by
  let d := PathConnectedSpace.somePath p q
  refine ⟨{ toFun := fun x => γ x.2 (d x.1)
            continuous_toFun := continuous_eval.comp
              ((γ.continuous.comp continuous_snd).prodMk (d.continuous.comp continuous_fst))
            map_zero_left := fun t => congrArg (γ t) d.source
            map_one_left := fun t => congrArg (γ t) d.target
            prop' := ?_ }⟩
  intro t u hu
  rcases hu with hu | hu <;> subst u
  · change γ 0 (d t) = γ 0 p
    rw [γ.source]
    rfl
  · change γ 1 (d t) = γ 1 p
    rw [γ.target]
    rfl

end MeridianFamily

end ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap
