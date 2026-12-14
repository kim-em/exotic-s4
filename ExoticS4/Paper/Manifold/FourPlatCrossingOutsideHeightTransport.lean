import ExoticS4.Paper.Manifold.FourPlatCrossingOutsideAccess
import ExoticS4.Paper.Manifold.FourPlatCrossingZeroCircle

/-!
# Transport of the marked exterior strand meridians

The two positive strand punctures lie outside the closed crossing disk.
All paths and endpoint homotopies below take values in this actual exterior
(X, lines 947–955 and 1034–1039).
-/

open TauCeti Set Metric Complex Topology
open OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen unitInterval

noncomputable section

namespace ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap

/-- The strict exterior in the original punctured zero plane (X, lines 947–955). -/
abbrev OutsideZeroSlice := {z : ZeroSlice // 1 < ‖z.val + 1‖}

/-- The outside marking in the strict exterior of the punctured zero plane (X, lines 947–955). -/
def outsideZeroMark : OutsideZeroSlice :=
  ⟨overlapProjectionZero outsideCrossingMark, by
    simpa only [Path.source] using outsideZeroCircuit_outside 0⟩

private theorem outsideZeroMark_im : 0 < outsideZeroMark.val.val.im := by
  have he := outsideZeroCircuit_coordinates 0
  rw [outsideZeroCircuit.source, Circle.expLoop.source] at he
  change 0 < (overlapProjectionZero outsideCrossingMark).val.im
  rw [he]
  norm_num [crossingCirclePoint, Complex.mul_im]

private def liftHeight (a b : ℂ) (t : I) := Real.sqrt
  (t.val * (1 - t.val) * ((a.re - b.re) ^ 2 + (a.im - b.im) ^ 2))

/-- The upward displacement compensates for the loss of squared norm under
linear interpolation. It vanishes when the points coincide or the parameter is an endpoint. -/
private def upperArc (a b : ℂ) (t : I) : ℂ :=
  ⟨(1 - t.val) * a.re + t.val * b.re, (1 - t.val) * a.im + t.val * b.im + liftHeight a b t⟩

private theorem upperArc_zero (a b : ℂ) : upperArc a b 0 = a := by
  apply Complex.ext <;> simp [upperArc, liftHeight]
private theorem upperArc_one (a b : ℂ) : upperArc a b 1 = b := by
  apply Complex.ext <;> simp [upperArc, liftHeight]
private theorem upperArc_self (a : ℂ) (t : I) : upperArc a a t = a := by
  apply Complex.ext <;> simp [upperArc, liftHeight] <;> ring

private theorem liftHeight_pos {a b : ℂ} (hab : a ≠ b) {t : I} (ht : t ≠ 0) (ht' : t ≠ 1) :
    0 < liftHeight a b t := by
  have hs : 0 < t.val := lt_of_le_of_ne t.property.1 (fun e => ht (Subtype.ext e.symm))
  have hs' : t.val < 1 := lt_of_le_of_ne t.property.2 (fun e => ht' (Subtype.ext e))
  apply Real.sqrt_pos.mpr
  apply mul_pos (mul_pos hs (sub_pos.mpr hs'))
  by_contra! h
  have ha : a.re = b.re := by nlinarith [sq_nonneg (a.im - b.im), sq_nonneg (a.re - b.re)]
  have hb : a.im = b.im := by nlinarith [sq_nonneg (a.re - b.re), sq_nonneg (a.im - b.im)]
  exact hab (Complex.ext ha hb)

private theorem upperArc_im {a b : ℂ} (ha : 0 ≤ a.im) (hb : 0 ≤ b.im) (t : I) :
    0 ≤ (upperArc a b t).im :=
  add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2) ha)
    (mul_nonneg t.property.1 hb)) (Real.sqrt_nonneg _)

private theorem outside_sq (z : ℂ) : (1 < ‖z + 1‖) ↔ 1 < (z.re + 1) ^ 2 + z.im ^ 2 := by
  have he : ‖z + 1‖ ^ 2 = (z.re + 1) ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  rw [← he]
  constructor <;> intro H <;> nlinarith [norm_nonneg (z + 1), sq_nonneg (‖z + 1‖ - 1)]

private theorem upperArc_outside {a b : ℂ} (ha : 1 < ‖a + 1‖) (hb : 1 < ‖b + 1‖)
    (hia : 0 ≤ a.im) (hib : 0 ≤ b.im) (t : I) : 1 < ‖upperArc a b t + 1‖ := by
  rw [outside_sq] at ha hb ⊢
  let L := liftHeight a b t
  have hL : 0 ≤ L := Real.sqrt_nonneg _
  have hs := t.property.1
  have ht := sub_nonneg.mpr t.property.2
  have hsq : L ^ 2 = t.val * (1 - t.val) * ((a.re - b.re) ^ 2 + (a.im - b.im) ^ 2) :=
    Real.sq_sqrt (mul_nonneg (mul_nonneg hs ht) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
  have hblend :
      1 < (1 - t.val) * ((a.re + 1) ^ 2 + a.im ^ 2) + t.val * ((b.re + 1) ^ 2 + b.im ^ 2) := by
    exact (convex_Ioi (𝕜 := ℝ) (1 : ℝ)) ha hb ht hs (sub_add_cancel _ _)
  have hc := mul_nonneg (add_nonneg (mul_nonneg ht hia) (mul_nonneg hs hib)) hL
  change 1 < ((1 - t.val) * a.re + t.val * b.re + 1) ^ 2 +
    ((1 - t.val) * a.im + t.val * b.im + L) ^ 2
  nlinarith only [hsq, hc, hblend]

private theorem upperArc_avoids {S : Set ℂ} (hS : ∀ z ∈ S, z.im = 0)
    {a b : ℂ} (ha : a ∉ S) (hb : b ∉ S) (hia : 0 ≤ a.im) (hib : 0 ≤ b.im) (t : I) :
    upperArc a b t ∉ S := by
  by_cases hab : a = b
  · simpa only [hab, upperArc_self] using hb
  by_cases h₀ : t = 0
  · simpa only [h₀, upperArc_zero] using ha
  by_cases h₁ : t = 1
  · simpa only [h₁, upperArc_one] using hb
  have hpos : 0 < (upperArc a b t).im := add_pos_of_nonneg_of_pos
    (add_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2) hia) (mul_nonneg t.property.1 hib))
    (liftHeight_pos hab h₀ h₁)
  exact fun H => hpos.ne' (hS _ H)

private theorem continuous_upperArc {X : Type*} [TopologicalSpace X] {a b : X → ℂ}
    {t : X → I} (ha : Continuous a) (hb : Continuous b) (ht : Continuous t) :
    Continuous (fun x => upperArc (a x) (b x) (t x)) := by
  refine Continuous.congr ?_ (fun x => Complex.re_add_im (upperArc (a x) (b x) (t x)))
  unfold upperArc liftHeight
  fun_prop

private theorem strand_real (h : Height) (w : ℂ) (hw : w ∈ strandSlice h.val) : w.im = 0 := by
  rw [strandSlice_eq h] at hw
  rcases hw with he | he | he | he <;> rw [he] <;> simp

private def hZero : Height := ⟨0, by norm_num⟩

private def upperPoint (a b : OutsideZeroSlice) (ha : 0 ≤ a.val.val.im)
    (hb : 0 ≤ b.val.val.im) (t : I) : OutsideZeroSlice :=
  ⟨⟨_, upperArc_avoids (strand_real hZero) a.val.property b.val.property ha hb t⟩,
    upperArc_outside a.property b.property ha hb t⟩

private theorem continuous_upperPoint {X : Type*} [TopologicalSpace X] {a b : X → OutsideZeroSlice}
    {t : X → I} (ha : Continuous a) (hb : Continuous b) (ht : Continuous t)
    (hia : ∀ x, 0 ≤ (a x).val.val.im) (hib : ∀ x, 0 ≤ (b x).val.val.im) :
    Continuous (fun x => upperPoint (a x) (b x) (hia x) (hib x) (t x)) :=
  ((continuous_upperArc ha.subtypeVal.subtypeVal
    hb.subtypeVal.subtypeVal ht).subtype_mk _).subtype_mk _

/-- Any two paths in the closed upper half of the punctured exterior with the
same endpoints are homotopic in that exterior, allowing real-axis contact
(X, lines 947–955 and 1034–1039). -/
theorem outsideUpperAccess_homotopic {x y : OutsideZeroSlice} (a b : Path x y)
    (ha : ∀ t, 0 ≤ (a t).val.val.im) (hb : ∀ t, 0 ≤ (b t).val.val.im) : a.Homotopic b := by
  refine ⟨{ toFun := fun u => upperPoint (a u.2) (b u.2) (ha _) (hb _) u.1
            continuous_toFun := continuous_upperPoint (a.continuous.comp continuous_snd)
              (b.continuous.comp continuous_snd) continuous_fst _ _
            map_zero_left := fun t => Subtype.ext (Subtype.ext (upperArc_zero _ _))
            map_one_left := fun t => Subtype.ext (Subtype.ext (upperArc_one _ _))
            prop' := ?_ }⟩
  intro t u hu
  rcases hu with hu | hu <;> subst u <;> apply Subtype.ext <;> apply Subtype.ext
  · change upperArc (a 0).val.val (b 0).val.val t = (a 0).val.val
    rw [a.source, b.source, upperArc_self]
  · change upperArc (a 1).val.val (b 1).val.val t = (a 1).val.val
    rw [a.target, b.target, upperArc_self]

private abbrev Params := Height × Ioc (0 : ℝ) 1

private def radius (p : Params) : ℝ := p.2.val * (outer p.1 - inner p.1) / 2

private theorem radius_pos (p : Params) : 0 < radius p :=
  half_pos (mul_pos p.2.property.1 (sub_pos.mpr (inner_outer_bounds p.1).2.1))

private theorem radius_le (p : Params) : radius p ≤ (outer p.1 - inner p.1) / 2 := by
  unfold radius
  have := mul_le_mul_of_nonneg_right p.2.property.2
    (sub_nonneg.mpr (inner_outer_bounds p.1).2.1.le)
  linarith

private theorem continuous_radius : Continuous radius := by
  unfold radius
  exact (((continuous_subtypeVal.comp continuous_snd).mul
    ((continuous_outer.comp continuous_fst).sub
      (continuous_inner.comp continuous_fst))).div_const _)

private theorem continuous_puncture (i : Fin 4) : Continuous (fun h => slicePuncture h i) := by
  fin_cases i
  · exact Complex.continuous_ofReal.comp continuous_outer.neg
  · exact Complex.continuous_ofReal.comp continuous_inner.neg
  · exact Complex.continuous_ofReal.comp continuous_inner
  · exact Complex.continuous_ofReal.comp continuous_outer

private theorem real_dist (a b : ℝ) : dist (a : ℂ) (b : ℂ) = |a - b| := by
  rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

private theorem radius_lt_puncture_dist (p : Params) (i j : Fin 4) (hi : 2 ≤ i.val)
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

private def circleCoord (p : Params) (i : Fin 4) (z : Circle) : ℂ :=
  slicePuncture p.1 i + (radius p : ℂ) * (z : ℂ)

private theorem circle_dist (p : Params) (i : Fin 4) (z : Circle) :
    dist (circleCoord p i z) (slicePuncture p.1 i) = radius p := by
  simp [circleCoord, dist_eq_norm, Real.norm_of_nonneg (radius_pos p).le]

private theorem circle_mem (p : Params) (i : Fin 4) (hi : 2 ≤ i.val) (z : Circle) :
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
  · exact (radius_lt_puncture_dist p i j hi he).ne hd.symm

private theorem circle_outside (p : Params) (i : Fin 4) (hi : 2 ≤ i.val) (z : Circle) :
    1 < ‖circleCoord p i z + 1‖ := by
  have ht := dist_triangle (slicePuncture p.1 i) (circleCoord p i z) (-1)
  rw [dist_comm (slicePuncture p.1 i) (circleCoord p i z), circle_dist] at ht
  have hr := radius_le p
  obtain ⟨ha, hb, hc, hd⟩ := strand_windows p.1
  have H : 1 + radius p < dist (slicePuncture p.1 i) (-1) := by
    fin_cases i <;> norm_num at hi
    all_goals
      change 1 + radius p < dist ((_ : ℝ) : ℂ) (((-1 : ℝ)) : ℂ)
      rw [real_dist]
      simp only [Fin.reduceFinMk, Matrix.cons_val, sub_neg_eq_add]
      rw [abs_of_nonneg (by linarith)]
      linarith
  rw [dist_eq_norm (circleCoord p i z), sub_neg_eq_add] at ht
  linarith

private theorem ball_radius_le {h : Height} {i : Fin 4} (hi : 2 ≤ i.val)
    (B : StrandMeridianBall h i) : B.radius ≤ outer h - inner h := by
  have hio := (inner_outer_bounds h).2.1
  by_contra! hlt
  fin_cases i <;> norm_num at hi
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

private def ballParams {h : Height} {i : Fin 4} (hi : 2 ≤ i.val) (B : StrandMeridianBall h i) :
    Params := (h, ⟨B.radius / (outer h - inner h),
      div_pos B.radius_pos (sub_pos.mpr (inner_outer_bounds h).2.1),
      (div_le_one (sub_pos.mpr (inner_outer_bounds h).2.1)).mpr (ball_radius_le hi B)⟩)

private theorem radius_ballParams {h : Height} {i : Fin 4} (hi : 2 ≤ i.val)
    (B : StrandMeridianBall h i) : radius (ballParams hi B) = B.radius / 2 := by
  exact congrArg (· / 2) (div_mul_cancel₀ _ (sub_ne_zero.mpr (inner_outer_bounds h).2.1.ne'))

private def circlePhysical (p : Params) (i : Fin 4) (hi : 2 ≤ i.val) (z : Circle) :
    Slice p.1 := ⟨_, circle_mem p i hi z⟩

private def bandOutside (h : Height) (w : Slice h) (hw : 1 < ‖w.val + 1‖) : OutsideZeroSlice :=
  ⟨bandSliceToZero h w, by
    change 1 < ‖(bandStraighten (h, w.val)).2 + 1‖
    exact bandStraighten_outside h hw⟩

private def circleZero (p : Params) (i : Fin 4) (hi : 2 ≤ i.val) (z : Circle) : OutsideZeroSlice :=
  bandOutside p.1 (circlePhysical p i hi z) (circle_outside p i hi z)

private theorem circleZero_one_im (p : Params) (i : Fin 4) (hi : 2 ≤ i.val) :
    0 ≤ (circleZero p i hi 1).val.val.im := by
  change 0 ≤ (bandStraighten (p.1, circleCoord p i 1)).2.im
  apply bandStraighten_outside_im_nonneg p.1 (circleCoord p i 1) (circle_outside p i hi 1)
  simp [circleCoord, slicePuncture]

private theorem continuous_circleZero (i : Fin 4) (hi : 2 ≤ i.val) :
    Continuous (fun x : Circle × Params => circleZero x.2 i hi x.1) :=
  ((continuous_snd.comp (bandStraighten.continuous.comp ((continuous_fst.comp continuous_snd).prodMk
    (((continuous_puncture i).comp (continuous_fst.comp continuous_snd)).add
      ((Complex.continuous_ofReal.comp (continuous_radius.comp continuous_snd)).mul
        (continuous_subtypeVal.comp continuous_fst)))))).subtype_mk _).subtype_mk _

private def circleFamily (i : Fin 4) (hi : 2 ≤ i.val) : C(Circle, C(Params, OutsideZeroSlice)) :=
  ContinuousMap.curry ⟨_, continuous_circleZero i hi⟩

private def upperAccessFamily {P : Type*} [TopologicalSpace P] (m : C(P, OutsideZeroSlice))
    (hm : ∀ p, 0 ≤ (m p).val.val.im) : Path (ContinuousMap.const P outsideZeroMark) m where
  toContinuousMap := ContinuousMap.curry ⟨fun x : I × P =>
    upperPoint outsideZeroMark (m x.2) outsideZeroMark_im.le (hm _) x.1,
    continuous_upperPoint (continuous_const (y := outsideZeroMark))
      (m.continuous.comp continuous_snd) continuous_fst _ _⟩
  source' := ContinuousMap.ext fun _ => Subtype.ext (Subtype.ext (upperArc_zero _ _))
  target' := ContinuousMap.ext fun _ => Subtype.ext (Subtype.ext (upperArc_one _ _))

private def accessFamily (i : Fin 4) (hi : 2 ≤ i.val) :=
  upperAccessFamily (circleFamily i hi 1) (fun p => circleZero_one_im p i hi)

private def basedPath {X : Type*} [TopologicalSpace X] {x y : X} (a : Path x y)
    (c : Path y y) : Path x x := a.trans (c.trans a.symm)

private def basedFamily (i : Fin 4) (hi : 2 ≤ i.val) :=
  basedPath (accessFamily i hi) (Circle.expLoop.map (circleFamily i hi).continuous)

private theorem eval_homotopic {P Y : Type*} [TopologicalSpace P] [LocallyCompactSpace P]
    [TopologicalSpace Y] [PathConnectedSpace P] {y : Y}
    (γ : Path (ContinuousMap.const P y) (ContinuousMap.const P y)) (p q : P) :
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

/-- The selected positive strand meridian in the fixed exterior after band straightening
(X, lines 947–955 and 1034–1039). -/
def outsideBandMeridian {h : Height} {i : Fin 4} (hi : 2 ≤ i.val) (B : StrandMeridianBall h i) :
    C(Circle, OutsideZeroSlice) where
  toFun z := bandOutside h (B.meridian z) (by
    have hw := B.meridian_in_side z
    simpa [originalPunctureSide, Nat.not_lt_of_ge hi, mem_closedBall,
      dist_eq_norm, sub_neg_eq_add] using hw)
  continuous_toFun := ((bandSliceToZero h).continuous.comp B.meridian.continuous).subtype_mk _

/-- The band image of the chosen positive meridian, whiskered in the punctured zero-plane exterior
(X, lines 947–955 and 1034–1039). -/
def outsideMeridianZeroLoop {h : Height} {i : Fin 4} (hi : 2 ≤ i.val) (B : StrandMeridianBall h i)
    (a : Path outsideZeroMark (outsideBandMeridian hi B 1)) :
    Path outsideZeroMark outsideZeroMark :=
  basedPath a (Circle.expLoop.map (outsideBandMeridian hi B).continuous)

private theorem circleZero_ball {h : Height} {i : Fin 4} (hi : 2 ≤ i.val)
    (B : StrandMeridianBall h i) (z : Circle) :
    circleZero (ballParams hi B) i hi z = outsideBandMeridian hi B z := by
  apply Subtype.ext
  apply congrArg (bandSliceToZero h)
  apply Subtype.ext
  change circleCoord (ballParams hi B) i z = (B.meridian z).val
  unfold circleCoord
  rw [radius_ballParams]
  rfl

private theorem eval_ball {h : Height} {i : Fin 4} (hi : 2 ≤ i.val) (B : StrandMeridianBall h i)
    (a : Path outsideZeroMark (outsideBandMeridian hi B 1)) (ha : ∀ t, 0 ≤ (a t).val.val.im) :
    (outsideMeridianZeroLoop hi B a).Homotopic
      ((basedFamily i hi).map (continuous_eval_const (ballParams hi B))) := by
  let p := ballParams hi B
  let f := (accessFamily i hi).map (continuous_eval_const p)
  let d := f.cast rfl (circleZero_ball hi B 1).symm
  have H := outsideUpperAccess_homotopic a d ha
    (fun t => upperArc_im outsideZeroMark_im.le (circleZero_one_im p i hi) t)
  let c := Circle.expLoop.map (outsideBandMeridian hi B).continuous
  have hcmp := H.hcomp ((Path.Homotopic.refl c).hcomp H.symm₂)
  have he : basedPath d c = (basedFamily i hi).map (continuous_eval_const p) := by
    apply Path.ext
    funext t
    change basedPath d c t = basedFamily i hi t p
    simp only [basedPath, basedFamily, Path.trans_apply]
    split_ifs
    · rfl
    · exact (circleZero_ball hi B (Circle.expLoop _)).symm
    · rfl
  rw [← he]
  exact hcmp

/-- Given two meridian balls `B`, `D` about the same exterior puncture `i` (`2 ≤ i.val`) at
heights `h`, `k` and two access paths `a`, `d` in the closed upper half of the strict punctured
zero-plane exterior (`0 ≤ im`), the resulting based meridian loops are homotopic in that strict
exterior (X, lines 947–955 and 1034–1039). -/
theorem outsideMeridianZeroLoop_homotopic {h k : Height} {i : Fin 4} (hi : 2 ≤ i.val)
    (B : StrandMeridianBall h i) (D : StrandMeridianBall k i)
    (a : Path outsideZeroMark (outsideBandMeridian hi B 1))
    (d : Path outsideZeroMark (outsideBandMeridian hi D 1))
    (ha : ∀ t, 0 ≤ (a t).val.val.im) (hd : ∀ t, 0 ≤ (d t).val.val.im) :
    (outsideMeridianZeroLoop hi B a).Homotopic (outsideMeridianZeroLoop hi D d) :=
  (eval_ball hi B a ha).trans ((eval_homotopic (basedFamily i hi) (ballParams hi B)
    (ballParams hi D)).trans (eval_ball hi D d hd).symm)

/-- The preimage of the original outside marking under band straightening to the common zero plane
(X, lines 947–955). -/
def outsideTransportedMark (h : Height) : Slice h := (bandSliceToZero h).symm outsideZeroMark.val

private theorem mark_vertical (h : Height) :
    ∃ r : ℝ, 1 < r ∧ (outsideTransportedMark h).val = r • Complex.I - 1 := by
  have he := outsideZeroCircuit_coordinates 0
  rw [outsideZeroCircuit.source, Circle.expLoop.source] at he
  change ∃ r : ℝ, 1 < r ∧ (bandStraighten.symm
    (h, (overlapProjectionZero outsideCrossingMark).val)).2 = r • Complex.I - 1
  rw [he]
  have htop : crossingCirclePoint 1 = (13 / 12 : ℝ) • Complex.I - 1 := by
    simp [crossingCirclePoint, Complex.real_smul]
    ring
  rw [htop]
  exact bandStraighten_symm_outside_vertical h _ (by norm_num)

private theorem mark_geometry (h : Height) :
    0 < (outsideTransportedMark h).val.im ∧ 1 < ‖(outsideTransportedMark h).val + 1‖ := by
  obtain ⟨r, hr, he⟩ := mark_vertical h
  rw [he, sub_add_cancel, norm_smul, Complex.norm_I, mul_one, Real.norm_of_nonneg (by linarith)]
  exact ⟨by simpa [Complex.real_smul] using (zero_lt_one.trans hr), hr⟩

/-- At every height the same radius up to `1 / 40` gives a positive physical circle in the
exterior about either positive puncture. The family of whiskers starts at the transported
outside mark and stays in the upper exterior (X, lines 947–955 and 1034–1039). -/
theorem exists_outsideMeridianHeightFamily (i : Fin 4) (hi : 2 ≤ i.val)
    (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1 / 40) :
    ∃ (m : C(Height × Circle, ℂ)) (a : C(Height × I, ℂ)),
      (∀ h z, m (h, z) = slicePuncture h i + (r : ℂ) * (z : ℂ) ∧
        1 < ‖m (h, z) + 1‖ ∧ m (h, z) ∉ strandSlice h.val) ∧
      (∀ h, a (h,0) = (outsideTransportedMark h).val ∧ a (h,1) = m (h,1)) ∧
      ∀ h t, 1 < ‖a (h, t) + 1‖ ∧ a (h, t) ∉ strandSlice h.val ∧
        (t ≠ 1 → 0 < (a (h, t)).im) := by
  let p (h : Height) : Params := (h, ⟨2 * r / (outer h - inner h),
    div_pos (by linarith) (sub_pos.mpr (inner_outer_bounds h).2.1),
    (div_le_one (sub_pos.mpr (inner_outer_bounds h).2.1)).mpr
      (by linarith [(strand_windows h).2.1, (strand_windows h).2.2.1])⟩)
  have he (h : Height) : radius (p h) = r := by
    change (2 * r / (outer h - inner h)) * (outer h - inner h) / 2 = r
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr (inner_outer_bounds h).2.1.ne')]
    ring
  let m : C(Height × Circle, ℂ) := ⟨fun x => slicePuncture x.1 i + (r : ℂ) * (x.2 : ℂ),
    ((continuous_puncture i).comp continuous_fst).add
      (continuous_const.mul (continuous_subtypeVal.comp continuous_snd))⟩
  have hm (h : Height) (z : Circle) : m (h, z) = circleCoord (p h) i z := by
    simp only [circleCoord, he]
    rfl
  have hb : Continuous (fun h => (outsideTransportedMark h).val) :=
    continuous_snd.comp (bandStraighten.symm.continuous.comp
      (continuous_id.prodMk (continuous_const (y := outsideZeroMark.val.val))))
  let a : C(Height × I, ℂ) := ⟨fun x => upperArc (outsideTransportedMark x.1).val (m (x.1,1)) x.2,
    continuous_upperArc (hb.comp continuous_fst) (m.continuous.comp
      (continuous_fst.prodMk continuous_const)) continuous_snd⟩
  have hmim (h : Height) : (m (h,1)).im = 0 := by simp [m, slicePuncture]
  refine ⟨m, a, fun h z => ⟨rfl, hm h z ▸ circle_outside (p h) i hi z,
    hm h z ▸ circle_mem (p h) i hi z⟩, ?_, ?_⟩
  · intro h
    exact ⟨upperArc_zero _ _, upperArc_one _ _⟩
  · intro h t
    have hg := mark_geometry h
    have im : 0 ≤ (m (h,1)).im := (hmim h).ge
    refine ⟨upperArc_outside hg.2 (hm h 1 ▸ circle_outside (p h) i hi 1) hg.1.le im t,
      upperArc_avoids (strand_real h) (outsideTransportedMark h).property
        (hm h 1 ▸ circle_mem (p h) i hi 1) hg.1.le im t, ?_⟩
    intro ht
    have ht' : t.val < 1 := lt_of_le_of_ne t.property.2 (fun e => ht (Subtype.ext e))
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht') hg.1)
      (mul_nonneg t.property.1 im)) (Real.sqrt_nonneg _)

/-- The band image of an exterior access, based at the original marking
(X, lines 947–955 and 1034–1039). -/
def outsidePhysicalAccessZero {h : Height} {i : Fin 4} (hi : 2 ≤ i.val) (B : StrandMeridianBall h i)
    (a : Path (outsideTransportedMark h) (B.meridian 1)) (he : ∀ t, 1 < ‖(a t).val + 1‖) :
    Path outsideZeroMark (outsideBandMeridian hi B 1) where
  toFun t := bandOutside h (a t) (he t)
  continuous_toFun := ((bandSliceToZero h).continuous.comp a.continuous).subtype_mk _
  source' := Subtype.ext ((congrArg (bandSliceToZero h) a.source).trans
    ((bandSliceToZero h).apply_symm_apply _))
  target' := Subtype.ext (congrArg (bandSliceToZero h) a.target)

/-- The physical meridian with its marked exterior access, transported to height zero
(X, lines 947–955 and 1034–1039). -/
def outsidePhysicalMeridianZeroLoop {h : Height} {i : Fin 4} (hi : 2 ≤ i.val)
    (B : StrandMeridianBall h i)
    (a : Path (outsideTransportedMark h) (B.meridian 1)) (he : ∀ t, 1 < ‖(a t).val + 1‖) :
    Path outsideZeroMark outsideZeroMark :=
  outsideMeridianZeroLoop hi B (outsidePhysicalAccessZero hi B a he)

/-- Given two meridian balls `B`, `D` about the same exterior puncture `i` (`2 ≤ i.val`) at
heights `h`, `k` and two exterior access paths `a`, `d` (`1 < ‖· + 1‖`) with nonnegative
imaginary coordinate from `outsideTransportedMark` to `B.meridian 1` and `D.meridian 1`, the
transported physical meridian loops at height zero are homotopic through based loops in the
strict exterior (X, lines 947–955 and 1034–1039). -/
theorem outsidePhysicalMeridianZeroLoop_homotopic {h k : Height} {i : Fin 4} (hi : 2 ≤ i.val)
    (B : StrandMeridianBall h i) (D : StrandMeridianBall k i)
    (a : Path (outsideTransportedMark h) (B.meridian 1))
    (d : Path (outsideTransportedMark k) (D.meridian 1))
    (hea : ∀ t, 1 < ‖(a t).val + 1‖) (hed : ∀ t, 1 < ‖(d t).val + 1‖)
    (ha : ∀ t, 0 ≤ (a t).val.im) (hd : ∀ t, 0 ≤ (d t).val.im) :
    (outsidePhysicalMeridianZeroLoop hi B a hea).Homotopic
      (outsidePhysicalMeridianZeroLoop hi D d hed) :=
  outsideMeridianZeroLoop_homotopic hi B D _ _
    (fun t => bandStraighten_outside_im_nonneg h (a t).val (hea t) (ha t))
    (fun t => bandStraighten_outside_im_nonneg k (d t).val (hed t) (hd t))

end ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap
