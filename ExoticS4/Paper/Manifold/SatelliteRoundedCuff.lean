import ExoticS4.Paper.Manifold.SatelliteCornerRounding
import ExoticS4.Paper.Manifold.SatelliteCutRegions
import ExoticS4.Paper.Manifold.SatelliteCuffClass

/-!
# Ambient marked rounding of the satellite cuff

A radial change in the outer part of each end pants bends the two ends of the chord
without moving either hole. A turn at fixed height on the complementary outer
annulus compensates the winding near both endpoints. These changes extend over the
pants product and fix the entire low-end basing meridian (X l.864–883).
-/

open Set Topology
open scoped unitInterval commutatorElement

noncomputable section
namespace ExoticS4.KnotBar.Satellite.MarkedSatellite
namespace CornerRounding

private def stretch (k : ℝ) (z : ℂ) : ℂ := ⟨k * z.re, z.im⟩

private theorem stretch_real_mul (k a : ℝ) (z : ℂ) :
    stretch k ((a : ℂ) * z) = (a : ℂ) * stretch k z := by
  apply Complex.ext
  · simp only [stretch, Complex.re_ofReal_mul]
    ring
  · simp only [stretch, Complex.im_ofReal_mul]

private theorem stretch_back {k : ℝ} (hk : k ≠ 0) (z : ℂ) :
    stretch k⁻¹ (stretch k z) = z :=
  Complex.ext (by change k⁻¹ * (k * z.re) = z.re; field_simp) rfl

private theorem stretch_ne {k : ℝ} (hk : k ≠ 0) {z : ℂ} (hz : z ≠ 0) : stretch k z ≠ 0 := by
  intro h
  have he := (stretch_back hk z).symm.trans (congrArg (stretch k⁻¹) h)
  exact hz (he.trans (Complex.ext (mul_zero _) rfl))

/-- Correct the meridian direction by a horizontal stretch and restore its original radius. -/
private def angular (k : ℝ) (z : ℂ) : ℂ := ((‖z‖ / ‖stretch k z‖ : ℝ) : ℂ) * stretch k z

private theorem angular_norm {k : ℝ} (hk : 0 < k) (z : ℂ) : ‖angular k z‖ = ‖z‖ := by
  by_cases hz : z = 0
  · simp [angular, hz]
  · have hs := norm_pos_iff.mpr (stretch_ne hk.ne' hz)
    rw [angular, norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (norm_nonneg _) hs.le)]
    exact div_mul_cancel₀ _ hs.ne'

private theorem angular_back {k : ℝ} (hk : 0 < k) (z : ℂ) :
    angular k⁻¹ (angular k z) = z := by
  by_cases hz : z = 0
  · simp [angular, hz]
  · let a := ‖z‖ / ‖stretch k z‖
    have ha : 0 < a := div_pos (norm_pos_iff.mpr hz) (norm_pos_iff.mpr (stretch_ne hk.ne' hz))
    have he : stretch k⁻¹ (angular k z) = (a : ℂ) * z :=
      (stretch_real_mul _ a _).trans (congrArg ((a : ℂ) * ·) (stretch_back hk.ne' z))
    change ((‖angular k z‖ / ‖stretch k⁻¹ (angular k z)‖ : ℝ) : ℂ) * stretch k⁻¹ (angular k z) = z
    rw [angular_norm hk, he, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le]
    push_cast
    field_simp [ha.ne', (norm_pos_iff.mpr hz).ne']

private theorem angular_one (z : ℂ) : angular 1 z = z := by
  have h : stretch 1 z = z := Complex.ext (one_mul _) rfl
  by_cases hz : z = 0
  · simp [angular, hz]
  · simp [angular, h, hz]

private def clip (r : ℝ) := min 0 (max (-(1/8)) (r-2))
private theorem clip_bounds (r : ℝ) : clip r ∈ Icc (-(1/8)) 0 :=
  ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩

/-- Half the chord cut off by the line with real coordinate one half at radius `2 + u`. -/
private def length (u : ℝ) := √((2+u)^2 - 1/4)
private theorem length_pos {u : ℝ} (hu : -(1/4) < u) : 0 < length u := by
  apply Real.sqrt_pos.mpr
  nlinarith [sq_nonneg (u + 1/4)]

private def cap (plus : Bool) (u : ℝ) : ℂ := ⟨1/2, sign plus * length u⟩

private theorem radial_phase (plus : Bool) {u : ℝ} (hu : -(1/4) < u) :
    ((2+u : ℝ) : ℂ) * (Circle.exp (sign plus * Real.arccos ((1/2) / (2+u))) : ℂ) = cap plus u := by
  let r := 2+u
  let a := Real.arccos ((1/2) / r)
  have hr : 0 < r := by dsimp [r]; linarith
  have hc : Real.cos a = (1/2) / r := Real.cos_arccos
    ((le_div_iff₀ hr).mpr (by dsimp [r]; linarith)) ((div_le_iff₀ hr).mpr (by dsimp [r]; linarith))
  have hs : 0 ≤ Real.sin a := Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg _) (Real.arccos_le_pi _)
  have hl : 0 ≤ r^2 - 1/4 := by dsimp [r]; nlinarith [sq_nonneg (u+1/4)]
  have he : r * Real.sin a = length u := by
    have hh := Real.sin_sq_add_cos_sq a
    rw [hc] at hh
    field_simp [hr.ne'] at hh
    have hlen : length u ^ 2 = r^2 - 1/4 := Real.sq_sqrt hl
    have hsq : (r * Real.sin a)^2 = length u ^ 2 := by rw [hlen]; nlinarith
    exact (sq_eq_sq₀ (mul_nonneg hr.le hs) (Real.sqrt_nonneg _)).mp hsq
  apply Complex.ext
  · rw [Complex.re_ofReal_mul, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    change r * Real.cos (sign plus * a) = 1/2
    cases plus <;> simp only [sign, Bool.false_eq_true, ite_false, ite_true, neg_one_mul, one_mul, Real.cos_neg, hc] <;> field_simp
  · rw [Complex.im_ofReal_mul, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    change r * Real.sin (sign plus * a) = sign plus * length u
    cases plus <;> simp [sign, he]

private theorem cap_norm (plus : Bool) {u : ℝ} (hu : -(1/4) < u) : ‖cap plus u‖ = 2+u := by
  rw [← radial_phase plus hu, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), Circle.norm_coe, mul_one]

private theorem angular_cap (plus : Bool) {u v : ℝ} (hu : -(1/4) < u) (hv : -(1/4) < v) :
    angular (length u / length v) (cap plus u) =
      (((2+u) / (2+v) : ℝ) : ℂ) * cap plus v := by
  let k := length u / length v
  have hk : 0 < k := div_pos (length_pos hu) (length_pos hv)
  have hh : stretch k (cap plus u) = (k : ℂ) * cap plus v := by
    apply Complex.ext
    · rw [Complex.re_ofReal_mul]
      rfl
    · rw [Complex.im_ofReal_mul]
      change sign plus * length u = (length u / length v) * (sign plus * length v)
      field_simp [(length_pos hv).ne']
  change ((‖cap plus u‖ / ‖stretch k (cap plus u)‖ : ℝ) : ℂ) * stretch k (cap plus u) = _
  rw [hh, norm_mul, Complex.norm_real, Real.norm_of_nonneg hk.le, cap_norm plus hu, cap_norm plus hv, ← mul_assoc]
  congr 1
  push_cast
  field_simp [hk.ne', show (2+v) ≠ 0 by linarith]

/-- The chord half-length ratio sends the original pair of angular directions exactly to the rounded pair. -/
private def aspect (s : I) (r : ℝ) := length (clip r) / length (negative s (clip r))

private theorem aspect_pos (s : I) (r : ℝ) : 0 < aspect s r :=
  div_pos (length_pos (by linarith [(clip_bounds r).1])) (length_pos (negative_bound s (by linarith [(clip_bounds r).1])))

private theorem aspect_agrees {s : I} {r : ℝ} (h : negative s (clip r) = clip r) : aspect s r = 1 := by
  rw [aspect, h, div_self (length_pos (by linarith [(clip_bounds r).1])).ne']

private theorem aspect_inner (s : I) {r : ℝ} (hr : r ≤ 15/8) : aspect s r = 1 := by
  have hc : clip r = -(1/8) := by unfold clip; rw [max_eq_left (by linarith), min_eq_right (by norm_num)]
  apply aspect_agrees
  rw [hc, (profile_far s (v := -(1/8)) (by norm_num)).1, min_eq_left (by norm_num)]

private theorem aspect_outer (s : I) : aspect s 2 = 1 := by
  apply aspect_agrees
  rw [show clip 2 = 0 by norm_num [clip], (profile_zero s).1]

private theorem aspect_initial (r : ℝ) : aspect 0 r = 1 := by
  apply aspect_agrees
  simp [negative, min_eq_left (clip_bounds r).2]

private def width := 2 * Real.pi - 1
private theorem width_gt : 5 < width := by unfold width; linarith [Real.pi_gt_three]

/-- Opposite endpoint corrections, expressed using the two distances on the complementary outer annulus. -/
private def turn (n : ℤ) (s t : I) :=
  let a := width * t.val
  let b := width * (1-t.val)
  windingRate true n * ((a - positive s a) - (b - positive s b))

private theorem turn_end (n : ℤ) (s t : I) (ht : t = 0 ∨ t = 1) : turn n s t = 0 := by
  have h := (profile_far s (v := width) (by rw [abs_of_pos (by linarith [width_gt])]; linarith [width_gt])).2
  rw [max_eq_left (by linarith [width_gt])] at h
  rcases ht with rfl | rfl <;> simp [turn, (profile_zero s).2, h]

private theorem turn_initial (n : ℤ) (t : I) : turn n 0 t = 0 := by
  have ha := mul_nonneg (show 0 ≤ width by linarith [width_gt]) t.property.1
  have hb := mul_nonneg (show 0 ≤ width by linarith [width_gt]) (sub_nonneg.mpr t.property.2)
  simp [turn, positive, max_eq_left ha, max_eq_left hb]

private def fade (r : ℝ) := max 0 (8 * (r - 15/8))
private theorem fade_outer : fade 2 = 1 := by norm_num [fade]
private theorem fade_inner {r : ℝ} (hr : r ≤ 15/8) : fade r = 0 := max_eq_left (by linarith)

/-- The meridian rotation and its radial compensation on the whole pants coordinate. -/
private def move (n : ℤ) (s t : I) (z : ℂ) : ℂ :=
  (Circle.exp (fade ‖z‖ * turn n s t) : ℂ) * angular (aspect s ‖z‖) z

private def unmove (n : ℤ) (s t : I) (z : ℂ) : ℂ :=
  angular (aspect s ‖z‖)⁻¹ ((Circle.exp (-(fade ‖z‖ * turn n s t)) : ℂ) * z)

private theorem move_norm (n : ℤ) (s t : I) (z : ℂ) : ‖move n s t z‖ = ‖z‖ := by
  rw [move, norm_mul, Circle.norm_coe, one_mul, angular_norm (aspect_pos s _)]
private theorem unmove_norm (n : ℤ) (s t : I) (z : ℂ) : ‖unmove n s t z‖ = ‖z‖ := by
  rw [unmove, angular_norm (inv_pos.mpr (aspect_pos s _)), norm_mul, Circle.norm_coe, one_mul]

private theorem unmove_move (n : ℤ) (s t : I) (z : ℂ) : unmove n s t (move n s t z) = z := by
  rw [unmove, move_norm, move, ← mul_assoc, ← Circle.coe_mul, ← Circle.exp_add, neg_add_cancel, Circle.exp_zero,
    Circle.coe_one, one_mul, angular_back (aspect_pos s _)]

private theorem move_unmove (n : ℤ) (s t : I) (z : ℂ) : move n s t (unmove n s t z) = z := by
  rw [move, unmove_norm, unmove]
  have hi := angular_back (inv_pos.mpr (aspect_pos s ‖z‖)) ((Circle.exp (-(fade ‖z‖ * turn n s t)) : ℂ) * z)
  rw [inv_inv] at hi
  rw [hi, ← mul_assoc, ← Circle.coe_mul, ← Circle.exp_add, add_neg_cancel, Circle.exp_zero, Circle.coe_one, one_mul]

private theorem move_inner (n : ℤ) (s t : I) {z : ℂ} (hz : ‖z‖ ≤ 15/8) : move n s t z = z := by
  simp [move, aspect_inner s hz, fade_inner hz, angular_one]

private theorem unmove_inner (n : ℤ) (s t : I) {z : ℂ} (hz : ‖z‖ ≤ 15/8) : unmove n s t z = z := by
  simp [unmove, aspect_inner s hz, fade_inner hz, angular_one]

private theorem pants_stable (z : Pants) (y : ℂ) (hn : ‖y‖ = ‖z.val‖) (hi : ‖z.val‖ ≤ 15/8 → y = z.val) :
    y ∈ StandardMarking.compactPants := by
  by_cases h : ‖z.val‖ ≤ 15/8
  · exact hi h ▸ z.property
  · have hb := norm_sub_norm_le y (1 : ℂ)
    rw [norm_one, hn] at hb
    exact ⟨hn ▸ z.property.1, by linarith, hn ▸ z.property.2.2⟩

private theorem boundary_stable (q : pantsProductBoundary) (y : Pants) (hn : ‖y.val‖ = ‖q.val.1.val‖)
    (hi : ‖q.val.1.val‖ ≤ 15/8 → y = q.val.1) : (y, q.val.2) ∈ pantsProductBoundary := by
  by_cases h : ‖q.val.1.val‖ ≤ 15/8
  · exact hi h ▸ q.property
  · rcases q.property with (ht | ht | h₀ | h₁) | ho
    · exact Or.inl (Or.inl ht)
    · exact Or.inl (Or.inr (Or.inl ht))
    · exact (h (by linarith)).elim
    · have he := norm_sub_norm_le q.val.1.val (1 : ℂ)
      rw [norm_one, h₁] at he
      exact (h (by linarith)).elim
    · exact Or.inr ((mem_outerWall _).mpr (hn.trans ((mem_outerWall q.val).mp ho)))

private theorem negative_cont : Continuous (fun q : I × ℝ ↦ negative q.1 q.2) :=
  ((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).mul (continuous_snd.min continuous_const)).add
    ((continuous_subtypeVal.comp continuous_fst).mul (continuous_snd.mul (Real.smoothTransition.continuous.comp
      ((continuous_const.mul continuous_snd).sub continuous_const))))
private theorem positive_cont : Continuous (fun q : I × ℝ ↦ positive q.1 q.2) :=
  ((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).mul (continuous_snd.max continuous_const)).add
    ((continuous_subtypeVal.comp continuous_fst).mul (continuous_snd.mul (Real.smoothTransition.continuous.comp
      ((continuous_const.mul continuous_snd).sub continuous_const))))

private theorem aspect_cont : Continuous (fun q : I × ℝ ↦ aspect q.1 q.2) := by
  have hc : Continuous clip := by unfold clip; fun_prop
  have hl : Continuous length := by unfold length; fun_prop
  let u (q : I × ℝ) := clip q.2
  have hu : Continuous u := hc.comp continuous_snd
  have hd : Continuous (fun q : I × ℝ ↦ negative q.1 (u q)) := negative_cont.comp (f := fun q : I × ℝ ↦ (q.1, u q)) (continuous_fst.prodMk hu)
  change Continuous (fun q : I × ℝ ↦ length (u q) / length (negative q.1 (u q)))
  apply (hl.comp hu).div (hl.comp hd)
  intro q
  exact (length_pos (negative_bound q.1 (by change -(1/4) < clip q.2; linarith [(clip_bounds q.2).1]))).ne'

private theorem turn_cont (n : ℤ) : Continuous (fun q : I × I ↦ turn n q.1 q.2) := by
  have ha : Continuous (fun q : I × I ↦ width * q.2.val) := continuous_const.mul (continuous_subtypeVal.comp continuous_snd)
  have hb : Continuous (fun q : I × I ↦ width * (1-q.2.val)) :=
    continuous_const.mul (continuous_const.sub (continuous_subtypeVal.comp continuous_snd))
  unfold turn
  dsimp only
  exact continuous_const.mul ((ha.sub (positive_cont.comp (f := fun q : I × I ↦ (q.1, width*q.2.val)) (continuous_fst.prodMk ha))).sub
    (hb.sub (positive_cont.comp (f := fun q : I × I ↦ (q.1, width*(1-q.2.val))) (continuous_fst.prodMk hb))))

private theorem angular_cont {X : Type*} [TopologicalSpace X] {k : X → ℝ} {z : X → ℂ}
    (hk : Continuous k) (hz : Continuous z) (hp : ∀ a, 0 < k a) (hn : ∀ a, z a ≠ 0) :
    Continuous (fun a ↦ angular (k a) (z a)) := by
  have hs : Continuous (fun a ↦ stretch (k a) (z a)) := by
    simp only [stretch, Complex.mk_eq_add_mul_I]
    exact (Complex.continuous_ofReal.comp (hk.mul (Complex.continuous_re.comp hz))).add
      ((Complex.continuous_ofReal.comp (Complex.continuous_im.comp hz)).mul continuous_const)
  exact (Complex.continuous_ofReal.comp (hz.norm.div hs.norm fun a ↦ norm_ne_zero_iff.mpr
    (stretch_ne (hp a).ne' (hn a)))).mul hs

private def transform (inv : Bool) (n : ℤ) (s t : I) := if inv then unmove n s t else move n s t

private theorem transform_norm (inv : Bool) (n : ℤ) (s t : I) (z : ℂ) : ‖transform inv n s t z‖ = ‖z‖ := by
  cases inv <;> first | exact move_norm n s t z | exact unmove_norm n s t z

private theorem transform_inner (inv : Bool) (n : ℤ) (s t : I) {z : ℂ} (h : ‖z‖ ≤ 15/8) :
    transform inv n s t z = z := by
  cases inv <;> first | exact move_inner n s t h | exact unmove_inner n s t h

private theorem transform_cont (inv : Bool) (n : ℤ) :
    Continuous (fun q : I × Pants × I ↦ transform inv n q.1 q.2.2 q.2.1.val) := by
  let T := I × Pants × I
  let z (q : T) := q.2.1.val
  let k (q : T) := aspect q.1 ‖z q‖
  let a (q : T) := fade ‖z q‖ * turn n q.1 q.2.2
  have hz : Continuous z := continuous_subtypeVal.comp (continuous_fst.comp continuous_snd)
  have hN (q : T) : z q ≠ 0 := norm_pos_iff.mp (by linarith [q.2.1.property.1] : 0 < ‖q.2.1.val‖)
  have hk : Continuous k := aspect_cont.comp (f := fun q : T ↦ (q.1, ‖z q‖)) (continuous_fst.prodMk hz.norm)
  have hK (q : T) : 0 < k q := aspect_pos _ _
  have hf : Continuous fade := by unfold fade; fun_prop
  have ha : Continuous a := (hf.comp hz.norm).mul ((turn_cont n).comp (f := fun q : T ↦ (q.1, q.2.2))
    (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
  cases inv
  · change Continuous (fun q : T ↦ (Circle.exp (a q) : ℂ) * angular (k q) (z q))
    exact (continuous_subtypeVal.comp (Circle.exp.continuous.comp ha)).mul (angular_cont hk hz hK hN)
  · change Continuous (fun q : T ↦ angular (k q)⁻¹ ((Circle.exp (-a q) : ℂ) * z q))
    have hrot : Continuous (fun q : T ↦ (Circle.exp (-a q) : ℂ) * z q) := (continuous_subtypeVal.comp (Circle.exp.continuous.comp ha.neg)).mul hz
    exact angular_cont (hk.inv₀ fun q ↦ (hK q).ne') hrot (fun q ↦ inv_pos.mpr (hK q))
      (fun q ↦ mul_ne_zero (Circle.coe_ne_zero _) (hN q))

private def modelMove (inv : Bool) (n : ℤ) (s : I) (q : pantsProductBoundary) : pantsProductBoundary := by
  let f := transform inv n s q.val.2
  let z := q.val.1
  let y : Pants := ⟨f z.val, pants_stable z _ (transform_norm inv n s _ _) (transform_inner inv n s _)⟩
  exact ⟨(y, q.val.2), boundary_stable q y (transform_norm inv n s _ _) (fun h ↦ Subtype.ext (transform_inner inv n s _ h))⟩

private theorem modelMove_cont (inv : Bool) (n : ℤ) :
    Continuous (fun q : I × pantsProductBoundary ↦ modelMove inv n q.1 q.2) := by
  apply Continuous.subtype_mk
  apply Continuous.prodMk
  · apply Continuous.subtype_mk
    change Continuous (fun q : I × pantsProductBoundary ↦ transform inv n q.1 q.2.val.2 q.2.val.1.val)
    exact (transform_cont inv n).comp (f := fun q : I × pantsProductBoundary ↦ (q.1, q.2.val)) (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
  · exact continuous_snd.comp (continuous_subtypeVal.comp continuous_snd)

/-- A homeomorphism of the whole pants-product boundary at each stage of the marked rounding. -/
def modelAmbient (n : ℤ) (s : I) : pantsProductBoundary ≃ₜ pantsProductBoundary where
  toFun := modelMove false n s
  invFun := modelMove true n s
  left_inv q := Subtype.ext (Prod.ext (Subtype.ext (unmove_move n s q.val.2 q.val.1.val)) rfl)
  right_inv q := Subtype.ext (Prod.ext (Subtype.ext (move_unmove n s q.val.2 q.val.1.val)) rfl)
  continuous_toFun := (modelMove_cont false n).comp (f := fun q : pantsProductBoundary ↦ (s, q)) (continuous_const.prodMk continuous_id)
  continuous_invFun := (modelMove_cont true n).comp (f := fun q : pantsProductBoundary ↦ (s, q)) (continuous_const.prodMk continuous_id)

private theorem modelAmbient_initial (n : ℤ) (q : pantsProductBoundary) : modelAmbient n 0 q = q := by
  apply Subtype.ext
  refine Prod.ext (Subtype.ext ?_) rfl
  change move n 0 q.val.2 q.val.1.val = _
  simp [move, aspect_initial, turn_initial, angular_one]

private theorem modelAmbient_outer_end (n : ℤ) (s : I) (q : pantsProductBoundary)
    (ht : q.val.2 = 0 ∨ q.val.2 = 1) (hz : ‖q.val.1.val‖ = 2) : modelAmbient n s q = q := by
  apply Subtype.ext
  refine Prod.ext (Subtype.ext ?_) rfl
  change move n s q.val.2 q.val.1.val = _
  rw [move, hz, aspect_outer, turn_end n s _ ht]
  simp [angular_one]

open DrilledTube SeparatingSlit OneHoleContour
variable (p : ℕ) (hp : Odd p) (n : ℤ)

/-- The ambient deformation of the actual compact physical boundary, expressed through its wound placement. -/
def physicalAmbient (s : I) : boundaryFaces p hp ≃ₜ boundaryFaces p hp :=
  (placementHomeomorph p hp n).symm.trans ((modelAmbient n s).trans (placementHomeomorph p hp n))

/-- The initial ambient map fixes the entire physical boundary. -/
theorem physicalAmbient_initial (q : boundaryFaces p hp) : physicalAmbient p hp n 0 q = q := by
  change placementHomeomorph p hp n (modelAmbient n 0 _) = _
  rw [modelAmbient_initial]
  exact (placementHomeomorph p hp n).apply_symm_apply q

/-- Joint continuity of the ambient deformation in time and space. -/
theorem physicalAmbient_cont : Continuous (fun q : I × boundaryFaces p hp ↦ physicalAmbient p hp n q.1 q.2) :=
  (placementHomeomorph p hp n).continuous.comp ((modelMove_cont false n).comp (f := fun q : I × boundaryFaces p hp ↦ (q.1, (placementHomeomorph p hp n).symm q.2))
    (continuous_fst.prodMk ((placementHomeomorph p hp n).symm.continuous.comp continuous_snd)))

/-- The inverse ambient maps also vary continuously with time. -/
theorem physicalAmbient_inv_cont : Continuous (fun q : I × boundaryFaces p hp ↦ (physicalAmbient p hp n q.1).symm q.2) :=
  (placementHomeomorph p hp n).continuous.comp ((modelMove_cont true n).comp (f := fun q : I × boundaryFaces p hp ↦ (q.1, (placementHomeomorph p hp n).symm q.2))
    (continuous_fst.prodMk ((placementHomeomorph p hp n).symm.continuous.comp continuous_snd)))

private theorem placed_end (z : Pants) (t : I) (ht : t = 0 ∨ t = 1) :
    placementHomeomorph p hp n ⟨(z, t), Or.inl (ht.imp_right Or.inl)⟩ = endPantsOnBoundary p hp t ht z := by
  apply Subtype.ext
  change physicalBar p hp (boundarySurface p hp (boundaryTwist n _)) = _
  rw [boundaryTwist_retained n ⟨(z, t), ht.imp_right Or.inl⟩, boundarySurface_retained p hp ⟨(z, t), ht.imp_right Or.inl⟩]
  rfl

/-- All rim points on either end are fixed, including both ends of each based perimeter path. -/
theorem physicalAmbient_outer_end (s : I) (z : Pants) (hz : ‖z.val‖ = 2) (t : I) (ht : t = 0 ∨ t = 1) :
    physicalAmbient p hp n s (endPantsOnBoundary p hp t ht z) = endPantsOnBoundary p hp t ht z := by
  rw [← placed_end p hp n z t ht]
  change placementHomeomorph p hp n (modelAmbient n s ((placementHomeomorph p hp n).symm
    (placementHomeomorph p hp n _))) = _
  rw [Homeomorph.symm_apply_apply, modelAmbient_outer_end n s _ ht hz]

/-- The entire original low-end basing path is preserved throughout the ambient isotopy. -/
theorem physicalAmbient_access (s t : I) :
    physicalAmbient p hp n s (perimeterAccess p hp t) = perimeterAccess p hp t :=
  physicalAmbient_outer_end p hp n s (upperApproach t) (upperApproach_norm t) 0 (Or.inl rfl)

private theorem positive_nonpos (s : I) {v : ℝ} (hv : v ≤ 0) : positive s v = 0 := by
  simp [positive, max_eq_right hv, Real.smoothTransition.zero_of_nonpos (by linarith : 32*v-1 ≤ 0)]

private theorem negative_nonneg (s : I) {v : ℝ} (hv : 0 ≤ v) : negative s v = 0 := by
  rw [negative, min_eq_right hv, Real.smoothTransition.zero_of_nonpos (by linarith : -32*v-1 ≤ 0)]
  simp

private def pantsArc (upper plus : Bool) (n : ℤ) (s : I) (v : Band) : Pants :=
  AnnulusEndpoint.pantsPoint (boundaryBlock upper (Circle.exp (polar s upper plus n (1/2) v)) v)

private theorem pantsArc_val (upper plus : Bool) (s : I) (v : Band) (hv : v.val ≤ 0) :
    (pantsArc upper plus n s v : ℂ) =
      ((((2+v.val)/(2+negative s v.val)) : ℝ) : ℂ) * cap plus (negative s v.val) := by
  have hn := negative_bound s (show -(1/4) < v.val by linarith [v.property.1])
  have hd : (2 + negative s v.val) ≠ 0 := by linarith
  rw [pantsArc, AnnulusEndpoint.pantsPoint_eq_of_nonpos _ (min_le_right _ _)]
  change ((2+min v.val 0 : ℝ) : ℂ) * (Circle.exp (polar s upper plus n (1/2) v.val) : ℂ) = _
  rw [min_eq_left hv, polar, positive_nonpos s hv, mul_zero, add_zero, ← radial_phase plus hn, ← mul_assoc]
  congr 1
  norm_cast
  field_simp [hd]

private theorem move_pantsArc (upper plus : Bool) (s : I) (v : Band) (hv : v.val ≤ 0)
    (t : I) (ht : t = 0 ∨ t = 1) :
    move n s t (pantsArc upper plus n 0 v).val = (pantsArc upper plus n s v).val := by
  have hl : -(1/4) < v.val := by linarith [v.property.1]
  have hi : negative 0 v.val = v.val := by simp [negative, min_eq_left hv]
  have hinit : (pantsArc upper plus n 0 v).val = cap plus v.val := by
    rw [pantsArc_val n upper plus 0 v hv, hi, div_self (by linarith : 2+v.val ≠ 0), Complex.ofReal_one, one_mul]
  have hc : clip (2+v.val) = v.val := by
    unfold clip
    rw [show 2+v.val-2=v.val by ring, max_eq_right v.property.1, min_eq_right hv]
  rw [move, turn_end n s t ht, mul_zero, Circle.exp_zero, Circle.coe_one, one_mul, hinit, cap_norm plus hl,
    aspect, hc, angular_cap plus hl (negative_bound s hl), pantsArc_val n upper plus s v hv]

private theorem ambient_placed (s : I) (q : pantsProductBoundary) :
    physicalAmbient p hp n s (placementHomeomorph p hp n q) =
      placementHomeomorph p hp n (modelAmbient n s q) := by
  change placementHomeomorph p hp n (modelAmbient n s ((placementHomeomorph p hp n).symm _)) = _
  rw [Homeomorph.symm_apply_apply]

/-- The isotopy fixes every boundary point of radius at most fifteen eighths in the pants
presentation. This includes both entire inner walls, at every height. -/
theorem physicalAmbient_fixed_inner (s : I) (q : pantsProductBoundary) (hq : ‖q.val.1.val‖ ≤ 15/8) :
    physicalAmbient p hp n s (placementHomeomorph p hp n q) = placementHomeomorph p hp n q := by
  rw [ambient_placed]
  apply congrArg (placementHomeomorph p hp n)
  exact Subtype.ext (Prod.ext (Subtype.ext (move_inner n s q.val.2 hq)) rfl)

private theorem ambient_pants (s : I) (upper plus : Bool) (v : Band) (hv : v.val ≤ 0) :
    physicalAmbient p hp n s (physicalArc p hp 0 upper plus n (1/2) v) =
      physicalArc p hp s upper plus n (1/2) v := by
  let t := AnnulusEndpoint.endpointHeight upper
  have ht : t = 0 ∨ t = 1 := by cases upper <;> simp [t, AnnulusEndpoint.endpointHeight]
  let q (j : I) : pantsProductBoundary := ⟨(pantsArc upper plus n j v, t), Or.inl (ht.imp_right Or.inl)⟩
  have hq (j : I) : placementHomeomorph p hp n (q j) = physicalArc p hp j upper plus n (1/2) v := by
    rw [show placementHomeomorph p hp n (q j) = _ from placed_end p hp n _ t ht]
    exact Subtype.ext (congrArg (physicalBar p hp) (pants_end p hp upper _ v hv).symm)
  rw [← hq 0, ← hq s, ambient_placed]
  apply congrArg (placementHomeomorph p hp n)
  exact Subtype.ext (Prod.ext (Subtype.ext (move_pantsArc n upper plus s v hv t ht)) rfl)

private theorem wall_turn (s : I) (upper : Bool) (v : Band) (hv : 0 ≤ v.val) :
    turn n s (wallParam upper v hv) = windingRate upper n * (positive s v.val - v.val) := by
  have hd : width ≠ 0 := by linarith [width_gt]
  have hf : positive s (width-v.val) = width-v.val := by
    have hh : 1/16 ≤ width-v.val := by linarith [width_gt, v.property.2]
    have h : 1/16 ≤ |width-v.val| := by rw [abs_of_nonneg (by linarith : 0 ≤ width-v.val)]; exact hh
    rw [(profile_far s h).2, max_eq_left (by linarith)]
  have he : width * (v.val / width) = v.val := by field_simp
  have he' : width * (1-(v.val / width)) = width-v.val := by rw [mul_sub, mul_one, he]
  unfold turn
  dsimp only
  cases upper
  · rw [show (wallParam false v hv).val = v.val / width from rfl, he, he', hf, sub_self, sub_zero]
    change 1 * _ * _ = -1 * _ * _
    ring
  · rw [show (wallParam true v hv).val = 1 - v.val / width from rfl, sub_sub_cancel, he, he', hf, sub_self, zero_sub]
    ring

private theorem turn_polar (s : I) (upper plus : Bool) (v : Band) (hv : 0 ≤ v.val) :
    Circle.exp (polar s upper plus n (1/2) v) =
      Circle.exp (turn n s (wallParam upper v hv)) * Circle.exp (polar 0 upper plus n (1/2) v) := by
  rw [← Circle.exp_add, wall_turn n s upper v hv, polar_initial, polar, negative_nonneg s hv,
    min_eq_right hv, max_eq_left hv]
  congr 1
  ring

private def wallQ (w : Circle) (t : I) : pantsProductBoundary := ⟨pantsAnnulus (w, t), Or.inr ⟨_, rfl⟩⟩

private theorem wall_placed (w : Circle) (t : I) :
    (placementHomeomorph p hp n (wallQ w t)).val = physicalBar p hp (outsideAnnulus p hp (outerWallTurn n (w, t))) := by
  change physicalBar p hp (boundarySurface p hp (boundaryTwist n _)) = _
  rw [wallQ, boundaryTwist_outer, boundarySurface_outer]

private theorem wall_moved (s : I) (w : Circle) (t : I) :
    modelAmbient n s (wallQ w t) = wallQ ((Circle.exp (turn n s t))*w) t := by
  apply Subtype.ext
  refine Prod.ext (Subtype.ext ?_) rfl
  change move n s t (2*(w : ℂ)) = 2*((Circle.exp (turn n s t)*w : Circle) : ℂ)
  have hh : ‖2*(w : ℂ)‖ = 2 := by simp
  rw [move, hh, aspect_outer, fade_outer, one_mul, angular_one, Circle.coe_mul]
  ring

private theorem ambient_wall (s : I) (upper plus : Bool) (v : Band) (hv : 0 ≤ v.val) :
    physicalAmbient p hp n s (physicalArc p hp 0 upper plus n (1/2) v) =
      physicalArc p hp s upper plus n (1/2) v := by
  let w := corePhase plus (1/2)
  let t := wallParam upper v hv
  let w' := Circle.exp (turn n s t) * w
  have hi : placementHomeomorph p hp n (wallQ w t) = physicalArc p hp 0 upper plus n (1/2) v := by
    apply Subtype.ext
    rw [wall_placed]
    have h : outerWallTurn n (w, t) = (Circle.exp (polar 0 upper plus n (1/2) v), t) :=
      Prod.ext (raw_outer_angle upper plus n (1/2) v hv).symm rfl
    rw [h]
    exact congrArg (physicalBar p hp) (outer_end p hp upper _ v hv).symm
  rw [← hi, ambient_placed, wall_moved]
  apply Subtype.ext
  rw [wall_placed]
  have he : outerWallTurn n (w', t) = (Circle.exp (polar s upper plus n (1/2) v), t) := by
    refine Prod.ext ?_ rfl
    rw [turn_polar n s upper plus v hv, raw_outer_angle upper plus n (1/2) v hv]
    change _ * (_ * w) = _ * (_ * w)
    ac_rfl
  rw [show outerWallTurn n (Circle.exp (turn n s t) * w, t) = _ from he]
  exact congrArg (physicalBar p hp) (outer_end p hp upper _ v hv).symm

/-- On each of the four original corner arcs the global marked isotopy is exactly the local rounding. -/
theorem physicalAmbient_arc (s : I) (upper plus : Bool) (v : Band) :
    physicalAmbient p hp n s (physicalArc p hp 0 upper plus n (1/2) v) =
      physicalArc p hp s upper plus n (1/2) v := by
  rcases le_total v.val 0 with h | h
  · exact ambient_pants p hp n s upper plus v h
  · exact ambient_wall p hp n s upper plus v h

private abbrev baseCorner := endPantsOnBoundary p hp 0 (Or.inl rfl) (loop upperCut)

private theorem corner_fixed (s : I) : physicalAmbient p hp n s (baseCorner p hp) = baseCorner p hp := by
  simpa only [(perimeterAccess p hp).target] using physicalAmbient_access p hp n s 1

/-- The oriented four-edge perimeter traced after the ambient deformation, with its old basepoint. -/
def roundedPerimeter (s : I) : Path (baseCorner p hp) (baseCorner p hp) where
  toFun t := physicalAmbient p hp n s (perimeter p hp n t)
  continuous_toFun := (physicalAmbient p hp n s).continuous.comp (perimeter p hp n).continuous
  source' := (congrArg (physicalAmbient p hp n s) (perimeter p hp n).source).trans (corner_fixed p hp n s)
  target' := (congrArg (physicalAmbient p hp n s) (perimeter p hp n).target).trans (corner_fixed p hp n s)

/-- The original four-edge loop and its final rounded traversal are homotopic relative to their common basepoint. -/
theorem roundedPerimeter_homotopic : (perimeter p hp n).Homotopic (roundedPerimeter p hp n 1) := by
  refine ⟨{
    toFun := fun q ↦ physicalAmbient p hp n q.1 (perimeter p hp n q.2)
    continuous_toFun := (physicalAmbient_cont p hp n).comp (f := fun q : I × I ↦ (q.1, perimeter p hp n q.2))
      (continuous_fst.prodMk ((perimeter p hp n).continuous.comp continuous_snd))
    map_zero_left := fun t ↦ physicalAmbient_initial p hp n _
    map_one_left := fun _ ↦ rfl
    prop' := ?_ }⟩
  rintro t x (rfl | rfl)
  · change physicalAmbient p hp n t (perimeter p hp n 0) = perimeter p hp n 0
    rw [(perimeter p hp n).source, corner_fixed]
  · change physicalAmbient p hp n t (perimeter p hp n 1) = perimeter p hp n 1
    rw [(perimeter p hp n).target, corner_fixed]

/-- At the preferred winding the rounded and based cuff reads the original boundary return. -/
theorem roundedPerimeter_preferred :
    PathGroup.conjPath (perimeterAccess p hp) (pathClass (roundedPerimeter p hp longitudeWinding 1)) =
      boundaryReturn p hp innerMeridianOne := by
  rw [← pathClass_eq (roundedPerimeter_homotopic p hp longitudeWinding), perimeter_preferred]

/-- Its image in the drilled satellite exterior is the meridian commutator with the inverse preferred longitude. -/
theorem roundedPerimeter_preferred_commutator :
    PathGroup.map (ContinuousMap.subtypeVal _) _
      (PathGroup.conjPath (perimeterAccess p hp) (pathClass (roundedPerimeter p hp longitudeWinding 1))) =
        ⁅endWord p hp 0 innerMeridianOne,
          (pathClass (peripheralLoop p hp (closingLoop longitudeWinding)))⁻¹⁆ := by
  rw [roundedPerimeter_preferred, boundaryReturn_preferred]

/-- Each rounded cuff carries the orientation of the original four-edge traversal. -/
def roundedCuff (s : I) : C(Circle, physicalExterior p hp) :=
  (ContinuousMap.subtypeVal _).comp ((physicalAmbient p hp n s).toContinuousMap.comp (perimeter p hp n).toCircle)

/-- The rounded traversal remains a closed embedded circle at every stage. -/
theorem roundedCuff_closed (s : I) : IsClosedEmbedding (roundedCuff p hp n s) := by
  apply (roundedCuff p hp n s).continuous.isClosedEmbedding
  apply Subtype.val_injective.comp
  apply (physicalAmbient p hp n s).injective.comp
  intro u v h
  exact (orientedCuff_closed p hp n).injective (congrArg Subtype.val h)

/-- The circle follows the transported based perimeter with its specified interval parameter. -/
theorem roundedCuff_unitToCircle (s t : I) :
    roundedCuff p hp n s (TauCeti.unitToCircle t) = (roundedPerimeter p hp n s t).val :=
  congrArg (fun z ↦ (physicalAmbient p hp n s z).val) (Path.toCircle_unitToCircle _ t)

/-- The ambient homeomorphism carries precisely the original geometric slit onto the rounded cuff. -/
theorem mem_roundedCuff_iff (s : I) (q : boundaryFaces p hp) :
    (physicalAmbient p hp n s q).val ∈ range (roundedCuff p hp n s) ↔ q.val ∈ range (cuff p hp n) := by
  rw [← orientedCuff_range]
  constructor
  · rintro ⟨u, h⟩
    exact ⟨u, congrArg Subtype.val ((physicalAmbient p hp n s).injective (Subtype.ext h))⟩
  · rintro ⟨u, h⟩
    exact ⟨u, congrArg (fun z ↦ (physicalAmbient p hp n s z).val) (Subtype.ext h)⟩

/-- Rounding induces a homeomorphism of cut surfaces and hence preserves the two strand components. -/
def cutHomeomorph (s : I) : cutBoundary p hp n ≃ₜ {q : boundaryFaces p hp | q.val ∉ range (roundedCuff p hp n s)} :=
  ((physicalAmbient p hp n s).image (cutBoundary p hp n)).trans (.setCongr (by
    ext q
    obtain ⟨x, rfl⟩ := (physicalAmbient p hp n s).surjective q
    rw [(physicalAmbient p hp n s).injective.mem_set_image]
    exact not_congr (mem_roundedCuff_iff p hp n s x).symm))

/-- The four native rounded graphs lie on the globally based, embedded cuff at every winding. -/
theorem physicalArc_mem_roundedCuff (s : I) (upper plus : Bool) (v : Band) :
    (physicalArc p hp s upper plus n (1/2) v).val ∈ range (roundedCuff p hp n s) := by
  have hi := physicalArc_initial_mem_cuff p hp upper plus n v
  rw [← orientedCuff_range] at hi
  obtain ⟨u, hu⟩ := hi
  refine ⟨u, ?_⟩
  rw [← physicalAmbient_arc p hp n s upper plus v]
  exact congrArg (fun z ↦ (physicalAmbient p hp n s z).val) (Subtype.ext hu)

end CornerRounding
end ExoticS4.KnotBar.Satellite.MarkedSatellite
