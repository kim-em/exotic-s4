module

public import ExoticS4.Paper.Manifold.ProductBarThetaBridge
import all ExoticS4.Paper.Manifold.ProductBarThetaBridge
import all ExoticS4.Paper.Manifold.ProductBarCore

/-!
# The compact theta pants of bar 45 (X l.1619–1624)

With transverse phase `m` near one the band has torus coordinates
`(m*d, m*d⁻¹)`. Its affine height determines the real part of `d`, and
`d` lies on the lower semicircle. Multiplying the torus coordinates
recovers `m²`, so the surface rectangle is embedded. The upper and
lower closed annuli meet it precisely on its opposite end intervals.
-/

public noncomputable section

open Set Topology Metric
open scoped unitInterval

namespace ExoticS4.KnotBar.ProductBar.ThetaBand

/-- Transverse parameter of the closed rectangle (X l.1620–1623). -/
abbrev Width := Icc (-(1 / 16 : ℝ)) (1 / 16)

private def phase (s : Width) : Circle :=
  ⟨⟨Real.sqrt (1 - s.val ^ 2), s.val⟩, mem_sphere_zero_iff_norm.mpr (by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hk : s.val ^ 2 ≤ (1/16 : ℝ) ^ 2 := sq_le_sq' s.property.1 s.property.2
    have hh := Real.sq_sqrt (by linarith : 0 ≤ 1 - s.val ^ 2)
    change Real.sqrt _ * _ + s.val * s.val = _
    nlinarith)⟩

private theorem phase_continuous : Continuous phase :=
  (Complex.equivRealProdCLM.symm.continuous.comp
    ((Real.continuous_sqrt.comp (continuous_const.sub (continuous_subtypeVal.pow 2))).prodMk
      continuous_subtypeVal)).subtype_mk _

/-- The transverse coordinate of the upper attaching arc (X l.1620–1623). -/
def attachmentParallel : Circle := ⟨⟨4/5, 3/5⟩, mem_sphere_zero_iff_norm.mpr (by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [Complex.sq_norm, Complex.normSq_apply]
  norm_num)⟩

private def foot (upper : Bool) (s : Width) := (if upper then phase s else (phase s)⁻¹) * attachmentParallel⁻¹

private def footHeight (upper : Bool) (s : Width) :=
  Real.sqrt (3/2 + 2 * (phase s : ℂ).re * (foot upper s : ℂ).re)

private def height (p : Width × I) := (1 - (p.2 : ℝ)) * footHeight true p.1 - (p.2 : ℝ) * footHeight false p.1

private def cosine (p : Width × I) :=
  (height p ^ 2 - 3/2) / (2 * (phase p.1 : ℂ).re)

private theorem phase_bounds (s : Width) : 15/16 ≤ (phase s : ℂ).re ∧ (phase s : ℂ).re ≤ 1 := by
  have hx : s.val ^ 2 ≤ (1/16 : ℝ) ^ 2 := sq_le_sq' s.property.1 s.property.2
  change 15/16 ≤ Real.sqrt _ ∧ Real.sqrt _ ≤ 1
  have h := Real.sq_sqrt (by linarith : 0 ≤ 1 - s.val ^ 2)
  constructor <;> nlinarith [Real.sqrt_nonneg (1 - s.val ^ 2), sq_nonneg s.val]

private theorem foot_bounds (u : Bool) (s : Width) :
    0 < (foot u s : ℂ).re ∧ (foot u s : ℂ).re ≤ 9/10 ∧ (foot u s : ℂ).im < 0 := by
  obtain ⟨ha, hb⟩ := phase_bounds s
  have ⟨hc, hd⟩ := s.property
  change - (1/16 : ℝ) ≤ s.val at hc
  change s.val ≤ 1/16 at hd
  cases u <;> simp only [foot, Bool.false_eq_true, ite_false, ite_true, Circle.coe_mul,
    Circle.coe_inv_eq_conj, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.mul_im]
  all_goals change _ < _ ∧ _ ≤ _ ∧ _ < _
  all_goals change 15/16 ≤ Real.sqrt (1 - s.val ^ 2) at ha
  all_goals change Real.sqrt (1 - s.val ^ 2) ≤ 1 at hb
  all_goals dsimp [phase, attachmentParallel]; constructor
  all_goals first | constructor <;> linarith | linarith

private theorem footHeight_sq (u : Bool) (s : Width) :
    footHeight u s ^ 2 = 3/2 + 2 * (phase s : ℂ).re * (foot u s : ℂ).re := by
  apply Real.sq_sqrt
  have ha : 0 < (phase s : ℂ).re := lt_of_lt_of_le (by norm_num) (phase_bounds s).1
  have hb := (foot_bounds u s).1
  positivity

private theorem footHeight_pos (u : Bool) (s : Width) : 0 < footHeight u s := by
  apply Real.sqrt_pos.mpr
  have ha : 0 < (phase s : ℂ).re := lt_of_lt_of_le (by norm_num) (phase_bounds s).1
  have hb := (foot_bounds u s).1
  positivity

private theorem cosine_compact (p : Width × I) :
    -(9/10 : ℝ) ≤ cosine p ∧ cosine p ≤ 9/10 := by
  have ha := (phase_bounds p.1).1
  have hd : 0 < 2 * (phase p.1 : ℂ).re := by linarith
  have ht := p.2.property
  change 0 ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 1 at ht
  have hl : -(footHeight false p.1) ≤ height p := by
    unfold height
    nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (footHeight_pos false p.1).le,
      mul_nonneg (sub_nonneg.mpr ht.2) (footHeight_pos true p.1).le]
  have hu : height p ≤ footHeight true p.1 := by
    unfold height
    nlinarith [mul_nonneg ht.1 (footHeight_pos true p.1).le, mul_nonneg ht.1 (footHeight_pos false p.1).le]
  have hb (u : Bool) : footHeight u p.1 ^ 2 ≤ 3/2 + 9/10 * (2 * (phase p.1 : ℂ).re) := by
    rw [footHeight_sq]
    linarith [mul_le_mul_of_nonneg_left (foot_bounds u p.1).2.1 hd.le]
  refine ⟨(le_div_iff₀ hd).mpr (by nlinarith [sq_nonneg (height p)]), (div_le_iff₀ hd).mpr ?_⟩
  by_cases h : 0 ≤ height p
  · linarith [pow_le_pow_left₀ h hu 2, hb true]
  · have hh := pow_le_pow_left₀ (neg_nonneg.mpr (le_of_not_ge h)) (neg_le.mp hl) 2
    nlinarith [hb false]

private theorem cosine_bounds (p : Width × I) : -1 < cosine p ∧ cosine p < 1 :=
  ⟨lt_of_lt_of_le (by norm_num) (cosine_compact p).1,
    lt_of_le_of_lt (cosine_compact p).2 (by norm_num)⟩

private def direction (p : Width × I) : Circle :=
  ⟨⟨cosine p, -Real.sqrt (1 - cosine p ^ 2)⟩, mem_sphere_zero_iff_norm.mpr (by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hb := cosine_bounds p
    have h := Real.sq_sqrt (sub_nonneg.mpr (by nlinarith [mul_pos (sub_pos.mpr hb.2) (sub_pos.mpr hb.1)] :
      cosine p ^ 2 ≤ 1))
    change cosine p * _ + -Real.sqrt _ * _ = _
    nlinarith)⟩

private def ambient (p : Width × I) : Ambient :=
  (((phase p.1) * direction p, (phase p.1) * (direction p)⁻¹), height p)

/-- The compact rectangle between the two distinct annular feet (X l.1620–1624). -/
def point (p : Width × I) : RoundedBoundary :=
  have h : coreEquation (ambient p) = 0 := by
    have hpos : 0 < 2 * (phase p.1 : ℂ).re := by linarith [(phase_bounds p.1).1]
    have hc := (div_mul_cancel₀ (height p ^ 2 - 3/2) hpos.ne')
    change cosine p * (2 * (phase p.1 : ℂ).re) = _ at hc
    simp only [coreEquation, ambient, torusRadiusSq, Circle.coe_mul, Circle.coe_inv_eq_conj,
      Complex.mul_re, Complex.conj_im, Complex.conj_re]
    change height p ^ 2 + 1/2 - (2 + ((phase p.1 : ℂ).re * cosine p - _) +
      ((phase p.1 : ℂ).re * cosine p - _)) = 0
    linarith [hc]
  ⟨⟨ambient p, h.le⟩, (Set.ext_iff.mp roundedCore_boundary _).mpr h⟩

private theorem height_cont : Continuous height := by
  have hF (u : Bool) : Continuous (foot u) := by
    cases u
    · exact phase_continuous.inv.mul continuous_const
    · exact phase_continuous.mul continuous_const
  have hH (u : Bool) : Continuous (footHeight u) := by
    unfold footHeight
    exact Real.continuous_sqrt.comp (continuous_const.add ((continuous_const.mul
      (Complex.continuous_re.comp (continuous_subtypeVal.comp phase_continuous))).mul
        (Complex.continuous_re.comp (continuous_subtypeVal.comp (hF u)))))
  unfold height
  exact ((continuous_const.sub (continuous_subtypeVal.comp continuous_snd)).mul
    ((hH true).comp continuous_fst)).sub ((continuous_subtypeVal.comp continuous_snd).mul
      ((hH false).comp continuous_fst))

private theorem point_continuous : Continuous point := by
  have hc : Continuous cosine := by
    apply Continuous.div₀ ((height_cont.pow 2).sub continuous_const)
      (continuous_const.mul (Complex.continuous_re.comp
        (continuous_subtypeVal.comp (phase_continuous.comp continuous_fst))))
    intro p
    change 2 * (phase p.1 : ℂ).re ≠ 0
    linarith [(phase_bounds p.1).1]
  have hd : Continuous direction := (Complex.equivRealProdCLM.symm.continuous.comp
    (hc.prodMk (Real.continuous_sqrt.comp (continuous_const.sub (hc.pow 2))).neg)).subtype_mk _
  have hm := phase_continuous.comp (continuous_fst : Continuous (Prod.fst : Width × I → _))
  exact ((((hm.mul hd).prodMk (hm.mul hd.inv)).prodMk height_cont).subtype_mk _).subtype_mk _

private theorem point_injective : Function.Injective point := by
  rintro ⟨s,t⟩ ⟨r,v⟩ h
  have hsq := congrArg (fun q : RoundedBoundary => q.val.val.1.1 * q.val.val.1.2) h
  change phase s * direction _ * (phase s * (direction _)⁻¹) =
    phase r * direction _ * (phase r * (direction _)⁻¹) at hsq
  have hh : (phase s : ℂ) ^ 2 = (phase r : ℂ) ^ 2 := by
    rw [← Circle.coe_pow, ← Circle.coe_pow]
    simp only [mul_mul_mul_comm (phase _) (direction _) (phase _) ((direction _)⁻¹),
      mul_inv_cancel, mul_one] at hsq
    exact congrArg (fun z : Circle => (z : ℂ)) (show phase s ^ 2 = phase r ^ 2 by simpa only [pow_two] using hsq)
  obtain he | he := sq_eq_sq_iff_eq_or_eq_neg.mp hh
  · have hsr : s = r := Subtype.ext (congrArg Complex.im he)
    subst r
    have ht := congrArg (fun q : RoundedBoundary => q.val.val.2) h
    change (1 - (t : ℝ)) * footHeight true s - (t : ℝ) * footHeight false s =
      (1 - (v : ℝ)) * footHeight true s - (v : ℝ) * footHeight false s at ht
    exact Prod.ext rfl (Subtype.ext (mul_right_cancel₀ (add_pos (footHeight_pos true s) (footHeight_pos false s)).ne'
      (show (t : ℝ) * (footHeight true s + footHeight false s) = (v : ℝ) * _ by linarith)))
  · have hn := congrArg Complex.re he
    rw [Complex.neg_re] at hn
    linarith [(phase_bounds s).1, (phase_bounds r).1]

/-- The band is embedded, including its four corners (X l.1620–1623). -/
theorem point_isEmbedding : IsEmbedding point :=
  (point_continuous.isClosedEmbedding point_injective).isEmbedding

private theorem direction_foot (u : Bool) (s : Width) :
    direction (s, if u then 0 else 1) = foot u s := by
  have hH : height (s, if u then 0 else 1) ^ 2 = footHeight u s ^ 2 := by
    cases u <;> simp [height]
  have hc : cosine (s, if u then 0 else 1) = (foot u s : ℂ).re := by
    unfold cosine
    rw [hH, footHeight_sq]
    have hr : (phase s : ℂ).re ≠ 0 := by linarith [(phase_bounds s).1]
    field_simp
    ring
  apply Circle.ext
  refine Complex.ext hc ?_
  change -Real.sqrt (1 - cosine _ ^ 2) = _
  rw [hc]
  have hn := Circle.normSq_coe (foot u s)
  rw [Complex.normSq_apply] at hn
  have hsq : 1 - (foot u s : ℂ).re ^ 2 = (foot u s : ℂ).im ^ 2 := by nlinarith
  rw [hsq, Real.sqrt_sq_eq_abs, abs_of_neg (foot_bounds u s).2.2, neg_neg]

/-- The upper foot lies on a fixed parallel of the horizontal self circle.
The lower foot lies on a fixed parallel of the vertical self circle (X l.1620–1624). -/
theorem feet (s : Width) :
    (point (s, 0)).val.val.1.2 = attachmentParallel ∧ (point (s, 1)).val.val.1.1 = attachmentParallel⁻¹ := by
  change phase s * (direction (s, 0))⁻¹ = attachmentParallel ∧ phase s * direction (s, 1) = attachmentParallel⁻¹
  rw [show direction (s, 0) = _ from direction_foot true s,
    show direction (s, 1) = _ from direction_foot false s]
  simp [foot, mul_comm]

private def ordinate (c : ℝ) := Real.sqrt (1 - c ^ 2)

private theorem ordinate_bounds {c : ℝ} (hc : -(9/10 : ℝ) ≤ c ∧ c ≤ 9/10) :
    2/5 < ordinate c ∧ ordinate c ^ 2 = 1 - c ^ 2 := by
  have hb := sq_le_sq' hc.1 hc.2
  have hs := Real.sq_sqrt (by linarith : 0 ≤ 1 - c ^ 2)
  refine ⟨?_, hs⟩
  unfold ordinate
  nlinarith [Real.sqrt_nonneg (1 - c ^ 2)]

private theorem ordered_re {c d a b' : ℝ} (hc : -(9/10 : ℝ) ≤ c ∧ c ≤ 9/10)
    (hd : -(9/10 : ℝ) ≤ d ∧ d ≤ 9/10) (ha : 15/16 ≤ a)
    (hb : -(1/16 : ℝ) ≤ b' ∧ b' ≤ 1/16) (hcd : c < d) :
    a*c + b'*ordinate c < a*d + b'*ordinate d := by
  obtain ⟨hC, sqC⟩ := ordinate_bounds hc
  obtain ⟨hD, sqD⟩ := ordinate_bounds hd
  have hK : 0 < a*(ordinate c + ordinate d) - b'*(d+c) := by
    have hab : |b'*(d+c)| ≤ (1/16 : ℝ) * (9/5) := by
      rw [abs_mul]
      exact mul_le_mul (abs_le.mpr hb) (abs_le.mpr ⟨by linarith [hc.1,hd.1], by linarith [hc.2,hd.2]⟩)
        (abs_nonneg _) (by norm_num)
    have haz := mul_le_mul ha (show 4/5 ≤ ordinate c + ordinate d by linarith)
      (by norm_num : (0:ℝ) ≤ 4/5) (by linarith : 0 ≤ a)
    linarith [(abs_le.mp hab).2]
  have he : (a*d+b'*ordinate d - (a*c+b'*ordinate c)) * (ordinate c+ordinate d) =
      (d-c)*(a*(ordinate c+ordinate d) - b'*(d+c)) := by
    linear_combination b' * sqD - b' * sqC
  exact sub_pos.mp (pos_of_mul_pos_left (he.symm ▸ mul_pos (sub_pos.mpr hcd) hK)
    (by linarith : 0 ≤ ordinate c + ordinate d))

private theorem cosine_lt_top (p : Width × I) (hh : 0 ≤ height p) (ht : 0 < (p.2 : ℝ)) :
    cosine p < cosine (p.1, 0) := by
  have h0 : height (p.1, 0) = footHeight true p.1 := by simp [height]
  have hl : height p < footHeight true p.1 := by
    unfold height
    nlinarith [mul_pos ht (footHeight_pos true p.1), mul_pos ht (footHeight_pos false p.1)]
  unfold cosine
  rw [h0]
  apply div_lt_div_of_pos_right _ (by linarith [(phase_bounds p.1).1])
  nlinarith [sq_lt_sq' (by linarith [footHeight_pos true p.1] : -(footHeight true p.1) < height p) hl]

private theorem cosine_lt_bottom (p : Width × I) (hh : height p ≤ 0) (ht : (p.2 : ℝ) < 1) :
    cosine p < cosine (p.1, 1) := by
  have h1 : height (p.1, 1) = -(footHeight false p.1) := by simp [height]
  have hl : -(footHeight false p.1) < height p := by
    unfold height
    nlinarith [mul_pos (sub_pos.mpr ht) (footHeight_pos true p.1), mul_pos (sub_pos.mpr ht) (footHeight_pos false p.1)]
  unfold cosine
  rw [h1, neg_sq]
  apply div_lt_div_of_pos_right _ (by linarith [(phase_bounds p.1).1])
  nlinarith [sq_lt_sq' hl (by linarith [footHeight_pos false p.1] : height p < footHeight false p.1)]

/-- Both angular coordinates along the entire embedded band avoid the
puncture cuts. This includes the two side paths and both feet (X l.1621–1624). -/
theorem avoids_cuts (p : Width × I) :
    (point p).val.val.1.1 ≠ -1 ∧ (point p).val.val.1.2 ≠ -1 := by
  have hl := (cosine_compact p).1
  have hr := (phase_bounds p.1).1
  constructor
  · intro he
    change phase p.1 * direction p = -1 at he
    have he' : direction p = -(phase p.1)⁻¹ := by
      rw [← inv_mul_cancel_left (phase p.1) (direction p), he, mul_neg_one]
    have hh := congrArg (fun z : Circle => (z : ℂ).re) he'
    simp only [Circle.coe_neg, Complex.neg_re, Circle.coe_inv_eq_conj, Complex.conj_re] at hh
    change cosine p = _ at hh
    linarith
  · intro he
    change phase p.1 * (direction p)⁻¹ = -1 at he
    have he' : (direction p)⁻¹ = -(phase p.1)⁻¹ := by
      rw [← inv_mul_cancel_left (phase p.1) ((direction p)⁻¹), he, mul_neg_one]
    have hh := congrArg (fun z : Circle => (z : ℂ).re) he'
    simp only [Circle.coe_neg, Complex.neg_re, Circle.coe_inv_eq_conj, Complex.conj_re] at hh
    change cosine p = _ at hh
    linarith

/-- The closed annuli around the upper and lower self curves used in
the band attachment (X l.1620–1624). -/
def annulus (upper : Bool) : Set RoundedBoundary :=
  if upper then {q | 0 ≤ q.val.val.2 ∧ 4/5 ≤ (q.val.val.1.2 : ℂ).re}
  else {q | q.val.val.2 ≤ 0 ∧ 4/5 ≤ (q.val.val.1.1 : ℂ).re}

private theorem v_re (p : Width × I) : ((point p).val.val.1.2 : ℂ).re =
    (phase p.1 : ℂ).re * cosine p + (-p.1.val) * ordinate (cosine p) := by
  change ((↑(phase p.1 * (direction p)⁻¹) : ℂ)).re = _
  simp only [Circle.coe_mul, Circle.coe_inv_eq_conj, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  change (phase p.1 : ℂ).re * cosine p - p.1.val * - -ordinate (cosine p) = _
  ring

private theorem u_re (p : Width × I) : ((point p).val.val.1.1 : ℂ).re =
    (phase p.1 : ℂ).re * cosine p + p.1.val * ordinate (cosine p) := by
  change ((↑(phase p.1 * direction p) : ℂ)).re = _
  rw [Circle.coe_mul, Complex.mul_re]
  change (phase p.1 : ℂ).re * cosine p - p.1.val * -ordinate (cosine p) = _
  ring

/-- The band meets either closed annulus exactly in the corresponding
foot, including the corners (X l.1620–1624). -/
theorem meets_annulus (p : Width × I) (u : Bool) :
    point p ∈ annulus u ↔ p.2 = (if u then 0 else 1) := by
  rcases p with ⟨s,t⟩
  cases u
  · change (height (s,t) ≤ 0 ∧ _ ≤ _) ↔ t = 1
    constructor
    · rintro ⟨hh, h⟩
      by_contra ht
      have ht' : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 (fun e => ht (Subtype.ext e))
      have hlt := ordered_re (cosine_compact (s,t)) (cosine_compact (s,1)) (phase_bounds s).1
        s.property (cosine_lt_bottom _ hh ht')
      rw [← u_re (s,t), ← u_re (s,1), (feet s).2] at hlt
      rw [Circle.coe_inv_eq_conj, Complex.conj_re] at hlt
      exact (not_lt_of_ge h) hlt
    · rintro rfl
      refine ⟨by simp [height, (footHeight_pos false s).le], ?_⟩
      rw [(feet s).2, Circle.coe_inv_eq_conj, Complex.conj_re]
      exact le_rfl
  · change (0 ≤ height (s,t) ∧ _ ≤ _) ↔ t = 0
    constructor
    · rintro ⟨hh, h⟩
      by_contra ht
      have ht' : (0 : ℝ) < t := lt_of_le_of_ne t.property.1 (fun e => ht (Subtype.ext e.symm))
      have hneg : -(1/16 : ℝ) ≤ -s.val ∧ -s.val ≤ 1/16 := by
        obtain ⟨hl, hr⟩ := s.property; exact ⟨neg_le_neg hr, neg_le.mp hl⟩
      have hlt := ordered_re (cosine_compact (s,t)) (cosine_compact (s,0)) (phase_bounds s).1
        hneg (cosine_lt_top _ hh ht')
      rw [← v_re (s,t), ← v_re (s,0), (feet s).1] at hlt
      exact (not_lt_of_ge h) hlt
    · rintro rfl
      exact ⟨by simp [height, (footHeight_pos true s).le], (feet s).1 ▸ le_rfl⟩

private def parallel (y : Icc (-(3/5 : ℝ)) (3/5)) : Circle :=
  ⟨⟨Real.sqrt (1 - y.val ^ 2), y.val⟩, mem_sphere_zero_iff_norm.mpr (by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hb := sq_le_sq' y.property.1 y.property.2
    have hs := Real.sq_sqrt (by linarith : 0 ≤ 1-y.val^2)
    change Real.sqrt _ * _ + y.val * y.val = _
    nlinarith)⟩

private theorem parallel_re (y : Icc (-(3/5 : ℝ)) (3/5)) : 4/5 ≤ (parallel y : ℂ).re := by
  have hb := sq_le_sq' y.property.1 y.property.2
  have hs := Real.sq_sqrt (by linarith : 0 ≤ 1-y.val^2)
  change 4/5 ≤ Real.sqrt _
  nlinarith [Real.sqrt_nonneg (1 - y.val^2)]

private theorem exists_parallel {v : Circle} (h : 4/5 ≤ (v : ℂ).re) :
    ∃ y, parallel y = v := by
  have hn := Circle.normSq_coe v
  rw [Complex.normSq_apply] at hn
  have hb : (v : ℂ).im ^ 2 ≤ (3/5 : ℝ)^2 := by nlinarith [sq_nonneg ((v : ℂ).re - 4/5)]
  let y : Icc (-(3/5 : ℝ)) (3/5) := ⟨(v : ℂ).im, abs_le_of_sq_le_sq' hb (by norm_num)⟩
  refine ⟨y, Circle.ext (Complex.ext ?_ rfl)⟩
  change Real.sqrt (1 - (v : ℂ).im ^ 2) = _
  rw [show 1-(v : ℂ).im^2=(v : ℂ).re^2 by nlinarith, Real.sqrt_sq (by linarith)]

/-- Product coordinates of either annulus (X l.1620–1623). -/
abbrev Strip := Circle × Icc (-(3/5 : ℝ)) (3/5)

private def liftStrip (u : Bool) (p : Strip) : RoundedBoundary :=
  let v := parallel p.2
  let q : Ambient := ((if u then (p.1, v) else (v, p.1)),
    (if u then 1 else -1) * Real.sqrt (3/2 + (p.1 : ℂ).re + (v : ℂ).re))
  have hs := Real.sq_sqrt (by linarith [re_ge_neg_one p.1, parallel_re p.2] :
    0 ≤ 3/2 + (p.1 : ℂ).re + (v : ℂ).re)
  have he : coreEquation q = 0 := by
    cases u <;> simp only [q, ite_true, Bool.false_eq_true, ite_false, coreEquation, torusRadiusSq,
      one_mul, neg_one_mul, neg_sq, hs] <;> ring
  ⟨⟨q, he.le⟩, (Set.ext_iff.mp roundedCore_boundary _).mpr he⟩

private theorem liftStrip_continuous (u : Bool) : Continuous (liftStrip u) := by
  have hp : Continuous parallel := (Complex.equivRealProdCLM.symm.continuous.comp
    ((Real.continuous_sqrt.comp (continuous_const.sub (continuous_subtypeVal.pow 2))).prodMk
      continuous_subtypeVal)).subtype_mk _
  have hv := hp.comp (continuous_snd : Continuous (Prod.snd : Strip → _))
  have ht : Continuous (fun p : Strip => Real.sqrt (3/2 + (p.1 : ℂ).re + (parallel p.2 : ℂ).re)) :=
    Real.continuous_sqrt.comp ((continuous_const.add (Complex.continuous_re.comp
      (continuous_subtypeVal.comp continuous_fst))).add
        (Complex.continuous_re.comp (continuous_subtypeVal.comp hv)))
  cases u
  · exact (((hv.prodMk continuous_fst).prodMk (continuous_const.mul ht)).subtype_mk _).subtype_mk _
  · exact (((continuous_fst.prodMk hv).prodMk (continuous_const.mul ht)).subtype_mk _).subtype_mk _

private theorem liftStrip_range (u : Bool) : range (liftStrip u) = annulus u := by
  ext q
  constructor
  · rintro ⟨p, rfl⟩
    cases u
    · exact ⟨mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Real.sqrt_nonneg _), parallel_re _⟩
    · exact ⟨mul_nonneg zero_le_one (Real.sqrt_nonneg _), parallel_re _⟩
  · intro h
    have hh := height_sq q
    change q.val.val.2^2 = 2 + (q.val.val.1.1 : ℂ).re + (q.val.val.1.2 : ℂ).re - 1/2 at hh
    cases u
    · obtain ⟨hs, hr⟩ := h
      obtain ⟨y, hy⟩ := exists_parallel hr
      refine ⟨(q.val.val.1.2, y), Subtype.ext (Subtype.ext (Prod.ext (Prod.ext hy rfl) ?_))⟩
      change -1 * Real.sqrt (3/2 + _ + (parallel y : ℂ).re) = _
      rw [hy, show 3/2 + (q.val.val.1.2 : ℂ).re + (q.val.val.1.1 : ℂ).re = q.val.val.2^2 by linarith,
        Real.sqrt_sq_eq_abs, abs_of_nonpos hs, neg_one_mul, neg_neg]
    · obtain ⟨hs, hr⟩ := h
      obtain ⟨y, hy⟩ := exists_parallel hr
      refine ⟨(q.val.val.1.1, y), Subtype.ext (Subtype.ext (Prod.ext (Prod.ext rfl hy) ?_))⟩
      change 1 * Real.sqrt (3/2 + _ + (parallel y : ℂ).re) = _
      rw [hy, show 3/2 + (q.val.val.1.1 : ℂ).re + (q.val.val.1.2 : ℂ).re = q.val.val.2^2 by linarith,
        Real.sqrt_sq hs, one_mul]

/-- Both subsets used for attachment are genuine closed annuli on the
rounded surface, with the free circle in the longitude coordinate (X l.1620–1623). -/
def annulusHomeomorph (u : Bool) : Strip ≃ₜ annulus u :=
  let inj : Function.Injective (liftStrip u) := fun p q h => by
    have he := congrArg (fun w : RoundedBoundary => w.val.val.1) h
    cases u
    · exact Prod.ext (congrArg (fun v : Circle × Circle => v.2) he)
        (Subtype.ext (congrArg (fun v : Circle × Circle => (v.1 : ℂ).im) he))
    · exact Prod.ext (congrArg (fun v : Circle × Circle => v.1) he)
        (Subtype.ext (congrArg (fun v : Circle × Circle => (v.2 : ℂ).im) he))
  ((liftStrip_continuous u).isClosedEmbedding inj).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (liftStrip_range u))

/-- Midpoint of the selected transverse interval. -/
def mid : Width := ⟨0, by norm_num⟩

private theorem phase_mid : phase mid = 1 := by
  apply Circle.ext
  apply Complex.ext <;> norm_num [phase, mid]

/-- The center line of the attached rectangle is literally a subarc of the
based bridge used to read the difference word (X l.1621–1624). -/
theorem center_mem_bridge (t : I) : point (mid,t) ∈ range thetaBridge := by
  let p : Width × I := (mid,t)
  let T := height p
  let R := Real.sqrt (7/2)
  have hR : 0 < R := Real.sqrt_pos.mpr (by norm_num)
  have hR2 : R ^ 2 = 7 / 2 := Real.sq_sqrt (by norm_num)
  have hxy : (point p).val.val.1 = (direction p, (direction p)⁻¹) := by
    change (phase mid * _, phase mid * _) = _
    simp [phase_mid]
  have hbound := height_sq (point p)
  rw [hxy] at hbound
  change T ^ 2 = 2 + (direction p : ℂ).re + (↑((direction p)⁻¹) : ℂ).re - 1/2 at hbound
  rw [Circle.coe_inv_eq_conj, Complex.conj_re] at hbound
  have hr := Complex.re_le_norm (direction p : ℂ)
  rw [Circle.norm_coe] at hr
  have hb : -R ≤ T ∧ T ≤ R := abs_le_of_sq_le_sq' (by linarith) hR.le
  let θ := Real.arccos (T/R)
  let j : I := ⟨θ/Real.pi, div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le,
    (div_le_one Real.pi_pos).mpr (Real.arccos_le_pi _)⟩
  have hθ : Real.pi * (j : ℝ) = θ := by dsimp [j]; field_simp
  have hc : Real.cos θ = T/R := Real.cos_arccos ((le_div_iff₀ hR).mpr (by linarith [hb.1]))
    ((div_le_one hR).mpr hb.2)
  have ht : (thetaBridge j).val.val.2 = T := by
    change R * Real.cos (Real.pi * (j : ℝ)) = _
    rw [hθ, hc]; field_simp
  have hqr := height_sq (thetaBridge j)
  rw [ht] at hqr
  change T^2 = 2 + (bridgeCircle j : ℂ).re + (↑((bridgeCircle j)⁻¹) : ℂ).re - 1/2 at hqr
  rw [Circle.coe_inv_eq_conj, Complex.conj_re] at hqr
  have hre : (bridgeCircle j : ℂ).re = (direction p : ℂ).re := by linarith
  have hi : (bridgeCircle j : ℂ).im ≤ 0 := by
    change -(Real.sqrt (7/4) * Real.sin (Real.pi * (j : ℝ)) * Real.sqrt _) ≤ 0
    apply neg_nonpos.mpr
    exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
      (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le j.property.1)
        (mul_le_of_le_one_right Real.pi_pos.le j.property.2))) (Real.sqrt_nonneg _)
  have him : (direction p : ℂ).im ≤ 0 := neg_nonpos.mpr (Real.sqrt_nonneg _)
  have hcir : bridgeCircle j = direction p := by
    apply Circle.ext
    refine Complex.ext hre ?_
    have ha := Circle.normSq_coe (bridgeCircle j)
    have hd := Circle.normSq_coe (direction p)
    rw [Complex.normSq_apply, hre] at ha
    rw [Complex.normSq_apply] at hd
    nlinarith [sq_nonneg ((bridgeCircle j : ℂ).im - (direction p : ℂ).im)]
  refine ⟨j, Subtype.ext (Subtype.ext (Prod.ext ?_ ht))⟩
  rw [hxy]
  exact Prod.ext hcir (congrArg Inv.inv hcir)

/-- The closed annuli used in the construction are disjoint (X l.1620–1623). -/
theorem annuli_disjoint : Disjoint (annulus true) (annulus false) := by
  refine disjoint_left.mpr fun q ht hb => ?_
  obtain ⟨ht, hv⟩ := ht
  obtain ⟨hb, hu⟩ := hb
  have he := height_sq q
  change q.val.val.2 ^ 2 = 2 + (q.val.val.1.1 : ℂ).re + (q.val.val.1.2 : ℂ).re - 1/2 at he
  rw [hb.antisymm ht] at he
  norm_num at he
  linarith

/-- The new compact pants is the union of the two closed annuli with the
rectangle attached along its two distinct feet (X l.1620–1624). -/
def pants : Set RoundedBoundary := annulus true ∪ annulus false ∪ range point

/-- The disjoint union of the two annulus charts and the closed rectangle
maps onto the actual compact surface subset (X l.1620–1624). -/
def attach : Strip ⊕ (Strip ⊕ (Width × I)) → pants :=
  Sum.elim (fun p => ⟨liftStrip true p, Or.inl (Or.inl ((liftStrip_range true) ▸ mem_range_self p))⟩)
    (Sum.elim (fun p => ⟨liftStrip false p, Or.inl (Or.inr ((liftStrip_range false) ▸ mem_range_self p))⟩)
      (fun p => ⟨point p, Or.inr (mem_range_self p)⟩))

/-- The subspace topology is the quotient topology for attaching the two
feet. The identifications are exactly those in `meets_annulus`, since the
two annuli are disjoint and each piece embeds (X l.1620–1624). -/
theorem attach_isQuotientMap : IsQuotientMap attach := by
  have hc : Continuous attach := continuous_sum_dom.mpr
    ⟨(liftStrip_continuous true).subtype_mk _, continuous_sum_dom.mpr
      ⟨(liftStrip_continuous false).subtype_mk _, point_continuous.subtype_mk _⟩⟩
  apply hc.isClosedMap.isQuotientMap hc
  rintro ⟨q, (hu | hl) | hb⟩
  · obtain ⟨p, rfl⟩ := (liftStrip_range true).symm ▸ hu
    exact ⟨Sum.inl p, rfl⟩
  · obtain ⟨p, rfl⟩ := (liftStrip_range false).symm ▸ hl
    exact ⟨Sum.inr (Sum.inl p), rfl⟩
  · obtain ⟨p, rfl⟩ := hb
    exact ⟨Sum.inr (Sum.inr p), rfl⟩

end ExoticS4.KnotBar.ProductBar.ThetaBand
