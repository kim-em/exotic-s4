import ExoticS4.Paper.Manifold.KnotBarHexagonCoordinates
import ExoticS4.Paper.Manifold.SmoothPlanarHandlebody

/-!
# A local regular-level rounding of the C7 central hexagon

The upper-side factors vanish on the three face-disk sides of the fixed
hexagon. A flat height function rounds their junctions with both horizontal
faces. The three lower-side equations retain the peripheral labels
(X 1489–1496). Ambient smoothness of the original sphere realization and
the global exterior comparison remain separate constructions.
-/

open TauCeti Set Topology Function
open scoped Manifold ContDiff unitInterval

noncomputable section
namespace ExoticS4.KnotBar.Pants

/-- Product of the three face-disk side equations (X 1489–1496). -/
def centralHexagonPlanar (q : ℝ × ℝ) : ℝ :=
  (3 / 4 - q.1) * (3 / 4 - q.2) * (q.1 + q.2 - 1 / 4)

/-- The local rounding retains vertical sectors at the face-disk sides
and rounds their junctions with the horizontal faces (X 1489–1496). -/
def centralHexagonEquation (x : (ℝ × ℝ) × ℝ) : ℝ :=
  expNegInvGlue (x.2 ^ 2 - 1) - centralHexagonPlanar x.1

/-- Smoothness holds in the original affine ambient coordinates
(X 1489–1496). -/
theorem centralHexagonPlanar_smooth : ContDiff ℝ ∞ centralHexagonPlanar := by
  fun_prop [centralHexagonPlanar]

/-- The rounding equation is smooth across the flat junctions
(X 1489–1496). -/
theorem centralHexagonEquation_smooth : ContDiff ℝ ∞ centralHexagonEquation :=
  (expNegInvGlue.contDiff.comp ((contDiff_snd.pow 2).sub contDiff_const)).sub
    (centralHexagonPlanar_smooth.comp contDiff_fst)

private theorem regular_neg_fst (q : ℝ × ℝ) :
    IsRegularPoint 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) (fun p : ℝ × ℝ => 3 / 4 - p.1) q := by
  have hd : HasDerivAt ((fun p : ℝ × ℝ => 3 / 4 - p.1) ∘
      fun s : ℝ => (s, q.2)) (-1) q.1 := (hasDerivAt_id q.1).const_sub _
  exact (isRegularPoint_iff.mpr
    ((hd.isInvertible_mfderiv (by norm_num)).surjective)).of_comp
      ((contDiff_const.sub contDiff_fst).contMDiff.mdifferentiableAt
        (n := ∞) (by simp))
      ((contDiff_id.prodMk contDiff_const).contMDiff.mdifferentiableAt
        (n := ∞) (by simp))

private theorem regular_neg_snd (q : ℝ × ℝ) :
    IsRegularPoint 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) (fun p : ℝ × ℝ => 3 / 4 - p.2) q := by
  have hd : HasDerivAt ((fun p : ℝ × ℝ => 3 / 4 - p.2) ∘
      fun s : ℝ => (q.1, s)) (-1) q.2 := (hasDerivAt_id q.2).const_sub _
  exact (isRegularPoint_iff.mpr
    ((hd.isInvertible_mfderiv (by norm_num)).surjective)).of_comp
      ((contDiff_const.sub contDiff_snd).contMDiff.mdifferentiableAt
        (n := ∞) (by simp))
      ((contDiff_const.prodMk contDiff_id).contMDiff.mdifferentiableAt
        (n := ∞) (by simp))

private theorem regular_sum (q : ℝ × ℝ) :
    IsRegularPoint 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) (fun p : ℝ × ℝ => p.1 + p.2 - 1 / 4) q := by
  have hd : HasDerivAt ((fun p : ℝ × ℝ => p.1 + p.2 - 1 / 4) ∘
      fun s : ℝ => (s, q.2)) 1 q.1 := ((hasDerivAt_id q.1).add_const _).sub_const _
  exact (isRegularPoint_iff.mpr
    ((hd.isInvertible_mfderiv one_ne_zero).surjective)).of_comp
      (((contDiff_fst.add contDiff_snd).sub contDiff_const).contMDiff.mdifferentiableAt
        (n := ∞) (by simp))
      ((contDiff_id.prodMk contDiff_const).contMDiff.mdifferentiableAt
        (n := ∞) (by simp))

/-- The planar factor is nonnegative on the whole closed hexagon
(X 1489–1496). -/
theorem centralHexagonPlanar_nonneg (q : centralHexagon) :
    0 ≤ centralHexagonPlanar q.val := by
  exact mul_nonneg (mul_nonneg (sub_nonneg.mpr q.property.1.2)
    (sub_nonneg.mpr q.property.2.1.2)) (by linarith [q.property.2.2.2])

/-- The zero set consists of exactly the three face-disk sides
(X 1489–1496). -/
theorem centralHexagonPlanar_zero_iff (q : ℝ × ℝ) :
    centralHexagonPlanar q = 0 ↔
      ∃ j : Fin 3, (![q.1, q.2, 1 - q.1 - q.2] : Fin 3 → ℝ) j = 3 / 4 := by
  simp only [centralHexagonPlanar, mul_eq_zero, sub_eq_zero, Fin.exists_fin_succ,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_fin_one,
    IsEmpty.exists_iff, or_false]
  grind

/-- The planar factor stays below the height transition's limiting value
uniformly on the closed hexagon (X 1489–1496). -/
theorem centralHexagonPlanar_lt_half (q : centralHexagon) :
    centralHexagonPlanar q.val < 1 / 2 := by
  have hab : (3 / 4 - q.val.1) * (3 / 4 - q.val.2) ≤ (3 / 4 : ℝ) * (3 / 4) :=
    mul_le_mul (by linarith [q.property.1.1]) (by linarith [q.property.2.1.1])
      (by linarith [q.property.2.1.2]) (by norm_num)
  exact lt_of_le_of_lt (mul_le_mul hab (show q.val.1 + q.val.2 - 1 / 4 ≤ 3 / 4 from
    by linarith [q.property.2.2.1])
    (by linarith [q.property.2.2.2]) (by norm_num)) (by norm_num)

/-- The three face-disk sides have no intersections in the closed
central hexagon, so their product has a nonzero derivative at its zeros
(X 1489–1496). -/
theorem centralHexagonPlanar_regular (q : centralHexagon)
    (hq : centralHexagonPlanar q.val = 0) :
    IsRegularPoint 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) centralHexagonPlanar q.val := by
  rcases mul_eq_zero.mp hq with hab | hc
  · rcases mul_eq_zero.mp hab with ha | hb
    · convert
        ExoticS4.Movie.regularPoint_mul_of_zero
          (f := fun p : ℝ × ℝ => 3 / 4 - p.1)
          (q := fun p : ℝ × ℝ => (3 / 4 - p.2) * (p.1 + p.2 - 1 / 4))
          ((contDiff_const.sub contDiff_fst).contMDiff q.val)
          ((show ContDiff ℝ ∞ (fun p : ℝ × ℝ =>
            (3 / 4 - p.2) * (p.1 + p.2 - 1 / 4)) from by fun_prop).contMDiff q.val)
          ha (mul_ne_zero (ne_of_gt (by linarith [q.property.2.2.1]))
            (ne_of_gt (by linarith [q.property.2.1.1]))) (regular_neg_fst q.val) using 1
      exact funext fun p => mul_assoc _ _ _
    · convert ExoticS4.Movie.regularPoint_mul_of_zero
        (f := fun p : ℝ × ℝ => 3 / 4 - p.2)
        (q := fun p : ℝ × ℝ => (3 / 4 - p.1) * (p.1 + p.2 - 1 / 4))
        ((contDiff_const.sub contDiff_snd).contMDiff q.val)
        ((show ContDiff ℝ ∞ (fun p : ℝ × ℝ =>
          (3 / 4 - p.1) * (p.1 + p.2 - 1 / 4)) from by fun_prop).contMDiff q.val)
        hb (mul_ne_zero (ne_of_gt (by linarith [q.property.2.2.1]))
          (ne_of_gt (by linarith [q.property.1.1]))) (regular_neg_snd q.val) using 1
      exact funext fun p => (mul_assoc _ _ _).trans (mul_left_comm _ _ _)
  · convert ExoticS4.Movie.regularPoint_mul_of_zero
      (f := fun p : ℝ × ℝ => p.1 + p.2 - 1 / 4)
      (q := fun p : ℝ × ℝ => (3 / 4 - p.1) * (3 / 4 - p.2))
      (((contDiff_fst.add contDiff_snd).sub contDiff_const).contMDiff q.val)
      ((show ContDiff ℝ ∞ (fun p : ℝ × ℝ =>
        (3 / 4 - p.1) * (3 / 4 - p.2)) from by fun_prop).contMDiff q.val)
      hc (mul_ne_zero (ne_of_gt (by linarith [q.property.2.1.1]))
        (ne_of_gt (by linarith [q.property.1.1]))) (regular_sum q.val) using 1
    exact funext fun p => mul_comm _ _

private theorem negPlanar_regular (q : centralHexagon)
    (hq : centralHexagonPlanar q.val = 0) :
    IsRegularPoint 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) (fun p => -centralHexagonPlanar p) q.val := by
  convert ExoticS4.Movie.regularPoint_mul_of_zero
    (q := fun _ : ℝ × ℝ => (-1 : ℝ))
    (centralHexagonPlanar_smooth.contMDiff q.val) contMDiffAt_const hq
    (by norm_num) (centralHexagonPlanar_regular q hq) using 1
  exact funext fun p => (mul_neg_one _).symm

/-- All zeros over the closed hexagon are regular, also at the flat
junctions where the height derivative vanishes (X 1489–1496). -/
theorem centralHexagonEquation_regular (q : centralHexagon) (t : ℝ)
    (he : centralHexagonEquation (q.val, t) = 0) :
    IsRegularPoint 𝓘(ℝ, (ℝ × ℝ) × ℝ) 𝓘(ℝ) centralHexagonEquation (q.val, t) := by
  by_cases ht : t ^ 2 - 1 ≤ 0
  · have hp : centralHexagonPlanar q.val = 0 := by
      simpa only [centralHexagonEquation, expNegInvGlue.zero_of_nonpos ht,
        zero_sub, neg_eq_zero] using he
    have hr : IsRegularPoint 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ)
        (centralHexagonEquation ∘ fun p : ℝ × ℝ => (p, t)) q.val := by
      simpa only [Function.comp_def, centralHexagonEquation,
        expNegInvGlue.zero_of_nonpos ht, zero_sub] using negPlanar_regular q hp
    exact hr.of_comp
      (centralHexagonEquation_smooth.contMDiff.mdifferentiableAt (n := ∞) (by simp))
      ((contDiff_id.prodMk contDiff_const).contMDiff.mdifferentiableAt (n := ∞) (by simp))
  · have hdg (v : ℝ) : HasDerivAt expNegInvGlue (v⁻¹ ^ 2 * expNegInvGlue v) v := by
      simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (1 : Polynomial ℝ) v
    have hdt : HasDerivAt (centralHexagonEquation ∘ fun s : ℝ => (q.val, s))
        (((t ^ 2 - 1)⁻¹ ^ 2 * expNegInvGlue (t ^ 2 - 1)) * (2 * t)) t := by
      simpa [centralHexagonEquation, Function.comp_def] using
        (((hdg _).comp t (((hasDerivAt_id t).pow 2).sub_const 1)).sub_const
          (centralHexagonPlanar q.val))
    have hr : IsRegularPoint 𝓘(ℝ) 𝓘(ℝ)
        (centralHexagonEquation ∘ fun s : ℝ => (q.val, s)) t :=
      isRegularPoint_iff.mpr ((hdt.isInvertible_mfderiv (mul_ne_zero
        (mul_ne_zero (pow_ne_zero _ (inv_ne_zero (lt_of_not_ge ht).ne'))
          (expNegInvGlue.pos_of_pos (lt_of_not_ge ht)).ne')
        (mul_ne_zero (by norm_num) (by nlinarith)))).surjective)
    exact hr.of_comp
      (centralHexagonEquation_smooth.contMDiff.mdifferentiableAt (n := ∞) (by simp))
      ((contDiff_const.prodMk contDiff_id).contMDiff.mdifferentiableAt (n := ∞) (by simp))

/-- Compactness includes all six closed sides of the central hexagon
(X 1489–1496). -/
theorem isCompact_centralHexagon : IsCompact centralHexagon := by
  exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
    (((isClosed_Icc.preimage continuous_fst).inter
      ((isClosed_Icc.preimage continuous_snd).inter
        (isClosed_Icc.preimage ((continuous_const.sub continuous_fst).sub continuous_snd)))))
    (fun q h => ⟨h.1, h.2.1⟩)

private instance : CompactSpace centralHexagon :=
  isCompact_iff_compactSpace.mp isCompact_centralHexagon

private theorem height_bound (q : centralHexagon) (t : ℝ)
    (h : centralHexagonEquation (q.val, t) ≤ 0) : t ∈ Icc (-2 : ℝ) 2 := by
  have he : t ^ 2 - 1 < 3 := lt_of_not_ge fun hn =>
    (not_lt_of_ge ((expNegInvGlue.monotone hn).trans (sub_nonpos.mp h)))
      ((centralHexagonPlanar_lt_half q).trans (show 1 / 2 < expNegInvGlue 3 from by
        norm_num [expNegInvGlue]
        linarith [Real.add_one_le_exp (-(1 : ℝ) / 3)]))
  exact ⟨by nlinarith [sq_nonneg (t + 2)], by nlinarith [sq_nonneg (t - 2)]⟩

private theorem reaches (q : centralHexagon) :
    ∃ t ∈ Icc (1 : ℝ) 2,
      expNegInvGlue (t ^ 2 - 1) = centralHexagonPlanar q.val := by
  refine intermediate_value_Icc (show (1 : ℝ) ≤ 2 by norm_num)
    ((expNegInvGlue.contDiff (n := 1)).continuous.comp (by fun_prop)).continuousOn ⟨?_, ?_⟩
  · simpa using centralHexagonPlanar_nonneg q
  · norm_num [Function.comp_def, expNegInvGlue]
    linarith [centralHexagonPlanar_lt_half q, Real.add_one_le_exp (-(1 : ℝ) / 3)]

private def HexagonUpperFace : Set (centralHexagon × ℝ) :=
  {p | centralHexagonEquation (p.1.val, p.2) = 0 ∧ 1 ≤ p.2}

private instance : CompactSpace HexagonUpperFace :=
  isCompact_iff_compactSpace.mp
    ((isCompact_univ.prod (isCompact_Icc (a := (1 : ℝ)) (b := 2))).of_isClosed_subset
      ((isClosed_eq (centralHexagonEquation_smooth.continuous.comp
        ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd))
        continuous_const).inter (isClosed_le continuous_const continuous_snd))
      (fun p h => ⟨mem_univ _, h.2, (height_bound p.1 p.2 h.1.le).2⟩))

private def hexagonUpperProjection (p : HexagonUpperFace) : centralHexagon := p.val.1

private theorem continuous_hexagonUpperProjection : Continuous hexagonUpperProjection :=
  continuous_fst.comp continuous_subtypeVal

private theorem hexagonUpperProjection_surjective : Surjective hexagonUpperProjection := by
  rintro q
  exact let ⟨t, ht, he⟩ := reaches q
    ⟨⟨(q, t), sub_eq_zero.mpr he, ht.1⟩, rfl⟩

private theorem glue_strict : StrictMonoOn expNegInvGlue (Ici 0) := by
  intro a ha b hb hab
  change (0 : ℝ) ≤ a at ha
  rcases eq_or_lt_of_le ha with rfl | ha
  · simpa using expNegInvGlue.pos_of_pos hab
  · simp only [expNegInvGlue, ite_eq_right ha.not_ge, ite_eq_right (ha.trans hab).not_ge]
    exact Real.exp_lt_exp.mpr (neg_lt_neg ((inv_lt_inv₀ (ha.trans hab) ha).mpr hab))

private theorem hexagonUpperProjection_injective : Injective hexagonUpperProjection := by
  rintro ⟨⟨q, t⟩, ht⟩ ⟨⟨w, u⟩, hu⟩ he
  change q = w at he
  subst w
  have hsq : t ^ 2 - 1 = u ^ 2 - 1 := glue_strict.injOn
    (show t ^ 2 - 1 ∈ Ici (0 : ℝ) from by
      change 0 ≤ t ^ 2 - 1
      nlinarith [show 1 ≤ t from ht.2])
    (show u ^ 2 - 1 ∈ Ici (0 : ℝ) from by
      change 0 ≤ u ^ 2 - 1
      nlinarith [show 1 ≤ u from hu.2])
    ((sub_eq_zero.mp ht.1).trans (sub_eq_zero.mp hu.1).symm)
  exact Subtype.ext (Prod.ext rfl (by nlinarith [ht.2, hu.2]))

private def hexagonUpperHomeomorph : HexagonUpperFace ≃ₜ centralHexagon :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective hexagonUpperProjection
      ⟨hexagonUpperProjection_injective, hexagonUpperProjection_surjective⟩)
    continuous_hexagonUpperProjection

/-- The unique upper rounded height over each point, including all six
sides of the closed hexagon (X 1489–1496). -/
def centralHexagonHeight (q : centralHexagon) : ℝ :=
  (hexagonUpperHomeomorph.symm q).val.2

/-- The local rounding has continuous positive height through the junctions
with all three vertical sectors (X 1489–1496). -/
theorem continuous_centralHexagonHeight : Continuous centralHexagonHeight :=
  (continuous_snd.comp continuous_subtypeVal).comp hexagonUpperHomeomorph.symm.continuous

/-- No interval fibre is collapsed by the local rounding (X 1489–1496). -/
theorem one_le_centralHexagonHeight (q : centralHexagon) : 1 ≤ centralHexagonHeight q :=
  (hexagonUpperHomeomorph.symm q).property.2

/-- The constructed height solves the original smooth equation
(X 1489–1496). -/
theorem centralHexagonHeight_equation (q : centralHexagon) :
    expNegInvGlue (centralHexagonHeight q ^ 2 - 1) = centralHexagonPlanar q.val :=
  (sub_eq_zero.mp (hexagonUpperHomeomorph.symm q).property.1).trans
    (congrArg (fun p : centralHexagon => centralHexagonPlanar p.val)
      (hexagonUpperHomeomorph.apply_symm_apply q))

/-- The height is exactly one on the retained face-disk sectors
(X 1489–1496). -/
theorem centralHexagonHeight_eq_one_iff (q : centralHexagon) :
    centralHexagonHeight q = 1 ↔ centralHexagonPlanar q.val = 0 := by
  rw [← centralHexagonHeight_equation, expNegInvGlue.zero_iff_nonpos]
  constructor
  all_goals exact fun h => by nlinarith [one_le_centralHexagonHeight q]

/-- The whole rounded central region, with its three labelled peripheral
cuts retained (X 1489–1496). -/
def centralHexagonRounded : Set (centralHexagon × ℝ) :=
  {p | centralHexagonEquation (p.1.val, p.2) = 0}

/-- Rescale height without changing any planar coordinate
(X 1489–1496). -/
def centralHexagonRescale (p : centralHexagon × I) : centralHexagon × ℝ :=
  (p.1, (2 * (p.2 : ℝ) - 1) * centralHexagonHeight p.1)

/-- The rescaling is continuous on all closed faces and sectors
(X 1489–1496). -/
theorem continuous_centralHexagonRescale : Continuous centralHexagonRescale :=
  continuous_fst.prodMk
    (((continuous_const.mul (continuous_subtypeVal.comp continuous_snd)).sub continuous_const).mul
      (continuous_centralHexagonHeight.comp continuous_fst))

private theorem interval_endpoints_iff (s : I) :
    |2 * (s : ℝ) - 1| = 1 ↔ s = 0 ∨ s = 1 := by
  rw [abs_eq (zero_le_one : (0 : ℝ) ≤ 1)]
  simp only [Subtype.ext_iff]
  change (2 * (s : ℝ) - 1 = 1 ∨ 2 * (s : ℝ) - 1 = -1) ↔ (s : ℝ) = 0 ∨ (s : ℝ) = 1
  grind

/-- The rounded central region has exactly two curved faces and the
three retained vertical sectors (X 1489–1496). -/
theorem centralHexagonEquation_zero_iff (q : centralHexagon) (t : ℝ) :
    centralHexagonEquation (q.val, t) = 0 ↔
      |t| = centralHexagonHeight q ∨ centralHexagonPlanar q.val = 0 ∧ |t| ≤ 1 := by
  constructor
  · intro he
    by_cases hp : centralHexagonPlanar q.val = 0
    · have hs : t ^ 2 - 1 ≤ 0 :=
        expNegInvGlue.zero_iff_nonpos.mp ((sub_eq_zero.mp he).trans hp)
      exact Or.inr ⟨hp, abs_le.mpr
        ⟨by nlinarith [sq_nonneg (t + 1)], by nlinarith [sq_nonneg (t - 1)]⟩⟩
    · have htpos : 0 < t ^ 2 - 1 := lt_of_not_ge fun hn =>
        hp ((sub_eq_zero.mp he).symm.trans (expNegInvGlue.zero_of_nonpos hn))
      have harg : t ^ 2 - 1 = centralHexagonHeight q ^ 2 - 1 :=
        glue_strict.injOn htpos.le
          (show centralHexagonHeight q ^ 2 - 1 ∈ Ici (0 : ℝ) from by
            change 0 ≤ centralHexagonHeight q ^ 2 - 1
            nlinarith [one_le_centralHexagonHeight q])
          ((sub_eq_zero.mp he).trans (centralHexagonHeight_equation q).symm)
      exact Or.inl ((sq_eq_sq₀ (abs_nonneg t)
        (zero_le_one.trans (one_le_centralHexagonHeight q))).mp
        (by simpa only [sq_abs] using sub_left_inj.mp harg))
  · rintro (he | ⟨hp, ht⟩)
    · exact sub_eq_zero.mpr
        ((congrArg (fun r : ℝ => expNegInvGlue (r - 1))
          ((sq_abs t).symm.trans (congrArg (fun r : ℝ => r ^ 2) he))).trans
          (centralHexagonHeight_equation q))
    · have hs : t ^ 2 ≤ 1 := by
        simpa only [sq_abs, one_pow] using
          (sq_le_sq₀ (abs_nonneg t) (zero_le_one : (0 : ℝ) ≤ 1)).mpr ht
      exact sub_eq_zero.mpr
        ((expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hs)).trans hp.symm)

/-- Height rescaling carries exactly the sharp central boundary to the
rounded regular level, with all corners included (X 1489–1496). -/
theorem centralHexagonRescale_boundary_iff (p : centralHexagon × I) :
    centralHexagonRescale p ∈ centralHexagonRounded ↔ p ∈ centralHexagonBoundary := by
  change centralHexagonEquation
    (p.1.val, (2 * (p.2 : ℝ) - 1) * centralHexagonHeight p.1) = 0 ↔ _
  rw [centralHexagonEquation_zero_iff, abs_mul,
    abs_of_nonneg (zero_le_one.trans (one_le_centralHexagonHeight p.1))]
  rw [mul_eq_right₀ (zero_lt_one.trans_le (one_le_centralHexagonHeight p.1)).ne',
    interval_endpoints_iff]
  have hwall : centralHexagonPlanar p.1.val = 0 →
      |2 * (p.2 : ℝ) - 1| * centralHexagonHeight p.1 ≤ 1 := fun hp => by
    simpa only [(centralHexagonHeight_eq_one_iff p.1).mpr hp, mul_one] using
      (abs_le.mpr ⟨by linarith [p.2.property.1], by linarith [p.2.property.2]⟩ :
        |2 * (p.2 : ℝ) - 1| ≤ 1)
  simp only [and_iff_left_of_imp hwall, centralHexagonBoundary, mem_ofPred_eq,
    ← centralHexagonPlanar_zero_iff, or_assoc]

private instance : CompactSpace centralHexagonBoundary :=
  isCompact_iff_compactSpace.mp (isCompact_univ.of_isClosed_subset (by
    rw [show centralHexagonBoundary = centralHexagonRescale ⁻¹' centralHexagonRounded from
      Set.ext fun p => (centralHexagonRescale_boundary_iff p).symm]
    exact (isClosed_eq (centralHexagonEquation_smooth.continuous.comp
      ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd))
      continuous_const).preimage continuous_centralHexagonRescale) (subset_univ _))

/-- The local rounding of the entire sharp central region, retaining its
planar coordinates (X 1489–1496). -/
def centralHexagonRound (p : centralHexagonBoundary) : centralHexagonRounded :=
  ⟨centralHexagonRescale p.val, (centralHexagonRescale_boundary_iff p.val).mpr p.property⟩

private theorem continuous_centralHexagonRound : Continuous centralHexagonRound :=
  (continuous_centralHexagonRescale.comp continuous_subtypeVal).subtype_mk _

private theorem centralHexagonRound_injective : Injective centralHexagonRound := by
  rintro ⟨⟨q, s⟩, hs⟩ ⟨⟨w, t⟩, ht⟩ he
  have hqw : q = w := congrArg (fun p : centralHexagonRounded => p.val.1) he
  subst w
  have hst : 2 * (s : ℝ) - 1 = 2 * (t : ℝ) - 1 :=
    mul_right_cancel₀ (zero_lt_one.trans_le (one_le_centralHexagonHeight q)).ne'
      (congrArg (fun p : centralHexagonRounded => p.val.2) he)
  exact Subtype.ext (Prod.ext rfl (Subtype.ext (by linarith)))

private theorem centralHexagonRound_surjective : Surjective centralHexagonRound := by
  rintro ⟨⟨q, t⟩, ht⟩
  have habs : |t| ≤ centralHexagonHeight q :=
    ((centralHexagonEquation_zero_iff q t).mp ht).elim le_of_eq
      (fun h => h.2.trans (one_le_centralHexagonHeight q))
  have hratio : t / centralHexagonHeight q ∈ Icc (-1 : ℝ) 1 :=
    ⟨(le_div_iff₀ (zero_lt_one.trans_le (one_le_centralHexagonHeight q))).mpr
        (by simpa only [neg_one_mul] using (abs_le.mp habs).1),
      (div_le_one (zero_lt_one.trans_le (one_le_centralHexagonHeight q))).mpr
        (abs_le.mp habs).2⟩
  let s : I := ⟨(t / centralHexagonHeight q + 1) / 2,
    ⟨by linarith [hratio.1], by linarith [hratio.2]⟩⟩
  have he : centralHexagonRescale (q, s) = (q, t) := Prod.ext rfl (by
    change (2 * ((t / centralHexagonHeight q + 1) / 2) - 1) * centralHexagonHeight q = t
    field_simp [(zero_lt_one.trans_le (one_le_centralHexagonHeight q)).ne']
    ring)
  exact ⟨⟨(q, s), (centralHexagonRescale_boundary_iff (q, s)).mp (he.symm ▸ ht)⟩,
    Subtype.ext he⟩

/-- Explicit height rescaling rounds the entire central double hexagon
and retains its planar coordinates (X 1489–1496). -/
def centralHexagonRoundingHomeomorph : centralHexagonBoundary ≃ₜ centralHexagonRounded :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective centralHexagonRound
      ⟨centralHexagonRound_injective, centralHexagonRound_surjective⟩)
    continuous_centralHexagonRound

/-- The local rounding fixes all three barycentric coordinates
(X 1493–1496). -/
@[simp] theorem centralHexagonRoundingHomeomorph_planar (p : centralHexagonBoundary) :
    (centralHexagonRoundingHomeomorph p).val.1 = p.val.1 := rfl

/-- The entire labelled peripheral components in the rounded local model
(X 1493–1496). -/
def centralHexagonRoundedPeripheral (j : Fin 3) : Set centralHexagonRounded :=
  {p | (![p.val.1.val.1, p.val.1.val.2,
    1 - p.val.1.val.1 - p.val.1.val.2] : Fin 3 → ℝ) (![2, 0, 1] j) = 1 / 16}

/-- Every original labelled peripheral circle, including its corners, is
carried onto the corresponding rounded peripheral component (X 1493–1496). -/
theorem centralHexagonRoundingHomeomorph_mem_peripheral_iff
    (j : Fin 3) (p : centralHexagonBoundary) :
    centralHexagonRoundingHomeomorph p ∈ centralHexagonRoundedPeripheral j ↔
      p ∈ centralHexagonPeripheral j := Iff.rfl

/-- Coordinates on each actual closed central region in the explicitly
rounded fixed local model (X 1489–1496). This is a homeomorphism; smoothness
of the original ambient placement is a separate requirement. -/
def roundedCentralRegionHomeomorph {n : ℕ} (P : Face n) :
    range (trimmedTriangleBoundaryParam P) ≃ₜ centralHexagonRounded :=
  (centralHexagonRegionHomeomorph P).symm.trans centralHexagonRoundingHomeomorph

/-- The comparison with the actual region retains each whole labelled leg
(X 1493–1496). -/
theorem roundedCentralRegionHomeomorph_mem_peripheral_iff {n : ℕ} (P : Face n)
    (j : Fin 3) (p : range (trimmedTriangleBoundaryParam P)) :
    roundedCentralRegionHomeomorph P p ∈ centralHexagonRoundedPeripheral j ↔
      p.val ∈ range (exteriorTriangleLeg P j) := by
  rw [roundedCentralRegionHomeomorph, Homeomorph.trans_apply,
    centralHexagonRoundingHomeomorph_mem_peripheral_iff]
  simpa only [Homeomorph.apply_symm_apply] using
    (centralHexagonRegionHomeomorph_mem_leg_iff P j
      ((centralHexagonRegionHomeomorph P).symm p)).symm

/-- Equality of the explicit planar factors gives equality of rounded
heights, independently of a permutation of the vertex labels
(X 1493–1496). -/
theorem centralHexagonHeight_eq_of_planar_eq (q w : centralHexagon)
    (h : centralHexagonPlanar q.val = centralHexagonPlanar w.val) :
    centralHexagonHeight q = centralHexagonHeight w := by
  have he : centralHexagonHeight q ^ 2 - 1 = centralHexagonHeight w ^ 2 - 1 :=
    glue_strict.injOn
      (show 0 ≤ centralHexagonHeight q ^ 2 - 1 from by
        nlinarith [one_le_centralHexagonHeight q])
      (show 0 ≤ centralHexagonHeight w ^ 2 - 1 from by
        nlinarith [one_le_centralHexagonHeight w])
      ((centralHexagonHeight_equation q).trans (h.trans (centralHexagonHeight_equation w).symm))
  nlinarith [one_le_centralHexagonHeight q, one_le_centralHexagonHeight w]

end ExoticS4.KnotBar.Pants
