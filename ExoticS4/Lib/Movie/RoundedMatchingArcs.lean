/- Planar rounding of noncrossing matching generators (F l.1201–1206, 1294–1300). -/
module

public import ExoticS4.Lib.Gl2.Tangle.ArcBend
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Planar arcs for the rounded matching

The endpoints lie on one line. The two matchings lie in opposite half planes,
with semicircles outside a common collar and vertical segments in the collar.
An arc is indexed by its even endpoint.
-/

open scoped ContDiff

public noncomputable section

namespace ExoticS4.Movie.RoundedMatching

open Set

variable {m : ℕ}

/-- The left endpoint of the matching arc from the given even endpoint
(F l.1201–1206). -/
@[expose] def leftEnd (a : Matching m) (i : Matching.Evens m) := min i.val (a.σ i.val)

/-- The right endpoint of the matching arc from the given even endpoint
(F l.1201–1206). -/
@[expose] def rightEnd (a : Matching m) (i : Matching.Evens m) := max i.val (a.σ i.val)

theorem leftEnd_lt_rightEnd (a : Matching m) (i : Matching.Evens m) :
    leftEnd a i < rightEnd a i :=
  min_lt_max.mpr (a.noFix i.val).symm

theorem match_leftEnd (a : Matching m) (i : Matching.Evens m) :
    a.σ (leftEnd a i) = rightEnd a i := by
  rcases le_total i.val (a.σ i.val) with h | h
  · simp only [leftEnd, rightEnd, min_eq_left h, max_eq_right h]
  · simp only [leftEnd, rightEnd, min_eq_right h, max_eq_left h, a.σ_σ]

theorem match_rightEnd (a : Matching m) (i : Matching.Evens m) :
    a.σ (rightEnd a i) = leftEnd a i := by
  rw [← match_leftEnd a i, a.σ_σ]

private theorem leftEnd_mem (a : Matching m) (i : Matching.Evens m) :
    leftEnd a i = i.val ∨ leftEnd a i = a.σ i.val :=
  min_choice _ _

private theorem rightEnd_mem (a : Matching m) (i : Matching.Evens m) :
    rightEnd a i = i.val ∨ rightEnd a i = a.σ i.val :=
  max_choice _ _

private theorem pair_endpoint_unique (a : Matching m) {i j : Matching.Evens m}
    {p : Fin (2 * m)} (hi : p = i.val ∨ p = a.σ i.val)
    (hj : p = j.val ∨ p = a.σ j.val) : i = j := by
  have hi' : ¬Even (a.σ i.val).val := fun he => (a.even_apply_iff i.val).mp he i.property
  have hj' : ¬Even (a.σ j.val).val := fun he => (a.even_apply_iff j.val).mp he j.property
  rcases hi with hi | hi <;> rcases hj with hj | hj
  · exact Subtype.ext (hi.symm.trans hj)
  · exact (hj' (hi.symm.trans hj ▸ i.property)).elim
  · exact (hi' (hj.symm.trans hi ▸ j.property)).elim
  · exact Subtype.ext (a.σ.injective (hi.symm.trans hj))

/-- Horizontal coordinate of an endpoint (F l.1201–1206). -/
@[expose] def endpoint (i : Fin (2 * m)) : ℝ := 8 * i.val

theorem endpoint_strictMono : StrictMono (endpoint (m := m)) := by
  intro i j hij
  unfold endpoint
  exact mul_lt_mul_of_pos_left (by exact_mod_cast hij) (by norm_num)

/-- The square of the vertical coordinate, with a smooth cutoff that makes
both ends straight in the same collar (F l.1203–1206, 1296–1300). -/
@[expose] def heightSquare (y : ℝ) : ℝ := y ^ 2 * Real.smoothTransition (y ^ 2 - 1)

theorem heightSquare_nonneg (y : ℝ) : 0 ≤ heightSquare y :=
  mul_nonneg (sq_nonneg y) (Real.smoothTransition.nonneg _)

theorem heightSquare_eq_zero {y : ℝ} (hy : |y| ≤ 1) : heightSquare y = 0 := by
  have hsq := (sq_le_sq₀ (abs_nonneg y) (by norm_num : 0 ≤ (1 : ℝ))).mpr hy
  rw [sq_abs] at hsq
  rw [heightSquare, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

theorem heightSquare_eq_sq {y : ℝ} (hy : 2 ≤ |y|) : heightSquare y = y ^ 2 := by
  rw [heightSquare, Real.smoothTransition.one_of_one_le (by nlinarith [sq_abs y]), mul_one]

@[fun_prop]
theorem contDiff_heightSquare : ContDiff ℝ ∞ heightSquare := by
  unfold heightSquare
  fun_prop

/-- The upper semicircle of a matching edge, rounded to straight endpoint
collars using the common height function (F l.1203–1206, 1296–1300). -/
@[expose] def upperArc (a : Matching m) (i : Matching.Evens m) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.2 ∧
    heightSquare p.2 = (p.1 - endpoint (leftEnd a i)) * (endpoint (rightEnd a i) - p.1)}

/-- Reflection realizes the second matching in the opposite half-plane
(F l.1203–1206, 1296–1300). -/
@[expose] def lowerArc (b : Matching m) (i : Matching.Evens m) : Set (ℝ × ℝ) :=
  (fun p : ℝ × ℝ => (p.1, -p.2)) ⁻¹' upperArc b i

theorem mem_upperArc_collar (a : Matching m) (i : Matching.Evens m) (p : ℝ × ℝ)
    (hy : |p.2| ≤ 1) :
    p ∈ upperArc a i ↔
      0 ≤ p.2 ∧ (p.1 = endpoint (leftEnd a i) ∨ p.1 = endpoint (rightEnd a i)) := by
  simp only [upperArc, mem_ofPred_eq, heightSquare_eq_zero hy, eq_comm (a := (0 : ℝ)),
    mul_eq_zero, sub_eq_zero, eq_comm (a := endpoint (rightEnd a i))]

theorem mem_upperArc_semicircle (a : Matching m) (i : Matching.Evens m) (p : ℝ × ℝ)
    (hy : 2 ≤ p.2) :
    p ∈ upperArc a i ↔
      (p.1 - (endpoint (leftEnd a i) + endpoint (rightEnd a i)) / 2) ^ 2 + p.2 ^ 2 =
        ((endpoint (rightEnd a i) - endpoint (leftEnd a i)) / 2) ^ 2 := by
  have hy0 : 0 ≤ p.2 := by linarith
  simp only [upperArc, mem_ofPred_eq, heightSquare_eq_sq (by rwa [abs_of_nonneg hy0]),
    hy0, true_and]
  constructor <;> intro h <;> nlinarith only [h]

/-- The horizontal coordinate of an upper arc lies between its endpoints
(F l.1203–1206). -/
theorem upperArc_mem_Icc {a : Matching m} {i : Matching.Evens m} {p : ℝ × ℝ}
    (hp : p ∈ upperArc a i) :
    p.1 ∈ Icc (endpoint (leftEnd a i)) (endpoint (rightEnd a i)) := by
  have hab := endpoint_strictMono (leftEnd_lt_rightEnd a i)
  have hnonneg := hp.2 ▸ heightSquare_nonneg p.2
  constructor
  · by_contra! h
    exact (not_lt_of_ge hnonneg) (mul_neg_of_neg_of_pos (sub_neg.mpr h)
      (sub_pos.mpr (h.trans hab)))
  · by_contra! h
    exact (not_lt_of_ge hnonneg) (mul_neg_of_pos_of_neg (sub_pos.mpr (hab.trans h))
      (sub_neg.mpr h))

private theorem upperArc_disjoint_of_left_lt {a : Matching m} {i j : Matching.Evens m}
    (h : leftEnd a i < leftEnd a j) : Disjoint (upperArc a i) (upperArc a j) := by
  rw [Set.disjoint_left]
  intro p hi hj
  have hix := upperArc_mem_Icc hi
  have hjx := upperArc_mem_Icc hj
  have hleft := endpoint_strictMono h
  have hmid : leftEnd a j ≤ rightEnd a i :=
    endpoint_strictMono.le_iff_le.mp (hjx.1.trans hix.2)
  have hne : leftEnd a j ≠ rightEnd a i := fun he =>
    h.ne (congrArg (leftEnd a) (pair_endpoint_unique a
      (rightEnd_mem a i) (he ▸ leftEnd_mem a j)))
  have hright : rightEnd a j < rightEnd a i := by
    have hnc := a.noncrossing (leftEnd a i) (leftEnd a j)
      (by simpa only [match_leftEnd] using h)
      (by rw [match_leftEnd]; exact lt_of_le_of_ne hmid hne)
    simpa only [match_leftEnd] using hnc.2
  have hlt := endpoint_strictMono hright
  have hprod :
      (p.1 - endpoint (leftEnd a j)) * (endpoint (rightEnd a j) - p.1) <
        (p.1 - endpoint (leftEnd a i)) * (endpoint (rightEnd a i) - p.1) :=
    (mul_le_mul_of_nonneg_left (sub_le_sub_right hlt.le _) (sub_nonneg.mpr hjx.1)).trans_lt
      (mul_lt_mul_of_pos_right (sub_lt_sub_left hleft _) (sub_pos.mpr (hjx.2.trans_lt hlt)))
  exact hprod.ne (hj.2.symm.trans hi.2)

/-- The upper arcs are pairwise disjoint, including their collars.
The proof includes nested matchings (F l.1203–1206). -/
theorem upperArc_pairwise (a : Matching m) :
    Pairwise (fun i j => Disjoint (upperArc a i) (upperArc a j)) := by
  intro i j hij
  rcases lt_trichotomy (leftEnd a i) (leftEnd a j) with h | h | h
  · exact upperArc_disjoint_of_left_lt h
  · exact (hij (pair_endpoint_unique a (leftEnd_mem a i) (h.symm ▸ leftEnd_mem a j))).elim
  · exact (upperArc_disjoint_of_left_lt h).symm

/-- The full planar rounded carrier (F l.1203–1206, 1296–1300). -/
@[expose] def carrier (a b : Matching m) : Set (ℝ × ℝ) :=
  (⋃ i, upperArc a i) ∪ ⋃ j, lowerArc b j

/-- The endpoints of the matching, indexed by the even endpoint and the
choice of side within its pair (F l.1201–1206). -/
def endpointEquiv (a : Matching m) : Matching.Evens m ⊕ Matching.Evens m ≃ Fin (2 * m) where
  toFun := Sum.elim Subtype.val (fun i => a.σ i.val)
  invFun j := if h : Even j.val then Sum.inl ⟨j, h⟩
    else Sum.inr ⟨a.σ j, (a.even_apply_iff j).mpr h⟩
  left_inv := by
    rintro (i | i)
    · dsimp only [Sum.elim_inl]
      split
      · rfl
      · rename_i hi
        exact (hi i.property).elim
    · have ho : ¬Even (a.σ i.val).val := fun he =>
        (a.even_apply_iff i.val).mp he i.property
      dsimp only [Sum.elim_inr]
      split
      · rename_i hi
        exact (ho hi).elim
      · exact congrArg Sum.inr (Subtype.ext (a.σ_σ i.val))
  right_inv j := by
    by_cases h : Even j.val
    · simp only [dite_eq_left h, Sum.elim_inl]
    · simp only [dite_eq_right h, Sum.elim_inr, a.σ_σ]

/-- The zero equation for one flattened planar arc before restricting to its
half-plane (F l.1203–1206, 1296–1300). -/
def arcEquation (a : Matching m) (i : Matching.Evens m) (p : ℝ × ℝ) : ℝ :=
  (p.1 - endpoint i.val) * (p.1 - endpoint (a.σ i.val)) + heightSquare p.2

private theorem arcEquation_eq (a : Matching m) (i : Matching.Evens m) (p : ℝ × ℝ) :
    arcEquation a i p =
      heightSquare p.2 - (p.1 - endpoint (leftEnd a i)) * (endpoint (rightEnd a i) - p.1) := by
  rcases le_total i.val (a.σ i.val) with h | h
  · simp only [arcEquation, leftEnd, rightEnd, min_eq_left h, max_eq_right h]
    ring
  · simp only [arcEquation, leftEnd, rightEnd, min_eq_right h, max_eq_left h]
    ring

theorem heightSquare_neg (y : ℝ) : heightSquare (-y) = heightSquare y := by
  simp only [heightSquare, neg_sq]

/-- The regular planar zero equation on one side of the common line
(F l.1203–1206, 1296–1300). -/
def halfEquation (a : Matching m) (p : ℝ × ℝ) : ℝ := ∏ i : Matching.Evens m, arcEquation a i p

theorem halfEquation_collar (a : Matching m) (p : ℝ × ℝ) (hy : |p.2| ≤ 1) :
    halfEquation a p = ∏ i : Fin (2 * m), (p.1 - endpoint i) := by
  simp only [halfEquation, arcEquation, heightSquare_eq_zero hy, add_zero, Finset.prod_mul_distrib]
  exact (Fintype.prod_sum_type (fun j => p.1 - endpoint (endpointEquiv a j))).symm.trans
    ((endpointEquiv a).prod_comp (fun i => p.1 - endpoint i))

theorem contDiff_halfEquation (a : Matching m) : ContDiff ℝ ∞ (halfEquation a) := by
  unfold halfEquation arcEquation
  fun_prop

/-- The joined equation, using the upper matching above the line and the
reflected matching below it (F l.1203–1206, 1296–1300). -/
def equation (a b : Matching m) (p : ℝ × ℝ) : ℝ :=
  if 0 ≤ p.2 then halfEquation a p else halfEquation b p

theorem equation_collar (a b : Matching m) (p : ℝ × ℝ) (hy : |p.2| ≤ 1) :
    equation a b p = ∏ i : Fin (2 * m), (p.1 - endpoint i) := by
  simp only [equation, halfEquation_collar _ _ hy, ite_self]

theorem contDiff_equation (a b : Matching m) : ContDiff ℝ ∞ (equation a b) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  have habove : Continuous (fun x : ℝ × ℝ => x.2) := continuous_snd
  rcases lt_trichotomy 0 p.2 with h | h | h
  · refine (contDiff_halfEquation a).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const habove).mem_nhds h] with q hq
    exact ite_eq_left (show 0 ≤ q.2 from hq.le)
  · refine (contDiff_halfEquation a).contDiffAt.congr_of_eventuallyEq ?_
    have hp : p ∈ {q : ℝ × ℝ | |q.2| < 1} := by simp [← h]
    filter_upwards [(isOpen_lt habove.abs continuous_const).mem_nhds hp] with q hq
    exact (equation_collar a b q hq.le).trans (halfEquation_collar a q hq.le).symm
  · refine (contDiff_halfEquation b).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt habove continuous_const).mem_nhds h] with q hq
    exact ite_eq_right (show ¬ 0 ≤ q.2 from not_le.mpr hq)

private theorem halfEquation_eq_zero_iff (a : Matching m) (p : ℝ × ℝ) :
    halfEquation a p = 0 ↔ ∃ i, arcEquation a i p = 0 := by
  simp [halfEquation, Finset.prod_eq_zero_iff]

/-- The equation has the actual glued carrier as its zero set, including the
marked seam (F l.1203–1206, 1296–1300). -/
theorem equation_eq_zero_iff (a b : Matching m) (p : ℝ × ℝ) :
    equation a b p = 0 ↔ p ∈ carrier a b := by
  rcases lt_trichotomy 0 p.2 with hy | hy | hy
  · rw [equation, ite_eq_left hy.le]
    simp only [halfEquation_eq_zero_iff, carrier, mem_union, mem_iUnion, upperArc, mem_ofPred_eq,
      hy.le, true_and, lowerArc, mem_preimage, neg_nonneg, not_le.mpr hy, false_and, exists_false,
      or_false, arcEquation_eq, sub_eq_zero]
  · simp only [equation, ← hy, le_refl, ite_true, halfEquation_eq_zero_iff, carrier, mem_union,
      mem_iUnion, upperArc, mem_ofPred_eq, lowerArc, mem_preimage, neg_zero, true_and]
    have he : halfEquation a p = halfEquation b p := by
      have hc : |p.2| ≤ 1 := by simp [← hy]
      rw [halfEquation_collar _ _ hc, halfEquation_collar _ _ hc]
    have hz := (halfEquation_eq_zero_iff a p).symm.trans
      ((congrArg (· = 0) he).to_iff.trans (halfEquation_eq_zero_iff b p))
    simp only [arcEquation_eq, sub_eq_zero, ← hy] at hz ⊢
    exact (or_iff_left_of_imp hz.mpr).symm
  · rw [equation, ite_eq_right (not_le.mpr hy)]
    simp only [halfEquation_eq_zero_iff, carrier, mem_union, mem_iUnion, upperArc, mem_ofPred_eq,
      lowerArc, mem_preimage, not_le.mpr hy, false_and, exists_false, false_or,
      neg_nonneg.mpr hy.le, true_and, heightSquare_neg, arcEquation_eq, sub_eq_zero]

set_option backward.isDefEq.respectTransparency false in
private theorem hasDerivAt_heightSquare (y : ℝ) :
    HasDerivAt heightSquare
      (2 * y * (Real.smoothTransition (y ^ 2 - 1) + y ^ 2 * deriv Real.smoothTransition
        (y ^ 2 - 1))) y := by
  have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * y) y := by
    convert (hasDerivAt_id y).pow 2 using 1 <;> first | rfl | simp [id]
  have hsd : Differentiable ℝ Real.smoothTransition :=
    (Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp)
  have hst := (hsd (y ^ 2 - 1)).hasDerivAt
  have ht := HasDerivAt.comp_of_eq y hst (hsq.sub_const 1) rfl
  convert hsq.mul ht using 1
  · rfl
  · simp only [Function.comp_apply]
    ring

private theorem deriv_heightSquare_ne_zero {y : ℝ} (h : 0 < heightSquare y) :
    deriv heightSquare y ≠ 0 := by
  have hy : 0 < y ^ 2 - 1 := by
    by_contra! hn
    simp only [heightSquare, Real.smoothTransition.zero_of_nonpos hn, mul_zero,
      lt_irrefl] at h
  have hst := Real.smoothTransition.pos_of_pos hy
  have hd : 0 ≤ deriv Real.smoothTransition (y ^ 2 - 1) :=
    Real.smoothTransition.monotone.deriv_nonneg
  rw [(hasDerivAt_heightSquare y).deriv]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (by rintro rfl; norm_num at hy))
    (add_pos_of_pos_of_nonneg hst (mul_nonneg (sq_nonneg y) hd)).ne'

private theorem fderiv_arcEquation_ne_zero {a : Matching m} {i : Matching.Evens m}
    {p : ℝ × ℝ} (h : arcEquation a i p = 0) : fderiv ℝ (arcEquation a i) p ≠ 0 := by
  let l := endpoint (leftEnd a i)
  let r := endpoint (rightEnd a i)
  have hlr : l < r := endpoint_strictMono (leftEnd_lt_rightEnd a i)
  have hx : HasFDerivAt (fun x : ℝ × ℝ => x.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    hasFDerivAt_fst
  have hy := (hasDerivAt_heightSquare p.2).hasFDerivAt.comp p hasFDerivAt_snd
  rw [arcEquation_eq] at h
  have hd := hy.sub ((hx.sub_const l).mul (hx.const_sub r))
  have hfun : arcEquation a i =
      (heightSquare ∘ Prod.snd) - (fun x => x.1 - l) * (fun x => r - x.1) :=
    funext (arcEquation_eq a i)
  rw [hfun, hd.fderiv]
  intro hzero
  have h1 := congrArg (fun df : (ℝ × ℝ) →L[ℝ] ℝ => df (1, 0)) hzero
  have h2 := congrArg (fun df : (ℝ × ℝ) →L[ℝ] ℝ => df (0, 1)) hzero
  simp only [sub_apply, add_apply, neg_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.toSpanSingleton_apply, zero_apply, smul_eq_mul, mul_zero, mul_one,
    zero_mul, one_mul, add_zero, sub_zero, neg_zero] at h1 h2
  have hh : 0 < heightSquare p.2 := by
    have hmid : p.1 = (l + r) / 2 := by linarith
    change heightSquare p.2 - (p.1 - l) * (r - p.1) = 0 at h
    rw [hmid] at h
    linarith [mul_pos (show 0 < (l + r) / 2 - l by linarith)
      (show 0 < r - (l + r) / 2 by linarith)]
  exact deriv_heightSquare_ne_zero hh ((hasDerivAt_heightSquare p.2).deriv.trans h2)

private theorem arcEquation_index_unique {a : Matching m} {i j : Matching.Evens m}
    {p : ℝ × ℝ} (hi : arcEquation a i p = 0) (hj : arcEquation a j p = 0) :
    i = j := by
  by_contra hn
  have hd := Set.disjoint_left.mp (upperArc_pairwise a hn)
  have ha : ∀ k, arcEquation a k p = 0 →
      (p.1, |p.2|) ∈ upperArc a k := by
    intro k hk
    rw [arcEquation_eq, sub_eq_zero] at hk
    refine ⟨abs_nonneg _, ?_⟩
    simpa only [heightSquare, sq_abs] using hk
  exact hd (ha i hi) (ha j hj)

private theorem fderiv_halfEquation_ne_zero {a : Matching m} {p : ℝ × ℝ}
    (h : halfEquation a p = 0) : fderiv ℝ (halfEquation a) p ≠ 0 := by
  classical
  obtain ⟨i, hi⟩ := (halfEquation_eq_zero_iff a p).mp h
  let g := fun q : ℝ × ℝ => ∏ j ∈ (Finset.univ : Finset (Matching.Evens m)).erase i,
    arcEquation a j q
  have he : halfEquation a = arcEquation a i * g :=
    funext fun q => (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
  have hg : g p ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj hj0
    exact (Finset.mem_erase.mp hj).1 (arcEquation_index_unique hj0 hi)
  have hda : DifferentiableAt ℝ (arcEquation a i) p := by
    unfold arcEquation heightSquare
    fun_prop
  have hdg : DifferentiableAt ℝ g p := by
    unfold g arcEquation heightSquare
    fun_prop
  rw [he, (hda.hasFDerivAt.mul hdg.hasFDerivAt).fderiv, hi, zero_smul, zero_add]
  exact smul_ne_zero hg (fderiv_arcEquation_ne_zero hi)

/-- The joined planar equation is regular at every point of the rounded
carrier, including at each marked endpoint (F l.1203–1206, 1296–1300). -/
theorem fderiv_equation_ne_zero {a b : Matching m} {p : ℝ × ℝ} (hp : p ∈ carrier a b) :
    fderiv ℝ (equation a b) p ≠ 0 := by
  have h : equation a b p = 0 := (equation_eq_zero_iff a b p).mpr hp
  rcases lt_trichotomy 0 p.2 with hpos | hz | hneg
  · have he : equation a b =ᶠ[nhds p] halfEquation a := by
      filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hpos] with q hq
      exact ite_eq_left (show 0 ≤ q.2 from hq.le)
    rw [Filter.EventuallyEq.fderiv_eq he]
    exact fderiv_halfEquation_ne_zero (he.self_of_nhds.symm.trans h)
  · have he : equation a b =ᶠ[nhds p] halfEquation a := by
      have hp' : p ∈ {q : ℝ × ℝ | |q.2| < 1} := by simp [← hz]
      filter_upwards [(isOpen_lt continuous_snd.abs continuous_const).mem_nhds hp'] with q hq
      exact (equation_collar a b q hq.le).trans (halfEquation_collar a q hq.le).symm
    rw [Filter.EventuallyEq.fderiv_eq he]
    exact fderiv_halfEquation_ne_zero (he.self_of_nhds.symm.trans h)
  · have he : equation a b =ᶠ[nhds p] halfEquation b := by
      filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds hneg] with q hq
      exact ite_eq_right (show ¬ 0 ≤ q.2 from not_le.mpr hq)
    rw [Filter.EventuallyEq.fderiv_eq he]
    exact fderiv_halfEquation_ne_zero (he.self_of_nhds.symm.trans h)

theorem isClosed_upperArc (a : Matching m) (i : Matching.Evens m) :
    IsClosed (upperArc a i) :=
  (isClosed_le continuous_const continuous_snd).inter
    (isClosed_eq (contDiff_heightSquare.continuous.comp continuous_snd)
      ((continuous_fst.sub continuous_const).mul (continuous_const.sub continuous_fst)))

/-- Each flattened arc stays in its finite semicircle strip (F l.1203–1206). -/
theorem isCompact_upperArc (a : Matching m) (i : Matching.Evens m) :
    IsCompact (upperArc a i) := by
  let l := endpoint (leftEnd a i)
  let r := endpoint (rightEnd a i)
  have hlr : l < r := endpoint_strictMono (leftEnd_lt_rightEnd a i)
  refine (isCompact_Icc (a := (l, 0)) (b := (r, (r - l) + 2))).of_isClosed_subset
    (isClosed_upperArc a i) ?_
  intro p hp
  have hx := upperArc_mem_Icc hp
  have hy : p.2 ≤ (r - l) + 2 := by
    by_contra! hf
    have hp2 : 2 ≤ p.2 := by linarith
    have h1 : 0 ≤ p.1 - l := sub_nonneg.mpr hx.1
    have h2 : 0 ≤ r - p.1 := sub_nonneg.mpr hx.2
    have h3 : (p.1 - l) * (r - p.1) ≤ (r - l) * (r - l) :=
      mul_le_mul (by linarith [hx.2]) (by linarith [hx.1]) h2 (by linarith)
    have he := hp.2
    rw [heightSquare_eq_sq (by rwa [abs_of_nonneg hp.1])] at he
    nlinarith only [he, h3, sq_nonneg (p.2 - (r - l)), hf, hlr, hp2]
  exact ⟨⟨hx.1, hp.1⟩, hx.2, hy⟩

/-- Reflection of the full upper arc yields the lower arc with the same
marked ends (F l.1203–1206). -/
theorem lowerArc_eq_image (b : Matching m) (i : Matching.Evens m) :
    lowerArc b i = (fun p : ℝ × ℝ => (p.1, -p.2)) '' upperArc b i := by
  ext p
  exact ⟨fun hp => ⟨(p.1, -p.2), hp, by simp⟩,
    fun ⟨q, hq, hqp⟩ => by subst p; simpa [lowerArc] using hq⟩

theorem isCompact_lowerArc (b : Matching m) (i : Matching.Evens m) :
    IsCompact (lowerArc b i) := by
  rw [lowerArc_eq_image]
  exact (isCompact_upperArc b i).image (continuous_fst.prodMk continuous_snd.neg)

/-- The joined semicircles and their collars have compact planar carrier
(F l.1203–1206, 1296–1300). -/
theorem isCompact_carrier (a b : Matching m) : IsCompact (carrier a b) :=
  (isCompact_iUnion (isCompact_upperArc a)).union (isCompact_iUnion (isCompact_lowerArc b))

/-- Traversing the upper arc from an even endpoint, then the lower arc from
the intervening odd endpoint, gives exactly the successor of the flat web
used in the matching bend (F l.1203–1206). -/
theorem roundedDiagram_next {R k : Type} [CommRing R]
    (P : Gl2.Pigments R) (a b : Matching m) (i : Matching.Evens m) :
    ((Gl2.Tangle.MatchingModel.roundedWeb P (Gl2DiskTheory.arcGenerator (k := k) P a)
      (Gl2DiskTheory.arcGenerator P b)).next i).val = b.σ (a.σ i.val) := by
  let r : Matching m := Classical.choice ⟨a⟩
  have h : (b.evenPerm r)⁻¹ * a.evenPerm r = a.evenPerm b :=
    inv_mul_eq_iff_eq_mul.mpr (Matching.evenPerm_mul a b r).symm
  exact congrArg (fun e : Equiv.Perm (Matching.Evens m) => (e i).val) h

end ExoticS4.Movie.RoundedMatching
