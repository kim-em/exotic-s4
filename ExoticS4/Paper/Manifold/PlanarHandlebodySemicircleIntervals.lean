import ExoticS4.Paper.Manifold.PlanarHandlebodyCapDrawing
import Mathlib.Analysis.Convex.Topology

/-! # Closed intervals cut out of semicircles by the planar region

For the direct C7 construction at X 1489–1496, squared distances to real
centres are affine along each semicircle. The closed region therefore cuts
out a closed interval in the real coordinate.
-/

open Set Function
open scoped unitInterval
noncomputable section

namespace ExoticS4.KnotBar.PlanarHandlebody

/-- The semicircle as a graph over its real diameter (X 1489–1496). -/
def semicirclePoint (upper : Bool) (a b x : ℝ) : ℂ :=
  ⟨x, if upper then Real.sqrt ((x - a) * (b - x))
    else -Real.sqrt ((x - a) * (b - x))⟩

/-- The graph parametrization is continuous, including the diameter
endpoints (X 1489–1496). -/
theorem semicirclePoint_continuous (upper : Bool) (a b : ℝ) :
    Continuous (semicirclePoint upper a b) := by
  unfold semicirclePoint
  split_ifs
  all_goals simp only [Complex.mk_eq_add_mul_I]
  all_goals fun_prop

/-- Squared distance to a real centre is affine in the real coordinate
along a semicircle (X 1489–1496). -/
theorem semicirclePoint_sq_norm_sub (upper : Bool) (a b c x : ℝ)
    (hx : x ∈ Icc a b) :
    ‖semicirclePoint upper a b x - (c : ℂ)‖ ^ 2 =
      (a + b - 2 * c) * x + c ^ 2 - a * b := by
  simp only [Complex.sq_norm, Complex.normSq_apply, semicirclePoint, Complex.sub_re,
    Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
  split_ifs
  all_goals nlinarith [Real.sq_sqrt (mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2))]

/-- The real coordinates surviving the outer disk and all unit holes
(X 1489–1496). Every defining inequality is affine. -/
def semicircleParameters (g : ℕ) (a b : ℝ) : Set ℝ :=
  Icc a b ∩ {x | (a + b) * x - a * b ≤ outerRadius g ^ 2} ∩
    ⋂ i : Fin g, {x | 1 ≤ (a + b - 2 * (3 * (i.val : ℝ) + 3)) * x +
      (3 * (i.val : ℝ) + 3) ^ 2 - a * b}

/-- The surviving parameter set is closed (X 1489–1496). -/
theorem semicircleParameters_isClosed (g : ℕ) (a b : ℝ) :
    IsClosed (semicircleParameters g a b) := by
  exact (isClosed_Icc.inter (isClosed_le (by fun_prop) continuous_const)).inter
    (isClosed_iInter fun _ => isClosed_le continuous_const (by fun_prop))

/-- Intersecting the affine inequalities preserves convexity
(X 1489–1496). -/
theorem semicircleParameters_convex (g : ℕ) (a b : ℝ) :
    Convex ℝ (semicircleParameters g a b) := by
  intro x hx y hy p q hp hq hpq
  refine ⟨⟨(convex_Icc a b) hx.1.1 hy.1.1 hp hq hpq, ?_⟩, mem_iInter.mpr fun i => ?_⟩
  case refine_1 =>
    simp only [mem_ofPred_eq, smul_eq_mul]
    nlinarith [mul_nonneg hp (sub_nonneg.mpr hx.1.2),
      mul_nonneg hq (sub_nonneg.mpr hy.1.2),
      congrArg (fun t => t * (outerRadius g ^ 2 + a * b)) hpq]
  case refine_2 =>
    simp only [mem_ofPred_eq, smul_eq_mul]
    nlinarith [mul_nonneg hp (sub_nonneg.mpr (mem_iInter.mp hx.2 i)),
      mul_nonneg hq (sub_nonneg.mpr (mem_iInter.mp hy.2 i)),
      congrArg (fun t => t * ((3 * (i.val : ℝ) + 3) ^ 2 - a * b - 1)) hpq]

/-- The affine inequalities describe exactly the points in the actual
closed planar region (X 1489–1496). -/
theorem mem_semicircleParameters_iff {g : ℕ} (upper : Bool) {a b x : ℝ}
    (hx : x ∈ Icc a b) :
    x ∈ semicircleParameters g a b ↔ semicirclePoint upper a b x ∈ Region g := by
  have ho : ‖semicirclePoint upper a b x‖ ^ 2 = (a + b) * x - a * b := by
    simpa using semicirclePoint_sq_norm_sub upper a b 0 x hx
  have hh (i : Fin g) :
      (1 ≤ (a + b - 2 * (3 * (i.val : ℝ) + 3)) * x +
        (3 * (i.val : ℝ) + 3) ^ 2 - a * b) ↔
      1 ≤ ‖semicirclePoint upper a b x - holeCenter i‖ := by
    simpa only [semicirclePoint_sq_norm_sub upper a b _ x hx, holeCenter, one_pow] using
      (sq_le_sq₀ (show (0 : ℝ) ≤ 1 from zero_le_one)
        (norm_nonneg (semicirclePoint upper a b x - holeCenter i)))
  have hr : 0 ≤ outerRadius g := by
    exact le_trans (by norm_num : (0 : ℝ) ≤ 3)
      (by dsimp [outerRadius]; linarith [Nat.cast_nonneg (α := ℝ) g])
  simp only [semicircleParameters, mem_inter_iff, mem_iInter, mem_ofPred_eq,
    hx, true_and, hh, Region, ← ho, sq_le_sq₀ (norm_nonneg (semicirclePoint upper a b x)) hr]

/-- The graph on the open diameter is exactly on the selected open
semicircle (X 1489–1496). -/
theorem semicirclePoint_mem (upper : Bool) {a b x : ℝ} (hx : x ∈ Ioo a b) :
    semicirclePoint upper a b x ∈ drawingSemicircle upper a b := by
  cases upper <;> simp only [drawingSemicircle, semicirclePoint, Bool.false_eq_true,
    ↓reduceIte, mem_preimage, openSemicircle, mem_ofPred_eq, Complex.conj_re,
    Complex.conj_im, neg_neg]
  all_goals exact ⟨hx.1, hx.2,
    Real.sqrt_pos.mpr (mul_pos (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)),
    Real.sq_sqrt (mul_nonneg (sub_nonneg.mpr hx.1.le) (sub_nonneg.mpr hx.2.le))⟩

/-- The real coordinate recovers every point of the selected semicircle
(X 1489–1496). -/
theorem semicirclePoint_re {upper : Bool} {a b : ℝ} {z : ℂ}
    (hz : z ∈ drawingSemicircle upper a b) :
    semicirclePoint upper a b z.re = z := by
  cases upper <;> simp only [drawingSemicircle, Bool.false_eq_true, ↓reduceIte,
    mem_preimage, openSemicircle, mem_ofPred_eq, Complex.conj_re, Complex.conj_im] at hz
  case false =>
    exact Complex.ext rfl (by simp only [semicirclePoint, Bool.false_eq_true,
      ↓reduceIte, ← hz.2.2.2, Real.sqrt_sq_eq_abs, abs_of_pos hz.2.2.1, neg_neg])
  case true =>
    exact Complex.ext rfl (by simp only [semicirclePoint, ↓reduceIte,
      ← hz.2.2.2, Real.sqrt_sq_eq_abs, abs_of_pos hz.2.2.1])

/-- The real parameter set is compact (X 1489–1496). -/
theorem semicircleParameters_isCompact (g : ℕ) (a b : ℝ) :
    IsCompact (semicircleParameters g a b) :=
  isCompact_Icc.of_isClosed_subset (semicircleParameters_isClosed g a b)
    (fun _ hx => hx.1.1)

/-- Every nonempty restricted semicircle has a single closed real
parameter interval (X 1489–1496). -/
theorem semicircleParameters_eq_Icc {g : ℕ} {a b : ℝ}
    (h : (semicircleParameters g a b).Nonempty) :
    semicircleParameters g a b =
      Icc (sInf (semicircleParameters g a b)) (sSup (semicircleParameters g a b)) := by
  exact eq_Icc_csInf_csSup_of_connected_bdd_closed
    ⟨h, (semicircleParameters_convex g a b).isPreconnected⟩
    (semicircleParameters_isCompact g a b).bddBelow
    (semicircleParameters_isCompact g a b).bddAbove
    (semicircleParameters_isClosed g a b)

/-- If the diameter centres are removed by the planar region, every
surviving parameter lies strictly between them (X 1489–1496). -/
theorem semicircleParameters_subset_Ioo {g : ℕ} {a b : ℝ}
    (ha : (a : ℂ) ∉ Region g) (hb : (b : ℂ) ∉ Region g) :
    semicircleParameters g a b ⊆ Ioo a b := by
  intro x hx
  have hz := (mem_semicircleParameters_iff true hx.1.1).mp hx
  exact ⟨lt_of_le_of_ne hx.1.1.1 (fun h => ha (by
      simpa only [← h, semicirclePoint, sub_self, zero_mul, Real.sqrt_zero,
        ↓reduceIte, Complex.mk_eq_add_mul_I, Complex.ofReal_zero, zero_mul, add_zero] using hz)),
    lt_of_le_of_ne hx.1.1.2 (fun h => hb (by
      simpa only [h, semicirclePoint, sub_self, mul_zero, Real.sqrt_zero,
        ↓reduceIte, Complex.mk_eq_add_mul_I, Complex.ofReal_zero, zero_mul, add_zero] using hz))⟩

/-- The real coordinate of an open semicircle point lies in its open
diameter (X 1489–1496). -/
theorem semicircle_re_mem {upper : Bool} {a b : ℝ} {z : ℂ}
    (hz : z ∈ drawingSemicircle upper a b) : z.re ∈ Ioo a b := by
  cases upper <;> exact ⟨hz.1, hz.2.1⟩

end ExoticS4.KnotBar.PlanarHandlebody
