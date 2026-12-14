module

public import Mathlib.Analysis.Complex.Harmonic.Analytic
import TauCeti.Analysis.Analytic.IsolatedZeros
public import TauCeti.Analysis.Complex.Conformal.ArgumentPrinciple
import TauCeti.Analysis.InnerProductSpace.Laplacian.HopfLemma

/-!
# Critical points of a harmonic separator

The interior criterion uses the argument principle for the complex partial derivative. The boundary
normal derivatives follow from the tangent-ball form of Hopf's lemma. The intended application
is to the comparison of cuff markings in the formalization of Paper X, §2.2, lines 652–656,
and §2.4, lines 864–883.
-/

public section

open Complex InnerProductSpace Metric Set
open scoped ComplexConjugate InnerProductSpace

namespace ExoticS4

/-- The holomorphic complex partial of a planar harmonic function, `∂ₓu - i ∂ᵧu`. -/
noncomputable def harmonicComplexPartial (u : ℂ → ℝ) (z : ℂ) : ℂ :=
  (fderiv ℝ u z 1 : ℂ) - I * fderiv ℝ u z I

/-- The complex partial vanishes exactly at the critical points. -/
theorem harmonicComplexPartial_eq_zero_iff {u : ℂ → ℝ} {z : ℂ} :
    harmonicComplexPartial u z = 0 ↔ fderiv ℝ u z = 0 := by
  constructor
  · intro h
    have h₁ : fderiv ℝ u z 1 = 0 := by
      simpa [harmonicComplexPartial] using congrArg Complex.re h
    have hᵢ : fderiv ℝ u z I = 0 := by
      simpa [harmonicComplexPartial] using congrArg Complex.im h
    ext w
    calc
      fderiv ℝ u z w = fderiv ℝ u z (w.re • (1 : ℂ) + w.im • I) := congrArg _ (by simp)
      _ = 0 := by rw [map_add, map_smul, map_smul, h₁, hᵢ, smul_zero, smul_zero, add_zero]
  · intro h
    simp [harmonicComplexPartial, h]

/-- The real inner product of the complex partial with a conjugated vector is the directional
derivative of the original function in that vector. -/
theorem real_inner_harmonicComplexPartial_conj (u : ℂ → ℝ) (z v : ℂ) :
    ⟪harmonicComplexPartial u z, conj v⟫_ℝ = fderiv ℝ u z v := by
  have hsum : fderiv ℝ u z v = v.re * fderiv ℝ u z 1 + v.im * fderiv ℝ u z I := by
    calc
      fderiv ℝ u z v = fderiv ℝ u z (v.re • (1 : ℂ) + v.im • I) := congrArg _ (by simp)
      _ = _ := by rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [hsum, Complex.inner]
  simp [harmonicComplexPartial, Complex.mul_re, Complex.mul_im]

/-- Given an open set `U` with compact closure and a function `u` whose derivative is continuous on
`closure U` and nonzero on `frontier U`, the interior critical set `{z ∈ U | fderiv ℝ u z = 0}` is
compact. -/
theorem isCompact_criticalSet_of_fderiv_ne_zero_on_frontier
    {U : Set ℂ} {u : ℂ → ℝ} (hU : IsOpen U) (hUc : IsCompact (closure U))
    (hu : ContinuousOn (fderiv ℝ u) (closure U))
    (hreg : ∀ z ∈ frontier U, fderiv ℝ u z ≠ 0) :
    IsCompact {z ∈ U | fderiv ℝ u z = 0} := by
  have heq : {z ∈ U | fderiv ℝ u z = 0} = closure U ∩ (fderiv ℝ u) ⁻¹' {0} := by
    ext z
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_singleton_iff]
    constructor
    · exact fun hz => ⟨subset_closure hz.1, hz.2⟩
    · rintro ⟨hz, hz0⟩
      refine ⟨by_contra fun hn => ?_, hz0⟩
      exact hreg z ⟨hz, by simpa only [hU.interior_eq] using hn⟩ hz0
  rw [heq]
  exact hUc.of_isClosed_subset (hu.preimage_isClosed_of_isClosed isClosed_closure
    isClosed_singleton) inter_subset_left
/-- The complex partial is analytic wherever the original function is harmonic. -/
theorem analyticOnNhd_harmonicComplexPartial {U : Set ℂ} {u : ℂ → ℝ}
    (hu : HarmonicOnNhd u U) : AnalyticOnNhd ℂ (harmonicComplexPartial u) U :=
  fun z hz => HarmonicAt.analyticAt_complex_partial (hu z hz)

/-- The complex partial is continuous where the real Fréchet derivative is continuous. -/
theorem continuousOn_harmonicComplexPartial {U : Set ℂ} {u : ℂ → ℝ}
    (hu : ContinuousOn (fderiv ℝ u) U) : ContinuousOn (harmonicComplexPartial u) U := by
  unfold harmonicComplexPartial
  have h₁ :=
    Complex.continuous_ofReal.comp_continuousOn (hu.clm_apply (continuousOn_const (c := (1 : ℂ))))
  have hᵢ :=
    Complex.continuous_ofReal.comp_continuousOn (hu.clm_apply (continuousOn_const (c := I)))
  exact h₁.sub (continuousOn_const.mul hᵢ)

/-- Given an analytic function `f` on a preconnected open set `U` whose zeros lie in a compact
subset `K ⊆ U`, and a null-homologous closed contour `γ` in `U` avoiding the zeros of `f` with
winding number `1` about every zero and `windingNumber (f ∘ γ) a b 0 = 0`, `f` has no zeros in `U`.
-/
theorem analytic_ne_zero_of_windingNumber_comp_eq_zero {U K : Set ℂ} {f : ℂ → ℂ}
    {γ : ℝ → ℂ} {a b : ℝ} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hf : AnalyticOnNhd ℂ f U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hzeros : ∀ z ∈ U, f z = 0 → z ∈ K)
    (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hγU : ∀ t ∈ uIcc a b, γ t ∈ U) (hγclosed : γ a = γ b)
    (hγoff : ∀ t ∈ uIcc a b, f (γ t) ≠ 0)
    (hγnull : TauCeti.Contour.IsNullHomologous γ a b U)
    (hγwind : ∀ z ∈ U, f z = 0 → TauCeti.Contour.windingNumber γ a b z = 1)
    (hfwind : TauCeti.Contour.windingNumber (f ∘ γ) a b 0 = 0) :
    ∀ z ∈ U, f z ≠ 0 := by
  classical
  have hγaU := hγU a left_mem_uIcc
  have hγaoff := hγoff a left_mem_uIcc
  let S := (hf.finite_setOf_mem_and_eq_zero_of_isCompact hUc hγaU hγaoff hK hKU).toFinset
  have hmem {z : ℂ} : z ∈ S ↔ z ∈ K ∧ f z = 0 := Set.Finite.mem_toFinset _
  have hw := TauCeti.argumentPrinciple_windingNumber_of_analyticOnNhd (S := S)
    hU hf (fun z hz h => hmem.mpr ⟨hzeros z hz h, h⟩) hγ hγU hγclosed hγoff hγnull
  rw [hfwind] at hw
  have hsum : (∑ z ∈ S, analyticOrderNatAt f z) = 0 := by
    have hcast : ((∑ z ∈ S, analyticOrderNatAt f z : ℕ) : ℂ) = 0 := by
      rw [Nat.cast_sum, hw]
      refine Finset.sum_congr rfl fun z hz => ?_
      obtain ⟨hzK, hz0⟩ := hmem.mp hz
      rw [hγwind z (hKU hzK) hz0, one_mul]
    exact_mod_cast hcast
  intro z hz hz0
  have hzS := hmem.mpr ⟨hzeros z hz hz0, hz0⟩
  have hneTop := hf.analyticOrderAt_ne_top_of_isPreconnected hUc hγaU hz
    ((hf (γ a) hγaU).analyticOrderAt_eq_zero.mpr hγaoff ▸ WithTop.zero_ne_top)
  have hpos : analyticOrderNatAt f z ≠ 0 := by
    intro h
    have hcast := Nat.cast_analyticOrderNatAt hneTop
    rw [h, Nat.cast_zero] at hcast
    exact ((hf z hz).analyticOrderAt_ne_zero.mpr hz0) hcast.symm
  exact hpos ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Nat.zero_le _).mp hsum z hzS)

/-- Given a harmonic function `u` on a preconnected open set `U` whose critical points lie in a
compact subset `K ⊆ U`, and a null-homologous closed contour `γ` in `U` avoiding critical points
with winding number `1` about each critical point and zero image winding for
`harmonicComplexPartial u ∘ γ`, `fderiv ℝ u` does not vanish on `U`. -/
theorem fderiv_ne_zero_of_harmonicOnNhd_of_windingNumber_comp_eq_zero
    {U K : Set ℂ} {u : ℂ → ℝ} {γ : ℝ → ℂ} {a b : ℝ}
    (hU : IsOpen U) (hUc : IsPreconnected U) (hu : HarmonicOnNhd u U)
    (hK : IsCompact K) (hKU : K ⊆ U) (hcrit : ∀ z ∈ U, fderiv ℝ u z = 0 → z ∈ K)
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hγU : ∀ t ∈ uIcc a b, γ t ∈ U)
    (hγclosed : γ a = γ b) (hγoff : ∀ t ∈ uIcc a b, fderiv ℝ u (γ t) ≠ 0)
    (hγnull : TauCeti.Contour.IsNullHomologous γ a b U)
    (hγwind : ∀ z ∈ U, fderiv ℝ u z = 0 → TauCeti.Contour.windingNumber γ a b z = 1)
    (huwind : TauCeti.Contour.windingNumber (harmonicComplexPartial u ∘ γ) a b 0 = 0) :
    ∀ z ∈ U, fderiv ℝ u z ≠ 0 := by
  simp_rw [ne_eq, ← harmonicComplexPartial_eq_zero_iff] at hcrit hγoff hγwind ⊢
  exact analytic_ne_zero_of_windingNumber_comp_eq_zero hU hUc
    (analyticOnNhd_harmonicComplexPartial hu) hK hKU hcrit hγ hγU hγclosed hγoff hγnull hγwind
    huwind

/-- Given a harmonic function `u` on `U` continuous on `closure U` with `u p = 0`, `0 < u` on `U`,
differentiable at `p`, and an interior tangent ball `closedBall y R \ {p} ⊆ U` with outward unit
radial vector `e` at `p`, `fderiv ℝ u p e < 0`. -/
theorem harmonicSeparator_outwardDerivative_neg {U : Set ℂ} {u : ℂ → ℝ}
    {p y e : ℂ} {R : ℝ} (hR : 0 < R) (he : ‖e‖ = 1) (hp : p = y + R • e)
    (hpcl : p ∈ closure U) (hball : closedBall y R \ {p} ⊆ U)
    (hu : HarmonicOnNhd u U) (hc : ContinuousOn u (closure U))
    (hd : DifferentiableAt ℝ u p) (h0 : u p = 0) (hpos : ∀ z ∈ U, 0 < u z) :
    fderiv ℝ u p e < 0 := by
  have hps : p ∈ sphere y R := by
    rw [hp, mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hR, he, mul_one]
  have hb : ball y R ⊆ U := fun z hz =>
    hball ⟨ball_subset_closedBall hz, fun hz' => sphere_disjoint_ball.notMem_of_mem_left
      (by simpa only [mem_singleton_iff.mp hz'] using hps) hz⟩
  have hcb : closedBall y R ⊆ closure U := fun z hz => by
    by_cases h : z = p
    · simpa only [h] using hpcl
    · exact subset_closure (hball ⟨hz, h⟩)
  rw [hp] at hd ⊢
  refine TauCeti.fderiv_neg_of_harmonicOnNhd_of_gt_closedBall hR he
    (hc.mono hcb) hd (hu.mono hb) ?_
  intro z hz hzp
  rw [← hp, h0]
  exact hpos z (hball ⟨hz, fun h => hzp (h.trans hp)⟩)

/-- Given a harmonic function `u` on `U` continuous on `closure U` with `u p = 1`, `u < 1` on `U`,
differentiable at `p`, and an interior tangent ball `closedBall y R \ {p} ⊆ U` with outward unit
radial vector `e` at `p`, `0 < fderiv ℝ u p e`. -/
theorem harmonicSeparator_outwardDerivative_pos {U : Set ℂ} {u : ℂ → ℝ}
    {p y e : ℂ} {R : ℝ} (hR : 0 < R) (he : ‖e‖ = 1) (hp : p = y + R • e)
    (hpcl : p ∈ closure U) (hball : closedBall y R \ {p} ⊆ U)
    (hu : HarmonicOnNhd u U) (hc : ContinuousOn u (closure U))
    (hd : DifferentiableAt ℝ u p) (h1 : u p = 1) (hlt : ∀ z ∈ U, u z < 1) :
    0 < fderiv ℝ u p e := by
  have hneg : fderiv ℝ (fun z => 1 - u z) p e < 0 :=
    harmonicSeparator_outwardDerivative_neg hR he hp hpcl hball
      ((harmonicOnNhd_const 1).sub hu) (continuousOn_const.sub hc) (hd.const_sub 1)
      (by rw [h1, sub_self]) fun z hz => sub_pos.mpr (hlt z hz)
  rwa [fderiv_const_sub, neg_apply, neg_lt_zero] at hneg
end ExoticS4
