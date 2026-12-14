module

public import TauCeti.Analysis.Contour.Cycle.Jordan
public import TauCeti.Analysis.Complex.Conformal.ArgumentPrinciple
import TauCeti.Analysis.Analytic.IsolatedZeros

/-!
# The argument principle on a Jordan annulus

A pair of positively oriented nested Jordan contours bounds a cycle, so equality of their image
winding numbers rules out zeros between them if they enclose all zeros of the analytic function.
This form avoids introducing a crosscut. The intended application to Paper X, §2.2, lines 652–656,
and §2.4, lines 864–883 is to the complex partial of a harmonic separator.
-/

public section

noncomputable section

open Complex Set TauCeti TauCeti.Contour

namespace ExoticS4

/-- Given an analytic function `f` on an open set `U` with finitely many zeros and a
null-homologous cycle `C` in `U` avoiding the zeros of `f` with winding number `1` about every zero
and `Cycle.integral (logDeriv f) C = 0`, `f` has no zeros in `U`. -/
theorem analytic_ne_zero_of_cycle_integral_logDeriv_eq_zero {U : Set ℂ} {f : ℂ → ℂ}
    {C : Cycle} (hU : IsOpen U) (hf : AnalyticOnNhd ℂ f U)
    (hfin : {z ∈ U | f z = 0}.Finite) (hCU : Cycle.IsIn C U)
    (havoid : ∀ z ∈ Cycle.trace C, f z ≠ 0) (hnull : Cycle.IsNullHomologous C U)
    (hwind : ∀ z ∈ U, f z = 0 → Cycle.windingNumber z C = 1)
    (hint : Cycle.integral (logDeriv f) C = 0) : ∀ z ∈ U, f z ≠ 0 := by
  classical
  let S := hfin.toFinset
  have hmem {z : ℂ} : z ∈ S ↔ z ∈ U ∧ f z = 0 := Set.Finite.mem_toFinset _
  have hzeros (z : ℂ) (hz : z ∈ U) (h : f z = 0) : z ∈ S := hmem.mpr ⟨hz, h⟩
  have hdiff : DifferentiableOn ℂ (logDeriv f) (U \ (S : Set ℂ)) := fun z hz =>
    ((hf z hz.1).logDeriv fun h => hz.2 (hzeros z hz.1 h)).differentiableAt.differentiableWithinAt
  have hres := Cycle.classicalResidueTheorem_nullHomologous (S := S) hU hdiff hCU
    (fun z hz htr => havoid z htr (hmem.mp hz).2) hnull
  have horder (z : ℂ) (hz : z ∈ U) : analyticOrderAt f z ≠ ⊤ :=
    analyticOrderAt_ne_top_of_zeros_subset hU hz hzeros
  have hterm (z : ℂ) (hz : z ∈ S) :
      Cycle.windingNumber z C • residue (logDeriv f) z = (analyticOrderNatAt f z : ℂ) := by
    obtain ⟨hzU, hz0⟩ := hmem.mp hz
    have ho : meromorphicOrderAt f z = ((analyticOrderNatAt f z : ℤ) : WithTop ℤ) := by
      rw [(hf z hzU).meromorphicOrderAt_eq, ← Nat.cast_analyticOrderNatAt (horder z hzU)]
      simp
    rw [hwind z hzU hz0, one_smul]
    simpa using residue_logDeriv_eq_meromorphicOrderAt (hf z hzU).meromorphicAt ho
  rw [hint, Finset.sum_congr rfl hterm, ← Nat.cast_sum, smul_eq_mul] at hres
  have hsum : (∑ z ∈ S, analyticOrderNatAt f z) = 0 := by
    have hcast := (mul_eq_zero.mp hres.symm).resolve_left two_pi_I_ne_zero
    exact_mod_cast hcast
  intro z hz hzero
  have hz0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Nat.zero_le _).mp hsum z (hzeros z hz hzero)
  have hcast := Nat.cast_analyticOrderNatAt (horder z hz)
  rw [hz0, Nat.cast_zero] at hcast
  exact ((hf z hz).analyticOrderAt_ne_zero.mpr hzero) hcast.symm

/-- Given an analytic function `f` on a preconnected open set `U` whose zeros lie in a compact
subset `K` between two positively oriented nested Jordan contours `outer` and `inner` whose closed
intervening region lies in `U`, equal image winding numbers of `f ∘ outer` and `f ∘ inner` about
`0` imply `f` has no zeros in `U`. -/
theorem analytic_ne_zero_of_jordan_annulus_image_winding_eq
    {U K : Set ℂ} {f : ℂ → ℂ} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hf : AnalyticOnNhd ℂ f U) (hK : IsCompact K)
    {outer inner : AbsolutelyContinuousClosedCurve}
    (hoa : outer.a ≠ outer.b) (hia : inner.a ≠ inner.b)
    (hoi : InjOn outer (Ico (min outer.a outer.b) (max outer.a outer.b)))
    (hii : InjOn inner (Ico (min inner.a inner.b) (max inner.a inner.b)))
    (hon : jordanSign outer outer.a outer.b = 1) (hin : jordanSign inner inner.a inner.b = 1)
    (hnested : filledHull (inner '' uIcc inner.a inner.b) ⊆
      filledHull (outer '' uIcc outer.a outer.b) \ (outer '' uIcc outer.a outer.b))
    (hclosure : closure ((filledHull (outer '' uIcc outer.a outer.b) \
      (outer '' uIcc outer.a outer.b)) \ filledHull (inner '' uIcc inner.a inner.b)) ⊆ U)
    (hKbetween : K ⊆ (filledHull (outer '' uIcc outer.a outer.b) \
      (outer '' uIcc outer.a outer.b)) \ filledHull (inner '' uIcc inner.a inner.b))
    (hzeros : ∀ z ∈ U, f z = 0 → z ∈ K)
    (hw : windingNumber (f ∘ outer) outer.a outer.b 0 =
      windingNumber (f ∘ inner) inner.a inner.b 0) :
    ∀ z ∈ U, f z ≠ 0 := by
  classical
  let s : Finset Unit := {()}
  let hole : Unit → AbsolutelyContinuousClosedCurve := fun _ => inner
  let C := jordanBoundaryCycle outer s hole
  let W := jordanRegion outer s hole
  have hWa : closure W ⊆ U := by simpa [W, s, hole, jordanRegion_def, iUnion_const] using hclosure
  have hWK : K ⊆ W := by simpa [W, s, hole, jordanRegion_def, iUnion_const] using hKbetween
  have hKU : K ⊆ U := hWK.trans (subset_closure.trans hWa)
  have ha : ∀ i ∈ s, (hole i).a ≠ (hole i).b := fun _ _ => hia
  have hi : ∀ i ∈ s, InjOn (hole i) (Ico (min (hole i).a (hole i).b) (max (hole i).a (hole i).b)) :=
    fun _ _ => hii
  have hsub : ∀ i ∈ s, filledHull (hole i '' uIcc (hole i).a (hole i).b) ⊆
      filledHull (outer '' uIcc outer.a outer.b) \ (outer '' uIcc outer.a outer.b) :=
    fun _ _ => hnested
  have hdisj : (s : Set Unit).PairwiseDisjoint
      (fun i => filledHull (hole i '' uIcc (hole i).a (hole i).b)) :=
    fun _ _ _ _ h => (h (Subsingleton.elim _ _)).elim
  have hCU : Cycle.IsIn C U := Cycle.isIn_jordanBoundaryCycle hoa hoi ha hi hsub hdisj hWa
  have hnull : Cycle.IsNullHomologous C U :=
    Cycle.isNullHomologous_jordanBoundaryCycle hoa hoi ha hi hsub hdisj hWa
  have htrace :
      Cycle.trace C = (outer '' uIcc outer.a outer.b) ∪ (inner '' uIcc inner.a inner.b) := by
    simpa [C, s, hole, iUnion_const] using Cycle.trace_jordanBoundaryCycle_eq_union hsub
  have hoff {z : ℂ} (hz : z ∈ Cycle.trace C) : f z ≠ 0 := by
    intro hzero
    have hzU := (Cycle.isIn_iff.mp hCU) hz
    exact Cycle.notMem_trace_jordanBoundaryCycle_of_mem (hWK (hzeros z hzU hzero)) hz
  have houter (t : ℝ) (ht : t ∈ uIcc outer.a outer.b) : outer t ∈ Cycle.trace C := by
    rw [htrace]
    exact Or.inl (mem_image_of_mem outer ht)
  have hinner (t : ℝ) (ht : t ∈ uIcc inner.a inner.b) : inner t ∈ Cycle.trace C := by
    rw [htrace]
    exact Or.inr (mem_image_of_mem inner ht)
  have hsum : Cycle.integral (logDeriv f) C = 0 := by
    rw [outer.absolutelyContinuousOnInterval.windingNumber_comp_eq_integral_logDeriv
        (fun t ht => hf _ (Cycle.isIn_iff.mp hCU (houter t ht))) (fun t ht => hoff (houter t ht)),
      inner.absolutelyContinuousOnInterval.windingNumber_comp_eq_integral_logDeriv
        (fun t ht => hf _ (Cycle.isIn_iff.mp hCU (hinner t ht)))
        (fun t ht => hoff (hinner t ht))] at hw
    have heq := mul_left_cancel₀ (inv_ne_zero two_pi_I_ne_zero) hw
    rw [show C = FreeAddCommGroup.of outer - FreeAddCommGroup.of inner by
      simpa [C, s, hole] using jordanBoundaryCycle_of_jordanSign_eq_one (s := s) (γ := hole)
        hon (fun _ _ => hin), map_sub, Cycle.integral_of, Cycle.integral_of, sub_eq_zero]
    exact heq
  have hoU := Cycle.isIn_iff.mp hCU (houter outer.a left_mem_uIcc)
  have ho0 := hoff (houter outer.a left_mem_uIcc)
  have hfin := (hf.finite_setOf_mem_and_eq_zero_of_isCompact hUc hoU ho0 hK hKU).subset
    fun z (hz : z ∈ {z ∈ U | f z = 0}) => ⟨hzeros z hz.1 hz.2, hz.2⟩
  refine analytic_ne_zero_of_cycle_integral_logDeriv_eq_zero hU hf hfin hCU
    (fun _ => hoff) hnull (fun z hz hzero => ?_) hsum
  have hzW := hWK (hzeros z hz hzero)
  rw [Cycle.windingNumber_jordanBoundaryCycle hoa hoi ha hi hsub hdisj
    (Cycle.notMem_trace_jordanBoundaryCycle_of_mem hzW)]
  simpa [W] using (show (if z ∈ W then (1 : ℂ) else 0) = 1 by simp [hzW])

end ExoticS4
