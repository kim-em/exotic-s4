/-
Parameter-relative scalar value crossings (F l.587-601).
-/
module

public import ExoticS4.Lib.Movie.ValueCrossings
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Parameter-relative crossings of supplied value paths

A common parameter cutoff permits generic value offsets while fixing its zero
set. The original branch values must already be pairwise distinct on that zero
set. Countably many specified parameter values can also be kept free of crossings.
This is scalar genericity, not spatially supported embedded-surface genericity or
a construction of the relative Carter-Saito templates of GM.3.
-/

@[expose] public section

namespace ExoticS4.Movie

open Set Function MeasureTheory MeasureTheory.Measure Filter
open scoped Topology ContDiff

section LinearOffsets

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A] [MeasurableSpace A] [BorelSpace A]

/-- Sard with a restricted source, allowing division by a cutoff on its nonzero set. -/
theorem ae_regularValueOn_linearOffset (L : A →ₗ[ℝ] ℝ) (hL : Surjective L)
    {v : ℝ → ℝ} {U : Set ℝ} (hv : ∀ t ∈ U, DifferentiableAt ℝ v t) :
    ∀ᵐ a ∂(addHaar : Measure A), ∀ t ∈ U, v t = L a →
      Surjective (fderiv ℝ v t) := by
  refine (L.quasiMeasurePreserving_of_surjective hL addHaar volume).ae
    (p := fun c => ∀ t ∈ U, v t = c → Surjective (fderiv ℝ v t)) ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp
    (TauCeti.addHaar_image_eq_zero_of_not_surjective_fderivWithin volume rfl
      (s := {t | t ∈ U ∧ ¬ Surjective (fderiv ℝ v t)})
      (fun t ht => (hv t ht.1).hasFDerivAt.hasFDerivWithinAt) (fun _ ht => ht.2))]
    with c hc t ht heq
  exact Classical.byContradiction fun h => hc ⟨t, ⟨ht, h⟩, heq⟩

/-- Lower-dimensional Sard on a restricted source excludes simultaneous crossings. -/
theorem ae_avoidCurveOn_linearOffset (L : A →ₗ[ℝ] ℝ × ℝ) (hL : Surjective L)
    {v : ℝ → ℝ × ℝ} {U : Set ℝ} (hv : DifferentiableOn ℝ v U) :
    ∀ᵐ a ∂(addHaar : Measure A), L a ∉ v '' U := by
  exact (L.quasiMeasurePreserving_of_surjective hL addHaar addHaar).ae
    (measure_eq_zero_iff_ae_notMem.mp
      (hv.addHaar_image_eq_zero_of_finrank_lt_finrank
        (addHaar : Measure (ℝ × ℝ)) (by simp)))

/-- Generic offsets miss any specified countable set of scalar values. -/
theorem ae_avoidCountable_linearOffset (L : A →ₗ[ℝ] ℝ) (hL : Surjective L)
    {C : Set ℝ} (hC : C.Countable) :
    ∀ᵐ a ∂(addHaar : Measure A), L a ∉ C := by
  exact (L.quasiMeasurePreserving_of_surjective hL addHaar volume).ae
    (measure_eq_zero_iff_ae_notMem.mp (hC.measure_zero volume))

end LinearOffsets

private theorem cutoff_pair_eq_iff {x y c a b : ℝ} (hc : c ≠ 0) :
    x + c * a = y + c * b ↔ (x - y) / c = b - a := by
  rw [div_eq_iff hc]
  constructor <;> intro h <;> nlinarith

/-- F l.587-601, scalar genericity with a supplied parameter cutoff. Almost every
constant coefficient vector gives transverse, nonsimultaneous crossings. On the
zero set of the cutoff the original values must already be pairwise distinct.
This fixes parameter values, not spatial collars of a projected surface. -/
theorem ae_simpleValueCrossings_cutoff {n : ℕ} {v : Fin n → ℝ → ℝ}
    (hv : ∀ i, Differentiable ℝ (v i)) {χ : ℝ → ℝ} (hχ : Differentiable ℝ χ)
    (hfixed : ∀ (p : ValuePair n) t, χ t = 0 → v p.val.1 t ≠ v p.val.2 t) :
    ∀ᵐ a ∂(addHaar : Measure (Fin n → ℝ)),
      SimpleValueCrossings (fun i t => v i t + χ t * a i) := by
  have hd (p : ValuePair n) (t : ℝ) (ht : χ t ≠ 0) :
      DifferentiableAt ℝ (fun s => (v p.val.1 s - v p.val.2 s) / χ s) t :=
    ((hv p.val.1 t).sub (hv p.val.2 t)).div (hχ t) ht
  have hreg (p : ValuePair n) := ae_regularValueOn_linearOffset
    p.offset p.surjective_offset (U := {t | χ t ≠ 0}) (hd p)
  have havoid (p q : ValuePair n) (hpq : p ≠ q) := ae_avoidCurveOn_linearOffset
    (p.offset.prod q.offset) (p.surjective_offset_prod q hpq)
    (U := {t | χ t ≠ 0})
    (fun t ht => ((hd p t ht).prodMk (hd q t ht)).differentiableWithinAt)
  filter_upwards [ae_all_iff.mpr hreg,
    ae_all_iff.mpr fun p => ae_all_iff.mpr fun q => ae_all_iff.mpr (havoid p q)]
    with a ha hb
  refine ⟨fun p t h => ?_, ?_⟩
  · have ht : χ t ≠ 0 := fun hz => hfixed p t hz (by simpa [hz] using h)
    have heq : (v p.val.1 t - v p.val.2 t) / χ t = p.offset a :=
      (cutoff_pair_eq_iff ht).mp h
    have hloc : (fun s => v p.val.1 s + χ s * a p.val.1 -
        (v p.val.2 s + χ s * a p.val.2)) =ᶠ[𝓝 t]
        (fun s => χ s * ((v p.val.1 s - v p.val.2 s) / χ s - p.offset a)) := by
      filter_upwards [(hχ t).continuousAt.eventually_ne ht] with s hs
      simp only [ValuePair.offset_apply, mul_sub, mul_div_cancel₀ _ hs]
      ring
    rw [hloc.fderiv_eq, fderiv_fun_mul (hχ t) ((hd p t ht).sub_const _),
      heq, sub_self, zero_smul, add_zero, fderiv_sub_const]
    exact fun y => (ha p t ht heq (y / χ t)).elim fun z hz =>
      ⟨z, by simp only [smul_apply, smul_eq_mul, hz, mul_div_cancel₀ _ ht]⟩
  · intro p q t hp hq
    have ht : χ t ≠ 0 := fun hz => hfixed p t hz (by simpa [hz] using hp)
    exact Classical.byContradiction fun hpq => hb p q hpq
      ⟨t, ht, Prod.ext ((cutoff_pair_eq_iff ht).mp hp) ((cutoff_pair_eq_iff ht).mp hq)⟩

/-- F l.599-601, scalar part: crossings can avoid countably many supplied
exceptional parameters. The result applies in particular to a finite list of
birth-death times, when value branches have separately been supplied there. -/
theorem ae_avoidValueCrossings_cutoff {n : ℕ} {v : Fin n → ℝ → ℝ} {χ : ℝ → ℝ}
    (hfixed : ∀ (p : ValuePair n) t, χ t = 0 → v p.val.1 t ≠ v p.val.2 t)
    {T : Set ℝ} (hT : T.Countable) :
    ∀ᵐ a ∂(addHaar : Measure (Fin n → ℝ)), ∀ (p : ValuePair n) (t : ℝ), t ∈ T →
      v p.val.1 t + χ t * a p.val.1 ≠ v p.val.2 t + χ t * a p.val.2 := by
  have hae (p : ValuePair n) := ae_avoidCountable_linearOffset p.offset
    p.surjective_offset (hT.image fun t => (v p.val.1 t - v p.val.2 t) / χ t)
  filter_upwards [ae_all_iff.mpr hae] with a ha p t ht heq
  have hχt : χ t ≠ 0 := fun hz => hfixed p t hz (by simpa [hz] using heq)
  exact ha p ⟨t, ht, (cutoff_pair_eq_iff hχt).mp heq⟩

/-- F l.587-601, scalar leaf: arbitrarily small cutoff coefficients give
finitely many simple crossings on a compact set, none at a specified countable
set of parameters. The cutoff zero set is fixed exactly. The uniform value error
is less than `ε`; no derivative norm or spatially supported realization is claimed. -/
theorem exists_small_relativeSimpleValueCrossings {n : ℕ} {v : Fin n → ℝ → ℝ}
    (hv : ∀ i, Differentiable ℝ (v i)) {χ : ℝ → ℝ} (hχ : Differentiable ℝ χ)
    (hχbound : ∀ t, ‖χ t‖ ≤ 1)
    (hfixed : ∀ (p : ValuePair n) t, χ t = 0 → v p.val.1 t ≠ v p.val.2 t)
    {K T : Set ℝ} (hK : IsCompact K) (hT : T.Countable) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : Fin n → ℝ, ‖a‖ < ε ∧
      SimpleValueCrossings (fun i t => v i t + χ t * a i) ∧
      (valueCrossingTimes (fun i t => v i t + χ t * a i) K).Finite ∧
      Disjoint (valueCrossingTimes (fun i t => v i t + χ t * a i) K) T ∧
      (∀ i t, χ t = 0 → v i t + χ t * a i = v i t) ∧
      ∀ i t, ‖v i t + χ t * a i - v i t‖ < ε := by
  have hae := (ae_simpleValueCrossings_cutoff hv hχ hfixed).and
    (ae_avoidValueCrossings_cutoff hfixed hT)
  obtain ⟨a, ⟨ha, havoid⟩, hsmall⟩ := (dense_of_ae hae).exists_dist_lt 0 hε
  have hnorm : ‖a‖ < ε := by simpa only [dist_zero_left] using hsmall
  refine ⟨a, hnorm, ha,
    ha.finite_valueCrossingTimes (fun i => (hv i).add (hχ.mul_const _)) hK,
    ?_, (fun i t ht => by simp only [ht, zero_mul, add_zero]), ?_⟩
  · refine disjoint_left.mpr fun t ht hTt => ?_
    exact (mem_iUnion.mp ht).elim fun p hp => havoid p t hTt hp.2
  · intro i t
    simpa only [add_sub_cancel_left, norm_mul, one_mul] using
      (mul_le_mul (hχbound t) (norm_le_pi_norm a i) (norm_nonneg _) zero_le_one).trans_lt
        (by simpa only [one_mul] using hnorm)

/-- F l.587-601, scalar relative genericity: construct nearby value paths fixing
any closed protected parameter set on which the original values are distinct.
For parameter collars take `C` to contain the exterior of the active interval.
The paths remain supplied scalar branches; this is not a surface projection theorem. -/
theorem exists_relativeValuePaths {n : ℕ} {v : Fin n → ℝ → ℝ}
    (hv : ∀ i, Differentiable ℝ (v i)) {C : Set ℝ} (hC : IsClosed C)
    (hfixed : ∀ (p : ValuePair n) (t : ℝ), t ∈ C → v p.val.1 t ≠ v p.val.2 t)
    {K T : Set ℝ} (hK : IsCompact K) (hT : T.Countable) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : Fin n → ℝ → ℝ, (∀ i, Differentiable ℝ (w i)) ∧
      (∀ i, EqOn (w i) (v i) C) ∧ (∀ i t, ‖w i t - v i t‖ < ε) ∧
      SimpleValueCrossings w ∧ (valueCrossingTimes w K).Finite ∧
      Disjoint (valueCrossingTimes w K) T := by
  obtain ⟨χ, hχ, hχI, hχ₀, _⟩ :=
    exists_contDiff_zero_iff_one_iff_of_isClosed (n := ⊤) hC
      (isClosed_empty : IsClosed (∅ : Set ℝ)) (by simp)
  have hχdiff : Differentiable ℝ χ := hχ.differentiable (by simp)
  have hχbound (t : ℝ) : ‖χ t‖ ≤ 1 := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hχI (mem_range_self t)).1] using
      (hχI (mem_range_self t)).2
  obtain ⟨a, _, ha, hfinite, hdisjoint, hfix, hsmall⟩ :=
    exists_small_relativeSimpleValueCrossings hv hχdiff hχbound
      (fun p t ht => hfixed p t ((hχ₀ t).mpr ht)) hK hT hε
  exact ⟨fun i t => v i t + χ t * a i, fun i => (hv i).add (hχdiff.mul_const _),
    fun i t ht => hfix i t ((hχ₀ t).mp ht), hsmall, ha, hfinite, hdisjoint⟩

end ExoticS4.Movie
