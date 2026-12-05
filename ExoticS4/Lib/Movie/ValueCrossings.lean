/-
Critical-value crossings on supplied finite scalar branches (F l.587-601).
-/
module

public import TauCeti.Analysis.Calculus.Sard.EqualDimension
public import TauCeti.Analysis.Calculus.Sard.LowDimension
public import TauCeti.MeasureTheory.Measure.Haar.Disintegration
public import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Generic crossings of finitely many supplied value paths

This is a scalar leaf of GM.3. The paths may be critical values of continued
nondegenerate critical points, but supplying those branches and realizing their
independent offsets by a relative embedded perturbation are separate obligations.
In particular this file does not construct a Carter-Saito move or fix collars.
-/

@[expose] public section

namespace ExoticS4.Movie

open Set Function MeasureTheory MeasureTheory.Measure Filter
open scoped Topology

/-- F l.599-601: an unordered pair of branch labels, stored in increasing order.
These are scalar branch labels, not a new geometric event vocabulary. -/
abbrev ValuePair (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

namespace ValuePair

variable {n : ℕ}

/-- The offset difference needed for the two branch values to coincide. -/
def offset (p : ValuePair n) : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
  (LinearMap.proj p.val.2 : (Fin n → ℝ) →ₗ[ℝ] ℝ) - LinearMap.proj p.val.1

@[simp] theorem offset_apply (p : ValuePair n) (a : Fin n → ℝ) :
    p.offset a = a p.val.2 - a p.val.1 := rfl

/-- Every pair's value difference can be independently prescribed. -/
theorem surjective_offset (p : ValuePair n) : Surjective p.offset := by
  intro x
  refine ⟨Function.update 0 p.val.2 x, ?_⟩
  simp [ne_of_lt p.property]

/-- Two different ordered pairs impose independent value equations, even when
one branch is shared. This is the codimension-two exclusion for simultaneous crossings. -/
theorem surjective_offset_prod (p q : ValuePair n) (hpq : p ≠ q) :
    Surjective (p.offset.prod q.offset) := by
  rcases p with ⟨⟨i, j⟩, hij⟩
  rcases q with ⟨⟨k, l⟩, hkl⟩
  rintro ⟨x, y⟩
  change ∃ a : Fin n → ℝ, (a j - a i, a l - a k) = (x, y)
  by_cases hik : i = k
  · have hjl : j ≠ l := fun h => hpq (Subtype.ext (Prod.ext hik h))
    refine ⟨Function.update (Function.update 0 j x) l y, ?_⟩
    simp [hik, hjl, ne_of_lt (hik ▸ hij), ne_of_lt hkl]
  · by_cases hjk : j = k
    · refine ⟨Function.update (Function.update 0 i (-x)) l y, ?_⟩
      simp [hjk, ne_of_lt hkl,
        ne_of_lt ((hjk ▸ hij).trans hkl), (ne_of_lt (hjk ▸ hij)).symm]
    · refine ⟨Function.update (Function.update 0 j x) k
        (Function.update (0 : Fin n → ℝ) j x l - y), ?_⟩
      simp [hik, hjk, (ne_of_lt hkl).symm, ne_of_lt hij]

end ValuePair

section LinearOffsets

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A] [MeasurableSpace A] [BorelSpace A]

/-- Sard's theorem pulled back to any surjective linear offset space. -/
theorem ae_regularValue_linearOffset (L : A →ₗ[ℝ] ℝ) (hL : Surjective L)
    {v : ℝ → ℝ} (hv : Differentiable ℝ v) :
    ∀ᵐ a ∂(addHaar : Measure A), ∀ t, v t = L a →
      Surjective (fderiv ℝ v t) := by
  refine (L.quasiMeasurePreserving_of_surjective hL addHaar volume).ae
    (p := fun c => ∀ t, v t = c → Surjective (fderiv ℝ v t)) ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp
    (hv.addHaar_image_criticalPoints_eq_zero volume rfl)] with c hc t ht
  exact Classical.byContradiction fun h => hc ⟨t, h, ht⟩

/-- A generic linear offset misses a differentiable curve in two dimensions. -/
theorem ae_avoidCurve_linearOffset (L : A →ₗ[ℝ] ℝ × ℝ) (hL : Surjective L)
    {v : ℝ → ℝ × ℝ} (hv : Differentiable ℝ v) :
    ∀ᵐ a ∂(addHaar : Measure A), L a ∉ range v := by
  exact (L.quasiMeasurePreserving_of_surjective hL addHaar addHaar).ae
    (measure_eq_zero_iff_ae_notMem.mp (hv.addHaar_range_eq_zero_of_finrank_lt_finrank
      (addHaar : Measure (ℝ × ℝ)) (by simp)))

end LinearOffsets

/-- F l.587-601, scalar part: every coincidence is transverse and involves
exactly one unordered pair. This does not assert disjoint geometric supports. -/
structure SimpleValueCrossings {n : ℕ} (v : Fin n → ℝ → ℝ) : Prop where
  regular : ∀ (p : ValuePair n) t, v p.val.1 t = v p.val.2 t →
    Surjective (fderiv ℝ (fun s => v p.val.1 s - v p.val.2 s) t)
  unique : ∀ (p q : ValuePair n) t, v p.val.1 t = v p.val.2 t →
    v q.val.1 t = v q.val.2 t → p = q

/-- F l.587-601, scalar genericity: almost every constant offset of a supplied
finite family of differentiable value paths has transverse, nonsimultaneous
pairwise coincidences. Offset realization and parameter-end constraints are
not asserted. -/
theorem ae_simpleValueCrossings {n : ℕ} {v : Fin n → ℝ → ℝ}
    (hv : ∀ i, Differentiable ℝ (v i)) :
    ∀ᵐ a ∂(addHaar : Measure (Fin n → ℝ)),
      SimpleValueCrossings (fun i t => v i t + a i) := by
  have hreg (p : ValuePair n) := ae_regularValue_linearOffset p.offset p.surjective_offset
    ((hv p.val.1).sub (hv p.val.2))
  have havoid (p q : ValuePair n) (hpq : p ≠ q) :=
    ae_avoidCurve_linearOffset (p.offset.prod q.offset) (p.surjective_offset_prod q hpq)
      (((hv p.val.1).sub (hv p.val.2)).prodMk ((hv q.val.1).sub (hv q.val.2)))
  filter_upwards [ae_all_iff.mpr hreg,
    ae_all_iff.mpr fun p => ae_all_iff.mpr fun q => ae_all_iff.mpr (havoid p q)] with a ha hb
  refine ⟨?_, ?_⟩
  · intro p t h
    simpa only [add_sub_add_comm, fderiv_add_const, Pi.sub_def] using ha p t
      (sub_eq_sub_iff_add_eq_add.mpr (h.trans (add_comm _ _)))
  · exact fun p q t hp hq => Classical.byContradiction fun hpq => hb p q hpq
      ⟨t, Prod.ext (sub_eq_sub_iff_add_eq_add.mpr (hp.trans (add_comm _ _)))
        (sub_eq_sub_iff_add_eq_add.mpr (hq.trans (add_comm _ _)))⟩

/-- F l.599-601, scalar part: the exceptional parameters of a supplied finite
family on a chosen parameter region. -/
def valueCrossingTimes {n : ℕ} (v : Fin n → ℝ → ℝ) (K : Set ℝ) : Set ℝ :=
  ⋃ p : ValuePair n, {t ∈ K | v p.val.1 t = v p.val.2 t}

/-- A transverse pair has finitely many coincidences on a compact parameter set. -/
theorem SimpleValueCrossings.finite_pair {n : ℕ} {v : Fin n → ℝ → ℝ}
    (h : SimpleValueCrossings v) (hv : ∀ i, Differentiable ℝ (v i))
    {K : Set ℝ} (hK : IsCompact K) (p : ValuePair n) :
    {t ∈ K | v p.val.1 t = v p.val.2 t}.Finite := by
  simpa only [inter_def, mem_preimage, mem_singleton_iff, sub_eq_zero] using
    hK.finite_inter_preimage_of_isInvertible_fderiv
      (f := fun t => v p.val.1 t - v p.val.2 t) (y := 0)
      ((hv p.val.1).continuous.sub (hv p.val.2).continuous).continuousOn
      (fun t ht => (ContinuousLinearMap.isInvertible_iff_surjective_of_finrank_eq rfl).mpr
        (h.regular p t (sub_eq_zero.mp ht.2)))

/-- F l.599-601, scalar finiteness: only finitely many value crossings occur
on a compact parameter region. This is not a finite decomposition of a surface movie. -/
theorem SimpleValueCrossings.finite_valueCrossingTimes {n : ℕ} {v : Fin n → ℝ → ℝ}
    (h : SimpleValueCrossings v) (hv : ∀ i, Differentiable ℝ (v i))
    {K : Set ℝ} (hK : IsCompact K) : (valueCrossingTimes v K).Finite := by
  exact finite_iUnion fun p => h.finite_pair hv hK p

/-- F l.587-601, scalar leaf: independent constant offsets may be arbitrarily
small and give only finitely many transverse, nonsimultaneous crossings in `K`.
The offset vector is small in the supremum norm. No parameter ends or spatial
collars are held fixed, and no embedded realization is supplied. -/
theorem exists_small_simpleValueCrossings {n : ℕ} {v : Fin n → ℝ → ℝ}
    (hv : ∀ i, Differentiable ℝ (v i)) {K : Set ℝ} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a : Fin n → ℝ, ‖a‖ < ε ∧ SimpleValueCrossings (fun i t => v i t + a i) ∧
      (valueCrossingTimes (fun i t => v i t + a i) K).Finite := by
  obtain ⟨a, ha, hsmall⟩ := (dense_of_ae (ae_simpleValueCrossings hv)).exists_dist_lt 0 hε
  exact ⟨a, by simpa only [dist_zero_left] using hsmall, ha,
    ha.finite_valueCrossingTimes (fun i => (hv i).add_const _) hK⟩

end ExoticS4.Movie
