/-
The scalar one-parameter genericity leaf of GM.3 (F l.587-601).
-/
module

public import TauCeti.Analysis.Calculus.Morse.Cerf.Relative
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Scalar Cerf families and finite exceptional times

The perturbation here fixes the ends of the parameter interval, not spatial collars.
It concerns functions in one Euclidean chart, not paths of surface projections.
In particular, it does not control double/triple/branch strata, coincidences of
critical values, or realization by a framed ambient isotopy. These remain necessary
for GM.3 and the `BallMovieTargets` of F l.599-601.
-/

@[expose] public section

namespace ExoticS4.Movie

open Set TauCeti
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- F l.587-601, scalar part: parameters of degenerate critical points in the
specified compact region of parameter-space times the height chart. -/
def degenerateHeightTimes (f : ℝ → E → ℝ) (K : Set (ℝ × E)) : Set ℝ :=
  Prod.fst '' {z ∈ K | fderiv ℝ (f z.1) z.2 = 0 ∧
    ¬ IsNondegenerateCriticalPoint (f z.1) z.2}

/-- F l.587-601, scalar part: birth-death admissibility makes the exceptional
times finite on a compact region. This says nothing about critical-value crossings. -/
theorem finite_degenerateHeightTimes {f : ℝ → E → ℝ} {K : Set (ℝ × E)}
    (h : HasBirthDeathCriticalPointsOn f K) (hK : IsCompact K)
    (hf : ∀ z ∈ K, ContDiffAt ℝ 3 (Function.uncurry f) z) :
    (degenerateHeightTimes f K).Finite := by
  exact (h.finite_setOf_fderiv_eq_zero_and_not_isNondegenerateCriticalPoint hK hf).image _

omit [FiniteDimensional ℝ E] in
/-- Away from the exceptional times every critical point in the specified
region is nondegenerate. No assertion is made about other spatial points. -/
theorem nondegenerate_of_not_mem_degenerateHeightTimes {f : ℝ → E → ℝ}
    {K : Set (ℝ × E)} {t : ℝ} {x : E} (ht : t ∉ degenerateHeightTimes f K)
    (hx : (t, x) ∈ K) (hc : fderiv ℝ (f t) x = 0) :
    IsNondegenerateCriticalPoint (f t) x := by
  exact Classical.byContradiction fun h => ht ⟨(t, x), ⟨hx, hc, h⟩, rfl⟩

/-- F l.587-601, scalar genericity only: an arbitrarily small cubic-coefficient
perturbation, switched off outside a slightly larger parameter interval, leaves
only birth-death degeneracies and finitely many exceptional times in `K`.
The unperturbed family must already be birth-death admissible outside `(a, b)`.
This fixes parameter ends; it does not fix spatial collars or separate event values. -/
theorem exists_relativeScalarCerf {f : ℝ → E → ℝ} {K : Set (ℝ × E)}
    (hK : IsCompact K) (hf : ∀ z ∈ K, ContDiffAt ℝ 4 (Function.uncurry f) z)
    {a b a' b' ε : ℝ} (ha : a' < a) (hb : b < b') (hε : 0 < ε)
    (h : HasBirthDeathCriticalPointsOn f (K ∩ {z | z.1 ∉ Ioo a b})) :
    ∃ (χ : ℝ → ℝ) (p : CubicCoefficients E),
      ContDiff ℝ ∞ χ ∧ range χ ⊆ Icc 0 1 ∧ EqOn χ 0 (Ioo a' b')ᶜ ∧
      EqOn χ 1 (Icc a b) ∧ ‖p‖ < ε ∧
      (∀ t ∉ Ioo a' b', (fun y => f t y - χ t * cubicPerturbation p y) = f t) ∧
      HasBirthDeathCriticalPointsOn (fun t y => f t y - χ t * cubicPerturbation p y) K ∧
      (degenerateHeightTimes (fun t y => f t y - χ t * cubicPerturbation p y) K).Finite := by
  obtain ⟨χ, hχ, hχI, hχ₀, hχ₁, hp⟩ :=
    exists_eqOn_zero_and_norm_lt_hasBirthDeathCriticalPointsOn_sub_mul_cubicPerturbation
      hK hf ha hb h
  obtain ⟨p, hpε, hgood⟩ := hp ε hε
  have hg : ∀ z ∈ K, ContDiffAt ℝ 3
      (Function.uncurry fun t y => f t y - χ t * cubicPerturbation p y) z := by
    exact fun z hz => ((hf z hz).of_le (by norm_num)).sub
      (((hχ.of_le (by norm_num)).contDiffAt.comp z contDiffAt_fst).mul
        (contDiff_cubicPerturbation.contDiffAt.comp z
          (contDiffAt_const.prodMk contDiffAt_snd)))
  refine ⟨χ, p, hχ, hχI, hχ₀, hχ₁, hpε, ?_, hgood,
    finite_degenerateHeightTimes hgood hK hg⟩
  exact fun t ht => funext fun y => by simp only [hχ₀ ht, Pi.zero_apply, zero_mul, sub_zero]

/-- F l.587-601, scalar classification: at a degenerate critical point of an
admissible family the Hessian has a kernel line, with nonzero cubic and unfolding
derivatives. These are the hypotheses of TauCeti's scalar birth-death normal form;
no projected-surface or movie-move normal form follows from this alone. -/
theorem exists_birthDeathDirection {f : ℝ → E → ℝ} {K : Set (ℝ × E)}
    (h : HasBirthDeathCriticalPointsOn f K) {t : ℝ} {x : E} (hz : (t, x) ∈ K)
    (hf : ContDiffAt ℝ 3 (Function.uncurry f) (t, x))
    (hc : fderiv ℝ (f t) x = 0) (hnd : ¬ IsNondegenerateCriticalPoint (f t) x) :
    ∃ v : E, v ≠ 0 ∧ (fderiv ℝ (fderiv ℝ (f t)) x).ker = ℝ ∙ v ∧
      fderiv ℝ (fderiv ℝ (fderiv ℝ (f t))) x v v v *
        deriv (fun s => fderiv ℝ (f s) x) t v ≠ 0 := by
  have hkernel : ∃ v : E, v ≠ 0 ∧ fderiv ℝ (fderiv ℝ (f t)) x v = 0 := by
    by_contra! hv
    exact hnd ⟨(hf.comp x (contDiffAt_const.prodMk contDiffAt_id)).of_le (by norm_num), hc,
      (ContinuousLinearMap.isInvertible_iff_injective_of_finrank_eq
        (by simp [ContinuousLinearMap.dual_finrank_eq])).2
        ((injective_iff_map_eq_zero _).2 fun v hzero =>
          Classical.byContradiction fun hn => hv v hn hzero)⟩
  obtain ⟨v, hv0, hv⟩ := hkernel
  obtain ⟨hs, h3⟩ := (hasBirthDeathCriticalPointsOn_iff.mp h) hz hc
  refine ⟨v, hv0, ker_fderiv_fderiv_eq_span_singleton
    (hf.of_le (by norm_num)) hs hv0 hv, ?_⟩
  exact mul_ne_zero (fun hzero => hv0 (h3 v hv hzero))
    (fun hp => hv0 ((surjective_fderiv_fderiv_iff (hf.of_le (by norm_num))).mp hs v hv hp))

end ExoticS4.Movie
