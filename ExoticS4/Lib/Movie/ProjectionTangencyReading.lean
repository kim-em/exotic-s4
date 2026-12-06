module

public import ExoticS4.Lib.Movie.ProjectionCrossingReading
public import ExoticS4.Lib.Movie.MorseMatching
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# The double-point fold at an ordinary R2 event

F l.587–601. The actual double locus carries its own two time coordinates.
A nondegenerate critical point of movie height in one outer-time fibre
gives a family of signed quadratic height functions. The two points on the
double locus have the same over/under order near the fold.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Filter Function Set TauCeti
open scoped ContDiff Manifold Topology

/-- The actual height is smooth on a multiple-point stratum near the event
(F l.587–601). -/
theorem FlagStratumChart.contDiffAt_height {M E : Type*} [TopologicalSpace M]
    [ChartedSpace FlagSourcePlane M] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
    {A : FlagFamily M} {k : ℕ} {q : A.multiple k}
    (d : FlagStratumChart (A.multiple k) q E) (i : Fin k) :
    ContDiffAt ℝ ∞ (d.height A i) 0 := by
  let get (z : E) := (d.time z, fun i =>
    chartAt FlagSourcePlane (q.val.2 i) ((d.chart z).val.2 i))
  have hg : get 0 = (q.val.1, FlagFamily.sourceChartCenter q.val.2) := by
    simp only [get, FlagStratumChart.time, d.centered]
    rfl
  have hs : ContDiffAt ℝ ∞ get 0 := d.smooth
  have hc := (A.contDiffAt_projectionInSourceCharts q.val.1 q.val.2 i).snd.snd
  have hcoord : ContinuousAt (fun z => (d.chart z).val.2 i) 0 :=
    ((continuous_apply i).comp (continuous_snd.comp continuous_subtypeVal)).continuousAt.comp
      (d.chart.continuousOn.continuousAt
        (d.chart.open_source.mem_nhds d.zero_mem))
  have hmem : (d.chart 0).val.2 i ∈ (chartAt FlagSourcePlane (q.val.2 i)).source := by
    rw [d.centered]
    exact mem_chart_source _ _
  have hm := hcoord.eventually
    ((chartAt FlagSourcePlane (q.val.2 i)).open_source.eventually_mem hmem)
  have hc' : ContDiffAt ℝ ∞ (fun z => (A.projectionInSourceCharts q.val.2 z i).2.2) (get 0) :=
    hg.symm ▸ hc
  refine (hc'.comp 0 hs).congr_of_eventuallyEq (hm.mono fun z hz => ?_)
  change A.height (d.time z) ((d.chart z).val.2 i) =
    A.height (d.time z) ((chartAt FlagSourcePlane (q.val.2 i)).symm
      (chartAt FlagSourcePlane (q.val.2 i) ((d.chart z).val.2 i)))
  rw [(chartAt FlagSourcePlane (q.val.2 i)).left_inv hz]

namespace FlagDoubleTimeChart

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  {A : FlagFamily M} {q : A.multiple 2} (d : FlagDoubleTimeChart A q)

/-- Smoothness of the actual height in double time coordinates (F l.587–601). -/
theorem contDiffAt_height [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M] :
    ContDiffAt ℝ ∞ (d.chart.height A 0) 0 :=
  d.chart.contDiffAt_height 0

/-- Both branches of the fold read the same strict order of actual depths
as the central pair (F l.587–601). -/
theorem eventually_depth_order :
    ∀ᶠ z : FlagSourcePlane in 𝓝 0, ∀ i j,
      A.depth (d.chart.time z) ((d.chart.chart z).val.2 i) <
        A.depth (d.chart.time z) ((d.chart.chart z).val.2 j) ↔
      A.depth q.val.1 (q.val.2 i) < A.depth q.val.1 (q.val.2 j) := by
  have hc := continuous_subtypeVal.continuousAt.comp
    (d.chart.chart.continuousOn.continuousAt (d.chart.chart.open_source.mem_nhds d.chart.zero_mem))
  have ht : Tendsto (fun z => (d.chart.chart z).val) (𝓝 (0 : FlagSourcePlane)) (𝓝 q.val) := by
    simpa only [ContinuousAt, Function.comp_def, d.chart.centered] using hc
  exact ht.eventually (A.eventually_depth_order_of_multiple q)

/-- Exact height fold in the original incidence stratum. For every positive
finite differentiability order the first coordinate remains elapsed outer
time, and the critical height and the signed quadratic term come from the
actual double locus (F l.587–601). -/
theorem exists_fold [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
    (n : ℕ) (hn : n ≠ 0)
    (hcrit : deriv (fun r => d.chart.height A 0 (0, r)) 0 = 0)
    (hfold : iteratedDeriv 2 (fun r => d.chart.height A 0 (0, r)) 0 ≠ 0) :
    ∃ (k : ℕ) (c : ℝ → ℝ)
      (K : OpenPartialHomeomorph FlagSourcePlane
        (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ ℝ)))),
      k ≤ 1 ∧ c 0 = 0 ∧ 0 ∈ K.source ∧ K 0 = (0, 0) ∧
      ContDiffOn ℝ n K K.source ∧ ContDiffOn ℝ n K.symm K.target ∧
      ∀ z ∈ K.source,
        d.chart.time z = q.val.1 + (K z).1 ∧
        d.chart.height A 0 z = d.chart.height A 0 (z.1, c z.1) + morseQuadratic k (K z).2 ∧
        (d.chart.chart z).val ∈ A.multiple 2 ∧
        ∀ i j, A.depth (d.chart.time z) ((d.chart.chart z).val.2 i) <
          A.depth (d.chart.time z) ((d.chart.chart z).val.2 j) ↔
          A.depth q.val.1 (q.val.2 i) < A.depth q.val.1 (q.val.2 j) := by
  let h := d.chart.height A 0
  let W : Set FlagSourcePlane := {z | d.chart.time z = q.val.1 + z.1 ∧
      ∀ i j, A.depth (d.chart.time z) ((d.chart.chart z).val.2 i) <
        A.depth (d.chart.time z) ((d.chart.chart z).val.2 j) ↔
        A.depth q.val.1 (q.val.2 i) < A.depth q.val.1 (q.val.2 j)}
  have hW : W ∈ 𝓝 (0 : FlagSourcePlane) := d.time_eq.and d.eventually_depth_order
  let m : ℕ∞ := (n : ℕ∞) + 2
  have hN : (↑(m + 1) : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have hNfinite : (↑(m + 1) : ℕ∞ω) ≠ ∞ := by
    intro he
    have he' : m + 1 = ⊤ := WithTop.coe_inj.mp he
    exact ENat.natCast_ne_top (n + 2 + 1) (by push_cast; exact he')
  obtain ⟨U, hU, hs⟩ := d.contDiffAt_height.contDiffOn hN (fun he => (hNfinite he).elim)
  have hUW : U ∩ W ∈ 𝓝 (0 : FlagSourcePlane) := inter_mem hU hW
  have hc : fderiv ℝ (fun r => h (0, r)) 0 = 0 :=
    ContinuousLinearMap.ext fun v => by
      simp [h, hcrit]
  have hH := isInvertible_fderiv_fderiv_iff_iteratedDeriv_two_ne_zero.mpr hfold
  obtain ⟨c, V, hV, hV0, hc0, hcs, -, hcc, -⟩ :=
    exists_vertical_critical_section_of_contDiffOn (n := m)
      hUW (hs.mono inter_subset_left) hc hH (by simp [m])
  obtain ⟨K, V', Z, -, -, hV'0, hZ0, -, hsource, hKsub, hKfst, hKc, -, hKs, hKi, hKh⟩ :=
    exists_normalized_splitting_chart_of_contDiffOn (n := (n : ℕ∞))
      (by simpa only [hc0, Prod.mk_zero_zero] using hUW)
      (ContDiffOn.of_le (hs.mono inter_subset_left) (WithTop.coe_le_coe.mpr le_self_add))
      hV hV0 hcs hcc (by simpa only [hc0] using hH) (by simpa using hn)
  let k := morseIndex (fun r : ℝ => h (0, r)) 0
  have hk : k ≤ 1 := by simpa only [Module.finrank_self] using
    (morseIndex_le_finrank (f := fun r : ℝ => h (0, r)) (x := 0))
  have hK0 : (0 : FlagSourcePlane) ∈ K.source := hsource.symm ▸
    ⟨hV'0, by simpa only [Prod.fst_zero, Prod.snd_zero, hc0, sub_zero] using hZ0⟩
  refine ⟨k, c, K, hk, hc0, hK0, by simpa only [hc0, Prod.mk_zero_zero] using hKc 0,
    hKs, hKi, fun z hz => ?_⟩
  have hzW := (hKsub hz).2
  exact ⟨(hKfst z).symm ▸ hzW.1, by simpa only [hc0, k, morseQuadratic] using hKh z hz,
    (d.chart.chart z).property, hzW.2⟩

end FlagDoubleTimeChart

end ExoticS4.Movie
