module

public import ExoticS4.Lib.Movie.MM6HeightExclusion
public import ExoticS4.Lib.Movie.ProjectionTangencyReading
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Calculus.Morse.CriticalPointContinuation

/-!
# From the actual MM6 passage to its quadratic height gap

F l.587–601. The time-normalized double stratum carries the physical movie
height. The transverse triple track comes from the geometric passage predicate.
The Morse Hessian constructs the missing moving R2 as the unique critical point
of the double fiber in the germ.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Filter Set TauCeti
open scoped ContDiff Manifold Topology

/-- Construct the solved height chart directly on the time-normalized double
and identify every nearby critical point on its time fiber (F l.599–601). -/
theorem exists_mm6Chart_of_passage {H : ℝ × ℝ → ℝ} (hH : ContDiffAt ℝ ∞ H 0)
    {r : ℝ → ℝ} (hr : ContDiffAt ℝ ∞ r 0) (hr0 : r 0 = 0)
    (hm : FlagConfiguration.IsMorseDoubleHeight H)
    (hp : FlagConfiguration.CrossesDoubleExtremum H r) :
    ∃ c : MM6HeightChart 0, c.height = (fun s x => H (s, x)) ∧ c.triple = r ∧ c.pair 0 = 0 ∧
      ∀ᶠ z : ℝ × ℝ in 𝓝 0, deriv (c.height z.1) z.2 = 0 ↔ z.2 = c.pair z.1 :=
  let ⟨W, hW, hHW⟩ := hH.contDiffOn (m := 2) (by simp) (by simp)
  have crit : fderiv ℝ (fun x => H (0, x)) 0 = 0 :=
    ContinuousLinearMap.ext fun x => by simp [hm.1]
  let ⟨a, U, hU, hU0, ha0, ha, _, _, hgraph⟩ := exists_vertical_critical_section_of_contDiffOn
    (n := 1) (f := H) (a := 0) (c := 0) hW hHW crit
    (isInvertible_fderiv_fderiv_iff_iteratedDeriv_two_ne_zero.mpr hm.2) (by decide)
  have ha' := (ha.contDiffAt (hU.mem_nhds hU0)).differentiableAt (by decide)
  have hnear : ∀ᶠ z : ℝ × ℝ in 𝓝 0, deriv (fun x => H (z.1, x)) z.2 = 0 ↔ z.2 = a z.1 :=
    hgraph.mono fun z hz =>
      (show deriv (fun x => H (z.1, x)) z.2 = 0 ↔ fderiv ℝ (fun x => H (z.1, x)) z.2 = 0 from
        ⟨fun hd => ContinuousLinearMap.ext fun x => by simp [hd],
          fun hd => by simp [← fderiv_apply_one_eq_deriv, hd]⟩).trans hz
  have ta : Tendsto a (𝓝 0) (𝓝 0) := by simpa [ha0] using ha'.continuousAt.tendsto
  have tr : Tendsto r (𝓝 0) (𝓝 0) := by simpa [hr0] using hr.continuousAt.tendsto
  have hg : Tendsto (fun s => (s, a s)) (𝓝 0) (𝓝 0) := tendsto_id.prodMk_nhds ta
  have h2 := (hH.of_le (m := 2) (by simp)).eventually (by simp)
  have hstat := (hg.eventually (hnear.and h2)).mono fun s hs =>
    (((hs.2.comp (a s) (contDiff_prodMk_right s).contDiffAt).differentiableAt
      (by decide)).hasDerivAt.congr_deriv (hs.1.mpr rfl))
  let ⟨S, hS, V, hV, hSV⟩ := mem_nhds_prod_iff.mp hW
  have hsegment := tendsto_smallSets_iff.mp (ta.uIcc tr) V hV
  have hfib := ((show ∀ᶠ s : ℝ in 𝓝 0, s ∈ S from hS).and hsegment).mono fun s hs =>
    hHW.comp (contDiff_prodMk_right s).contDiffOn (fun x hx => hSV ⟨hs.1, hs.2 hx⟩)
  have hSlope := hH.contDiffAt_deriv_snd (m := ∞) (by simp)
  have hCurv := (hSlope.contDiffAt_deriv_snd (m := 1) (by simp)).continuousAt
  let c : MM6HeightChart 0 := {
    height := (fun s x => H (s, x))
    pair := a
    triple := r
    collision := hr0.trans ha0.symm
    pair_diff := ha'
    triple_diff := hr.differentiableAt (by simp)
    slope_diff := by simpa [ha0, Prod.mk_zero_zero] using hSlope.differentiableAt (by simp)
    transverse := hp
    smooth_fiber := hfib
    critical := hstat
    curvature_cont := by simpa [ha0, iteratedDeriv_succ, Prod.mk_zero_zero] using hCurv
    morse := by simpa [ha0, Prod.mk_zero_zero] using hm.2 }
  ⟨c, rfl, rfl, ha0, hnear⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M] {A : FlagFamily M}

/-- At an actual triple crossing an R2, the selected double has a unique
moving critical point. Its physical height differs at every nearby noncentral
time from the height of the actual triple on the selected source. -/
theorem FlagConfiguration.mm6Passage.exists_isolated_heights {q : A.multiple 3}
    (h : FlagConfiguration.mm6Passage q) :
    ∃ (pick : Fin 2 ↪ Fin 3) (d : A.multiple 2) (D : FlagDoubleTimeChart A d)
        (T : FlagStratumChart (A.multiple 3) q ℝ) (c : MM6HeightChart 0),
      d.val = (q.val.1, q.val.2 ∘ pick) ∧ c.pair 0 = 0 ∧
      c.height = (fun s x => D.chart.height A 0 (s, x)) ∧
      (∀ᶠ z : FlagSourcePlane in 𝓝 0, deriv (c.height z.1) z.2 = 0 ↔ z.2 = c.pair z.1) ∧
      ∀ᶠ s in 𝓝 0, D.chart.time (s, c.pair s) = q.val.1 + s ∧ T.time s = q.val.1 + s ∧
        T.height A (pick 0) s = c.height s (c.triple s) ∧
        (T.height A (pick 0) s = c.height s (c.pair s) → s = 0) :=
  let ⟨_, _, pick, D, T, r, hr0, hr, tracks, hm, hp, _⟩ := h
  let ⟨c, hc, htr, hc0, huniq⟩ := exists_mm6Chart_of_passage D.contDiffAt_height hr hr0 hm hp
  have read (f : ℝ → ℝ) (hf : ContinuousAt f 0) (h0 : f 0 = 0) :
      Tendsto (fun s => (s, f s)) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds (by simpa [h0] using hf.tendsto)
  have hPair := (read _ c.pair_diff.continuousAt hc0).eventually D.time_eq
  have hTriple := (read _ hr.continuousAt hr0).eventually D.time_eq
  ⟨pick, _, D, T, c, rfl, hc0, hc, huniq,
    (tracks.and (hPair.and (hTriple.and c.eventually_height_eq_imp))).mono
      fun s ⟨⟨ht, he⟩, hpair, hd, hgap⟩ =>
        have same : T.height A (pick 0) s = c.height s (c.triple s) := by
          simp only [hc, htr, FlagStratumChart.height, ht, hd, he, Function.comp_apply]
        ⟨hpair, ht, same, fun hEq => hgap (same.symm.trans hEq)⟩⟩

end ExoticS4.Movie
