import ExoticS4.Paper.Manifold.StationaryNodeCorePath
import ExoticS4.Paper.Manifold.StationaryNodeEscape

/-!
# Escape of the actual polygon-0 inter-strip connector

At the inner cap radius the initial cable band approaches its lower edge,
and the terminal seam-five radius is bounded by the original cuff depth.
The interpolated base coordinate therefore tends to the missing C base
point for any choice of time along the connector (X l.537–539, 692–711).
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology
open scoped unitInterval

namespace ExoticS4.KnotBar.CableBar

open BarPantsCollar

private theorem cable_radius_fourth (s : cuffRegion fixedCuffBase) :
    ‖(outerCableNodeParam s (outerCrossingBand s)).2 - 1‖ ^ 4 ≤ 16 * cuffDepth s := by
  let h := outerCrossingBand s
  let r := ‖(outerCableNodeParam s h).2 - 1‖
  have he := taperedRightCollar_edge_estimate (s.val, h)
  have heq : filledBase (taperedRightCollar (s.val, h)) = (outerCableNodeParam s h).2 :=
    taperedRightCollar_base _
  rw [heq] at he
  change (2 - (1 / 2 + 4 * cuffDepth s)) * r ^ 4 / 2 ≤ 1 / 2 + 4 * cuffDepth s - 1 / 2 at he
  change r ^ 4 ≤ _
  have hn : 0 ≤ 1 - 4 * cuffDepth s := by linarith [(cuffDepth_bounds s).2]
  nlinarith [mul_nonneg hn (show 0 ≤ r ^ 4 by positivity)]

private theorem final_radius_lt_depth (s : cuffRegion fixedCuffBase) (h : Band) :
    let p := outerCableSeamFiveParameter s h
    baseSeamRadius p.2.1 p.2.2 < cuffDepth s := by
  let p := outerCableSeamFiveParameter s h
  have ht := pantsTaper_le_norm_sq (p.2.1 : ℂ)
  rw [outerCableSeamFiveParameter_norm s h] at ht
  have hf := baseSeamRadius_lt_bound p.2.1.property p.2.2
  have h := cuffDepth_bounds s
  change baseSeamRadius p.2.1 p.2.2 < _
  nlinarith [mul_nonneg h.1.le (sub_nonneg.mpr h.2.le)]

private theorem initial_radius_eventually {ι : Type*} {l : Filter ι}
    (s : ι → cuffRegion fixedCuffBase) (hd : Tendsto (fun i ↦ cuffDepth (s i)) l (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ‖(outerCableNodeParam (s i) (outerCrossingBand (s i))).2 - 1‖ < ε := by
  filter_upwards [hd.eventually_lt_const (show 0 < ε ^ 4 / 16 by positivity)] with i hi
  by_contra! h
  have hh := (pow_le_pow_left₀ hε.le h 4).trans (cable_radius_fourth (s i))
  linarith

private theorem connector_base_dist (s : cuffRegion fixedCuffBase) (t : I) :
    let h := outerCrossingBand s
    let p := outerCableSeamFiveParameter s h
    dist (filledBase (outerCableCoreConnector s h t)) 1 =
      AffineMap.lineMap ‖(outerCableNodeParam s h).2 - 1‖ (baseSeamRadius p.2.1 p.2.2) (t : ℝ) := by
  dsimp only
  rw [dist_eq_norm, filledBase_eq_slotFiveSevenChart (outerCableCoreConnector_phases _ _ _).1]
  exact outerCableCoreConnector_baseRadius _ _ _

private theorem interpolate_lt {a b ε : ℝ} (ha : a < ε) (hb : b < ε) (t : I) :
    AffineMap.lineMap a b (t : ℝ) < ε :=
  (convex_Iio ε).lineMap_mem ha hb t.property

/-- Along any family of times on the tapered connector its physical base
tends to 1 as the section depth tends to zero. -/
theorem outerCableCoreConnector_base_tendsto {ι : Type*} {l : Filter ι}
    (s : ι → cuffRegion fixedCuffBase) (t : ι → I) (hd : Tendsto (fun i ↦ cuffDepth (s i)) l (𝓝 0)) :
    Tendsto (fun i ↦ filledBase (outerCableCoreConnector (s i) (outerCrossingBand (s i)) (t i))) l (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  refine ((initial_radius_eventually s hd hε).and (hd.eventually_lt_const hε)).mono ?_
  rintro i ⟨hi, hi'⟩
  have hf := (final_radius_lt_depth (s i) (outerCrossingBand (s i))).trans hi'
  exact (connector_base_dist (s i) (t i)).trans_lt (interpolate_lt hi hf (t i))

/-- No interpolated point of these inter-strip connectors has a physical
limit at the cap's inner radius, even if the connector time varies. -/
theorem outerCableCoreConnector_no_limit {ι : Type*} {l : Filter ι} [NeBot l]
    (s : ι → cuffRegion fixedCuffBase) (t : ι → I) (hd : Tendsto (fun i ↦ cuffDepth (s i)) l (𝓝 0))
    (x : OSpace) : ¬ Tendsto (fun i ↦ outerCableCoreConnector (s i) (outerCrossingBand (s i)) (t i)) l (𝓝 x) :=
  slotFiveSevenChart_no_limit_at_one _ (.of_forall fun i ↦ (outerCableCoreConnector_phases (s i) (outerCrossingBand (s i)) (t i)).1)
    (outerCableCoreConnector_base_tendsto s t hd) x

/-- A cuff-depth escape estimate on any parameter family excludes its graph
from the inner cap circle for every choice of normal angle. -/
theorem cuffDepth_inner_notMem_closure_of {P W : Type*} [TopologicalSpace W]
    (s : P → cuffRegion fixedCuffBase) (point : P → W)
    (escape : ∀ (l : Filter P), l.NeBot →
      Tendsto (fun p ↦ cuffDepth (s p)) l (𝓝 0) → ∀ x, ¬ Tendsto point l (𝓝 x))
    (cap : P → PolygonCap.Cap)
    (hr : ∀ p, ‖((cap p).2 : ℂ)‖ = 1 / 2 + 2 * cuffDepth (s p))
    (x : W) (z : PolygonCap.Cap) (hz : ‖(z.2 : ℂ)‖ = 1 / 2) :
    (x, z) ∉ closure (range fun p ↦ (point p, cap p)) := by
  let G (p : P) := (point p, cap p)
  let F := comap G (𝓝 (x, z))
  intro he
  have : F.NeBot := comap_neBot_iff.mpr fun U hU ↦ by
    obtain ⟨_, hm, p, rfl⟩ := mem_closure_iff_nhds.mp he U hU
    exact ⟨p, hm⟩
  have hg : Tendsto G F (𝓝 (x, z)) := tendsto_comap
  have hc : Continuous (fun q : PolygonCap.Cap ↦ ‖(q.2 : ℂ)‖) := (continuous_subtypeVal.comp continuous_snd).norm
  have hcap : Tendsto cap F (𝓝 z) := continuous_snd.continuousAt.tendsto.comp hg
  have hrad : Tendsto (fun p ↦ ‖((cap p).2 : ℂ)‖) F (𝓝 (1 / 2)) := hz ▸ hc.continuousAt.tendsto.comp hcap
  simp only [hr] at hrad
  have hd := (hrad.sub_const (1 / 2)).div_const 2
  simp only [add_sub_cancel_left, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), sub_self, zero_div] at hd
  exact escape F this hd x (continuous_fst.continuousAt.tendsto.comp hg)

/-- A cuff-depth escape estimate rules out graph accumulation at the cap's
inner radius for any normal angle with the prescribed radial coordinate. -/
theorem cuffDepth_inner_notMem_closure {W : Type*} [TopologicalSpace W]
    (point : cuffRegion fixedCuffBase × I → W)
    (escape : ∀ (l : Filter (cuffRegion fixedCuffBase × I)), l.NeBot →
      Tendsto (fun p ↦ cuffDepth p.1) l (𝓝 0) → ∀ x, ¬ Tendsto point l (𝓝 x))
    (cap : cuffRegion fixedCuffBase × I → PolygonCap.Cap)
    (hr : ∀ p, ‖((cap p).2 : ℂ)‖ = 1 / 2 + 2 * cuffDepth p.1)
    (x : W) (z : PolygonCap.Cap) (hz : ‖(z.2 : ℂ)‖ = 1 / 2) :
    (x, z) ∉ closure (range fun p ↦ (point p, cap p)) :=
  cuffDepth_inner_notMem_closure_of Prod.fst point escape cap hr x z hz

/-- The connector supplies the inner-radius exclusion in the physical
corner for every cap parametrization with the cable sector's radial
coordinate. This statement leaves the normal angle free. -/
theorem outerCableCoreConnector_inner_notMem_closure
    (cap : cuffRegion fixedCuffBase × I → PolygonCap.Cap)
    (hr : ∀ p, ‖((cap p).2 : ℂ)‖ = 1 / 2 + 2 * cuffDepth p.1)
    (x : OSpace) (z : PolygonCap.Cap) (hz : ‖(z.2 : ℂ)‖ = 1 / 2) :
    (x, z) ∉ closure (range fun p : cuffRegion fixedCuffBase × I ↦
      (outerCableCoreConnector p.1 (outerCrossingBand p.1) p.2, cap p)) := by
  apply cuffDepth_inner_notMem_closure _ _ cap hr x z hz
  intro l hl hd
  exact outerCableCoreConnector_no_limit Prod.fst Prod.snd hd

end ExoticS4.KnotBar.CableBar
