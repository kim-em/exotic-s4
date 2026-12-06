module

public import ExoticS4.Lib.Movie.ProjectionTangencyReading
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import TauCeti.Analysis.Calculus.ContDiff.Prod

/-!
# Critical values on the two branches of an MM9 cusp

F l.587–601. A tie between two critical values on a fixed double fiber would
force a zero of the third height derivative between them by Rolle's theorem.
The cubic minor excludes this on a single box for all nearby outer times.
-/

public section

namespace ExoticS4.Movie

open Filter Set
open scoped ContDiff Topology Manifold

private theorem ne_of_cubic {f : ℝ → ℝ} {x y : ℝ} (hxy : x < y)
    (hf : ContinuousOn f (Icc x y)) (h1 : ContinuousOn (deriv f) (Icc x y))
    (h2 : ContinuousOn (deriv (deriv f)) (Icc x y))
    (h3 : ∀ z ∈ Ioo x y, deriv (deriv (deriv f)) z ≠ 0)
    (hx : deriv f x = 0) (hy : deriv f y = 0) : f x ≠ f y :=
  fun he =>
    let ⟨_, hm, hm0⟩ := exists_deriv_eq_zero hxy hf he
    let ⟨_, hu, hu0⟩ := exists_deriv_eq_zero hm.1 (h1.mono (Icc_subset_Icc_right hm.2.le))
      (hx.trans hm0.symm)
    let ⟨_, hv, hv0⟩ := exists_deriv_eq_zero hm.2 (h1.mono (Icc_subset_Icc_left hm.1.le))
      (hm0.trans hy.symm)
    let ⟨w, hw, hw0⟩ := exists_deriv_eq_zero (hu.2.trans hv.1)
      (h2.mono (Icc_subset_Icc hu.1.le hv.2.le)) (hu0.trans hv0.symm)
    h3 w ⟨hu.1.trans hw.1, hw.2.trans hv.2⟩ hw0

/-- In one fixed interval around the cusp, physical movie height separates
all distinct critical points of each nearby actual fixed-time double curve.
The result works on both time sides and for either sign of the cubic. -/
theorem FlagDoubleTimeChart.eventually_injOn_critical_height {M : Type*}
    [TopologicalSpace M] [ChartedSpace FlagSourcePlane M] [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
    {A : FlagFamily M} {q : A.multiple 2} (D : FlagDoubleTimeChart A q)
    (h : IsDoubleHeightCusp (D.chart.height A 0)) :
    ∃ V ∈ 𝓝 (0 : ℝ), ∀ᶠ s : ℝ in 𝓝 0,
      InjOn (fun x => D.chart.height A 0 (s, x))
        {x ∈ V | deriv (fun y => D.chart.height A 0 (s, y)) x = 0} :=
  let H := D.chart.height A 0
  let f (s x : ℝ) := H (s, x)
  have hH := D.contDiffAt_height
  have h1 := hH.contDiffAt_deriv_snd (m := ∞) (by simp)
  have h2 := h1.contDiffAt_deriv_snd (m := ∞) (by simp)
  have h3 := h2.contDiffAt_deriv_snd (m := ∞) (by simp)
  have nonzero : deriv (deriv (deriv (f 0))) 0 ≠ 0 := by
    simpa [f, H, iteratedDeriv_succ] using h.2.2.1
  have good := (hH.of_le (m := 0) (by simp)).eventually (by simp)
  have good1 := (h1.of_le (m := 0) (by simp)).eventually (by simp)
  have good2 := (h2.of_le (m := 0) (by simp)).eventually (by simp)
  let ⟨S, hS, V, hV, box⟩ := mem_nhds_prod_iff.mp
    (good.and (good1.and (good2.and (h3.continuousAt.eventually_ne nonzero))))
  let ⟨l, u, h0, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hV
  ⟨Ioo l u, Ioo_mem_nhds h0.1 h0.2,
    (show ∀ᶠ s : ℝ in 𝓝 0, s ∈ S from hS).mono fun s hs =>
      have sep {x y : ℝ} (hx : x ∈ Ioo l u) (hy : y ∈ Ioo l u) (hlt : x < y)
          (hc : deriv (f s) x = 0) (hd : deriv (f s) y = 0) : f s x ≠ f s y :=
        have hb {v} (hv : v ∈ Icc x y) := box ⟨hs, hsub (Icc_subset_Ioo hx.1 hy.2 hv)⟩
        ne_of_cubic hlt (fun _ hv => ((hb hv).1.comp _ (contDiff_prodMk_right s).contDiffAt
            |>.continuousAt).continuousWithinAt)
          (fun _ hv => ((hb hv).2.1.comp _ (contDiff_prodMk_right s).contDiffAt
            |>.continuousAt).continuousWithinAt)
          (fun _ hv => ((hb hv).2.2.1.comp _ (contDiff_prodMk_right s).contDiffAt
            |>.continuousAt).continuousWithinAt)
          (fun _ hv => (hb ⟨hv.1.le, hv.2.le⟩).2.2.2) hc hd
      fun _ hx _ hy he => le_antisymm (le_of_not_gt fun ht => sep hy.1 hx.1 ht hy.2 hx.2 he.symm)
        (le_of_not_gt fun ht => sep hx.1 hy.1 ht hx.2 hy.2 he)⟩

end ExoticS4.Movie
