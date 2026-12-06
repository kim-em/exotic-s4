module

public import ExoticS4.Lib.Movie.MM8SeparateSheet
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Relative normals at a frozen crossing

F l.587–601. Use the two *actual* local separate-sheet equations as planar
coordinates at a transverse crossing. Neither frozen sheet is displaced.
The new coordinates keep outer time and movie height.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.FlagFamily

open Filter Function Set
open scoped ContDiff Manifold Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M] {A : FlagFamily M} {s : ℝ} {x : Fin 2 → M}

/-- Prescribe the two normal velocities and the common height velocity by
moving a single projected point. Use the still crossing to correct two
candidate velocities by sheet tangents until they coincide (F l.599–601). -/
theorem IsTransverseStillPair.surjective_normals (hr : A.IsTransverseStillPair s x)
    (N : Fin 2 → FlagProjectionSpace →L[ℝ] ℝ) (c : Fin 2 → ℝ)
    (unit : ∀ i, N i (-c i, 1, 0) = 1)
    (ann : ∀ i, (N i).comp (A.projectedSheetDerivative s (x i)) = 0) :
    Surjective (fun v : FlagProjectionSpace => (N 0 v, N 1 v, v.2.2)) := by
  intro r
  let L (i : Fin 2) := A.projectedSheetDerivative s (x i)
  let height : FlagProjectionSpace := (0, 0, r.2.2)
  let V (i : Fin 2) (u : ℝ) := height + (u - N i height) • (-c i, 1, 0)
  have hn (i : Fin 2) (u : ℝ) : N i (V i u) = u := by
    simp only [V, map_add, map_smul, unit, smul_eq_mul, mul_one, add_sub_cancel]
  have ht (i : Fin 2) (u : ℝ) : (V i u).2.2 = r.2.2 := by simp [V, height]
  obtain ⟨w, hw⟩ := hr.surjective_tangents ((fun _ => V 0 r.1 - V 1 r.2.1), 0)
  have he : L 1 (w 1) - L 0 (w 0) = V 0 r.1 - V 1 r.2.1 := congrFun (congrArg Prod.fst hw) 0
  have hv : V 0 r.1 + L 0 (w 0) = V 1 r.2.1 + L 1 (w 1) := by linear_combination -he
  have hz (i : Fin 2) : N i (L i (w i)) = 0 := DFunLike.congr_fun (ann i) (w i)
  refine ⟨V 0 r.1 + L 0 (w 0), Prod.ext ?_ (Prod.ext ?_ ?_)⟩
  · change N 0 (V 0 r.1 + L 0 (w 0)) = _
    rw [map_add, hn, hz, add_zero]
  · change N 1 (V 0 r.1 + L 0 (w 0)) = _
    rw [hv, map_add, hn, hz, add_zero]
  · exact (congrArg₂ (· + ·) (ht 0 r.1) (congrArg Prod.snd hw)).trans (add_zero _)

/-- Append a second frozen sheet to a previously checked event involving the
first frozen sheet. The old equations may have arbitrary jet order. The
geometric input on their symmetry is that common still translations tangent
to the first sheet lift in their kernel. The transverse crossing supplies
such a translation with any requested second normal velocity (F l.599–601). -/
theorem IsTransverseStillPair.rank_with_extra_frozen
    {J R : Type*} [NormedAddCommGroup J] [NormedSpace ℝ J]
    [NormedAddCommGroup R] [NormedSpace ℝ R] (hr : A.IsTransverseStillPair s x)
    (N : Fin 2 → FlagProjectionSpace →L[ℝ] ℝ) (c : Fin 2 → ℝ)
    (unit : ∀ i, N i (-c i, 1, 0) = 1)
    (ann : ∀ i, (N i).comp (A.projectedSheetDerivative s (x i)) = 0)
    (old : J →L[ℝ] R) (point : J →L[ℝ] FlagProjectionSpace) (rank : Surjective old)
    (translate : ∀ w : FlagProjectionSpace, w.2.2 = 0 → N 0 w = 0 →
      ∃ j, old j = 0 ∧ point j = w) :
    Surjective (old.prod ((N 1).comp point)) := by
  rintro ⟨u, r⟩
  obtain ⟨j, hj⟩ := rank u
  obtain ⟨w, hw⟩ := hr.surjective_normals N c unit ann (0, r - N 1 (point j), 0)
  obtain ⟨v, hv, hp⟩ := translate w (congrArg (fun t => t.2.2) hw) (congrArg Prod.fst hw)
  have hn : N 1 w = r - N 1 (point j) := congrArg (fun t => t.2.1) hw
  exact ⟨j + v, Prod.ext (by simp [hj, hv])
    (by simp [map_add, hp, hn])⟩

/-- Simultaneous local straightening of two frozen regular sheets in the
actual family. Both zero equations recover the original lifted source
charts. The common coordinates retain outer time and height on the entire
chart, including for additional active sheets (F l.587–601). -/
theorem exists_frozen_crossing_coordinates (hr : A.IsTransverseStillPair s x)
    {y : FlagProjectionSpace} (center : ∀ i, A.projection s (x i) = y)
    (imm : ∀ i, ¬ A.IsBranch s (x i)) (height : ∀ i, ¬ A.IsHeightCritical s (x i)) :
    ∃ (c : Fin 2 → ℝ) (B : ∀ i, BraidChart A s (x i) (c i))
      (Q : Fin 2 → ℝ × FlagProjectionSpace → ℝ)
      (C : OpenPartialHomeomorph (ℝ × FlagProjectionSpace) (ℝ × FlagProjectionSpace)),
      (s, y) ∈ C.source ∧ ContDiffAt ℝ ∞ C.symm (C (s, y)) ∧
      (∀ i, ContDiff ℝ ∞ (Q i)) ∧
      (∀ z, C z = (z.1, Q 0 z, Q 1 z, z.2.2.2)) ∧
      ∀ i, ∀ᶠ z in 𝓝 (s, y), Q i z = 0 ↔
        (A.sourceLift (x i) (z.1, (B i).source (z.1, heightAxis (c i) z.2))).1 = z.2 := by
  choose c B Q smooth shift eqn sheet using
    fun i => A.exists_separateSheetEquation (imm i) (height i)
  let N (i : Fin 2) := fderiv ℝ (fun v => Q i (s, v)) y
  have hn (i : Fin 2) : N i (-c i, 1, 0) = 1 ∧
      (N i).comp (A.projectedSheetDerivative s (x i)) = 0 :=
    by simpa only [N, center i] using A.separateSheet_normal (smooth i) (shift i) (sheet i)
  let F (z : ℝ × FlagProjectionSpace) := (z.1, Q 0 z, Q 1 z, z.2.2.2)
  have hf : ContDiff ℝ ∞ F :=
    contDiff_fst.prodMk ((smooth 0).prodMk ((smooth 1).prodMk contDiff_snd.snd.snd))
  let D := fderiv ℝ F (s, y)
  have hd : HasFDerivAt F D (s, y) := (hf.differentiable (by simp) _).hasFDerivAt
  have hfst : (ContinuousLinearMap.fst ℝ ℝ FlagProjectionSpace).comp D =
      ContinuousLinearMap.fst ℝ ℝ FlagProjectionSpace := hd.fst.unique hasFDerivAt_fst
  have hv (i : Fin 2) : HasFDerivAt (fun v => Q i (s, v)) (N i) y :=
    (((smooth i).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) y).hasFDerivAt
  have hh := (hasFDerivAt_id (𝕜 := ℝ) y).snd.snd
  have hblock := (hd.snd.comp y (hasFDerivAt_prodMk_right s y)).unique
    ((hv 0).prodMk ((hv 1).prodMk hh))
  have hi : D.IsInvertible := ContinuousLinearMap.isInvertible_iff_of_fst_comp_eq hfst |>.mpr
    ((ContinuousLinearMap.isInvertible_iff_surjective_of_finrank_eq rfl).mpr
      (hblock.symm ▸ hr.surjective_normals N c (fun i => (hn i).1) (fun i => (hn i).2)))
  obtain ⟨e, he⟩ := hi
  have hde : HasFDerivAt F (e : _ ≃L[ℝ] _).toContinuousLinearMap (s, y) := he.symm ▸ hd
  exact ⟨c, B, Q, hf.contDiffAt.toOpenPartialHomeomorph F hde (by simp),
    hf.contDiffAt.mem_toOpenPartialHomeomorph_source hde (by simp),
    hf.contDiffAt.to_localInverse hde (by simp), smooth, fun _ => rfl,
    fun i => center i ▸ eqn i⟩

/-- A frozen transverse double has no R2 in any actual immersed double-time
chart. A zero height derivative would kill the nonzero fibre tangent in the
invertible fixed-time pair equation (F l.587–601). -/
theorem IsTransverseStillPair.double_height_deriv_ne {q : A.multiple 2}
    (hr : A.IsTransverseStillPair q.val.1 q.val.2) (d : FlagDoubleTimeChart A q) :
    deriv (fun r => d.chart.height A 0 (0, r)) 0 ≠ 0 := by
  let x := q.val.2
  let get (z : FlagSourcePlane) := (d.chart.time z, fun i =>
    chartAt FlagSourcePlane (x i) ((d.chart.chart z).val.2 i))
  have h0 : get 0 = (q.val.1, sourceChartCenter x) := by
    simp only [get, FlagStratumChart.time, d.chart.centered]
    rfl
  let v := fderiv ℝ get 0 (0, 1)
  have line : HasDerivAt (fun r : ℝ => ((0, r) : FlagSourcePlane)) (0, 1) 0 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
  have dg : HasDerivAt (fun r : ℝ => get (0, r)) v 0 :=
    (d.chart.smooth.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 line
  have near := d.chart.chart.continuousOn.continuousAt
    (d.chart.chart.open_source.mem_nhds d.chart.zero_mem)
  have hm (i : Fin 2) : ∀ᶠ z in 𝓝 (0 : FlagSourcePlane),
      (d.chart.chart z).val.2 i ∈ (chartAt FlagSourcePlane (x i)).source :=
    ((continuous_apply i).continuousAt.comp
      (continuous_snd.continuousAt.comp (continuous_subtypeVal.continuousAt.comp near))).eventually
        ((chartAt FlagSourcePlane (x i)).open_source.eventually_mem
          (by change (d.chart.chart 0).val.2 i ∈ _
              rw [d.chart.centered]
              exact mem_chart_source _ _))
  have eqn : (fun z => A.pairValues x (get z)) =ᶠ[𝓝 (0 : FlagSourcePlane)]
      fun z => (0, d.chart.height A 0 z) := (eventually_all.mpr hm).mono fun z hz => by
    have h (i : Fin 2) := (chartAt FlagSourcePlane (x i)).left_inv (hz i)
    refine Prod.ext (funext fun i => ?_) ?_
    · change A.projection _ ((chartAt _ _).symm _) - A.projection _ ((chartAt _ _).symm _) = 0
      rw [h i.succ, h 0]
      exact sub_eq_zero.mpr ((d.chart.chart z).property.2 i.succ 0)
    · exact congrArg (A.height (d.chart.time z)) (h 0)
  have clock : (fun r : ℝ => (get (0, r)).1) =ᶠ[𝓝 0] fun _ => q.val.1 :=
    (line.continuousAt.tendsto.eventually d.time_eq).mono fun _ hz => hz.trans (add_zero _)
  have dt : HasDerivAt (fun r : ℝ => (get (0, r)).1) v.1 0 :=
    (ContinuousLinearMap.fst ℝ ℝ (Fin 2 → FlagSourcePlane)).hasFDerivAt.comp_hasDerivAt 0 dg
  have ht : v.1 = 0 := dt.deriv.symm.trans (clock.deriv_eq.trans (by simp))
  let D := fderiv ℝ (A.pairValues x) (q.val.1, sourceChartCenter x)
  have hd : HasFDerivAt (A.pairValues x) D (get 0) :=
    h0.symm ▸ ((A.contDiffAt_pairValues q.val.1 x).differentiableAt (by simp)).hasFDerivAt
  have traced := (hd.comp_hasDerivAt 0 dg).congr_of_eventuallyEq
    (eqn.comp_tendsto line.continuousAt.tendsto).symm
  intro critical
  have d₁ : HasDerivAt (fun _ : ℝ => (0 : Fin 1 → FlagProjectionSpace)) (D v).1 0 :=
    (ContinuousLinearMap.fst ℝ (Fin 1 → FlagProjectionSpace) ℝ).hasFDerivAt.comp_hasDerivAt 0 traced
  have d₂ : HasDerivAt (fun r => d.chart.height A 0 (0, r)) (D v).2 0 :=
    (ContinuousLinearMap.snd ℝ (Fin 1 → FlagProjectionSpace) ℝ).hasFDerivAt.comp_hasDerivAt 0 traced
  have hv : D v = 0 := Prod.ext (d₁.deriv.symm.trans (by simp)) (d₂.deriv.symm.trans critical)
  have inj := hr.isInvertible_pairValues.injective
  have hin : (ContinuousLinearMap.inr ℝ ℝ _ v.2) = v := Prod.ext ht.symm rfl
  have hv₂ : v.2 = 0 := inj (show (D.comp (ContinuousLinearMap.inr ℝ ℝ _)) v.2 = _ from
    ((congrArg D hin).trans hv).trans (D.comp (ContinuousLinearMap.inr ℝ ℝ _)).map_zero.symm)
  have hdir := d.chart.immersion ((Prod.ext ht hv₂).trans (fderiv ℝ get 0).map_zero.symm)
  exact one_ne_zero (congrArg Prod.snd hdir)

end ExoticS4.Movie.FlagFamily
