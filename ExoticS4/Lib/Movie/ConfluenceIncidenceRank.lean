module

public import ExoticS4.Lib.Movie.FlagQuadrupleAxis
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Algebra.Module.LinearMap.DivisionRing
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic

/-!
# Descending total incidence rank to common graph coordinates

F l.587–601, MM3–MM5. A pure lateral difference isolates precisely the
uneliminated rows of the physical multisheet incidence at a confluence.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.FlagFamily

open Function Filter
open scoped ContDiff Manifold Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
    [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M] {A : FlagFamily M}

/-- Once the actual sheets are graphs of lateral position over common
(time, height, axis), their lateral differences have full joint rank.
The hypothesis is equality of germs of the actual projections. For a
double this gives the nonzero scalar differential (F l.599–601). -/
theorem IsRegularMultiple.graph_difference_rank {k : ℕ} {q : A.multiple (k + 1)}
    (hr : A.IsRegularMultiple q) (c : ℝ) (g : Fin (k + 1) → ℝ × FlagSourcePlane → ℝ) :
    let z := (q.val.1, sourceChartCenter q.val.2)
    let P (i) (w) := A.projectionInSourceCharts q.val.2 w i
    let base (i) (w) := (w.1, heightAxis c (P i w))
    (∀ i, DifferentiableAt ℝ (g i) (base 0 z)) →
    (∀ i, g i ∘ base i =ᶠ[𝓝 z] fun w => (P i w).2.1) →
    Surjective (fderiv ℝ (fun u j => g (Fin.succ j) u - g 0 u) (base 0 z)) :=
  let z := (q.val.1, sourceChartCenter q.val.2)
  let P (i) (w) := A.projectionInSourceCharts q.val.2 w i
  let base (i) (w) := (w.1, heightAxis c (P i w))
  let D (i) := fderiv ℝ (P i) z
  let U := base 0 z
  fun hd graph =>
    have pc (i) : P i z = P 0 z := by
      simpa [P, z, sourceChartCenter, projectionInSourceCharts,
        (chartAt FlagSourcePlane (q.val.2 i)).left_inv (mem_chart_source _ _),
        (chartAt FlagSourcePlane (q.val.2 0)).left_inv (mem_chart_source _ _)]
        using q.property.2 i 0
    have bc (i) : base i z = U := by simp [base, U, pc i]
    have dp (i) : HasFDerivAt (P i) (D i) z :=
      (A.contDiffAt_projectionInSourceCharts q.val.1 q.val.2 i).differentiableAt (by simp)
        |>.hasFDerivAt
    let T := ContinuousLinearMap.fst ℝ ℝ (Fin (k + 1) → FlagSourcePlane)
    have dy (i) (v) : fderiv ℝ (g i) U (v.1, heightAxis c (D i v)) = (D i v).2.1 :=
      have dg : HasFDerivAt (g i) (fderiv ℝ (g i) U) (base i z) := by
        rw [bc i]; exact (hd i).hasFDerivAt
      have db := T.hasFDerivAt (x := z) |>.prodMk ((heightAxis c).hasFDerivAt.comp z (dp i))
      have dl := (dg.comp (f := base i) z db).congr_of_eventuallyEq (graph i).symm
      DFunLike.congr_fun (dl.unique (dp i).snd.fst) v
    have dD := hasFDerivAt_pi.mpr (fun j : Fin k => (dp j.succ).sub (dp 0))
    have dG := hasFDerivAt_pi.mpr (fun j : Fin k => (hd j.succ).hasFDerivAt.sub (hd 0).hasFDerivAt)
    fun y =>
      let ⟨v, hv⟩ := hr (fun j => (-c * y j, y j, 0))
      have eq (j : Fin k) : D j.succ v - D 0 v = (-c * y j, y j, 0) :=
        (congrFun (DFunLike.congr_fun dD.fderiv v) j).symm.trans (congrFun hv j)
      have same (j : Fin k) : (v.1, heightAxis c (D j.succ v)) = (v.1, heightAxis c (D 0 v)) :=
        Prod.ext rfl (sub_eq_zero.mp (by
          simpa [map_sub] using congrArg (heightAxis c) (eq j)))
      let u := (v.1, heightAxis c (D 0 v))
      ⟨u, funext fun j => (congrFun (DFunLike.congr_fun dG.fderiv u) j).trans
        (show fderiv ℝ (g j.succ) U u - fderiv ℝ (g 0) U u = y j by
          exact (congrArg₂ (· - ·) (((congrArg (fderiv ℝ (g j.succ) U) (same j)).symm).trans
            (dy j.succ v)) (dy 0 v)).trans (congrArg (fun p => p.2.1) (eq j)))⟩

/-- Construct smooth lateral graphs and their full-rank differences directly
from regular incidence of immersed, height-regular sheets (F l.599–601).
The two source hypotheses occur in MM3/4. At MM5 they also follow from
the participating still-pair ranks. -/
theorem IsRegularMultiple.exists_ranked_graphs {k : ℕ} {q : A.multiple (k + 1)}
    (hr : A.IsRegularMultiple q)
    (sheets : ∀ i, ¬A.IsBranch q.val.1 (q.val.2 i) ∧ ¬A.IsHeightCritical q.val.1 (q.val.2 i)) :
    let z := (q.val.1, sourceChartCenter q.val.2)
    let P (i) (w) := A.projectionInSourceCharts q.val.2 w i
    ∃ (c : ℝ) (g : Fin (k + 1) → ℝ × FlagSourcePlane → ℝ),
      let base (i) (w) := (w.1, heightAxis c (P i w))
      (∀ i, ContDiff ℝ ∞ (g i)) ∧ (∀ i, g i ∘ base i =ᶠ[𝓝 z] fun w => (P i w).2.1) ∧
      Surjective (fderiv ℝ (fun u j => g (Fin.succ j) u - g 0 u) (base 0 z)) := by
  let s := q.val.1
  let p := q.val.2
  let L (i) := A.projectedSheetDerivative s (p i)
  have hi (i) : Injective (L i) := by
    change Injective (fderiv ℝ (A.projection s ∘ (chartAt FlagSourcePlane (p i)).symm)
      (chartAt FlagSourcePlane (p i) (p i)))
    rw [TauCeti.fderiv_comp_chartAt_symm]
    exact not_not.mp (sheets i).1
  have ht (i) : ∃ v, (L i v).2.2 ≠ 0 := by
    by_contra! hz
    have hd := (A.contDiffAt_sourceLift s (p i)).fst.comp (chartAt FlagSourcePlane (p i) (p i))
      (contDiffAt_const.prodMk contDiffAt_id) |>.differentiableAt (by simp)
    have hh : fderiv ℝ (A.height s ∘ (chartAt FlagSourcePlane (p i)).symm)
        (chartAt FlagSourcePlane (p i) (p i)) = 0 :=
      hd.hasFDerivAt.snd.snd.fderiv.trans (ContinuousLinearMap.ext hz)
    exact (sheets i).2 ((TauCeti.fderiv_comp_chartAt_symm (E := FlagSourcePlane) (𝕜 := ℝ)
      (g := A.height s) (z := p i)).symm.trans hh)
  obtain ⟨c, hc⟩ := exists_common_heightAxis L hi ht
  let b (i) := (nonempty_braidChart (hc i)).some
  choose f smooth lift using fun i => (b i).exists_lifted_graph
  let z := (s, sourceChartCenter p)
  let P (i) (w) := A.projectionInSourceCharts p w i
  let base (i) (w) := (w.1, heightAxis c (P i w))
  let g (i) (u : ℝ × FlagSourcePlane) := -(f i u).1
  have hg (i) : ContDiff ℝ ∞ (g i) := (smooth i).fst.neg
  have agrees (i) : g i ∘ base i =ᶠ[𝓝 z] fun w => (P i w).2.1 := by
    let sel (w : ℝ × (Fin (k + 1) → FlagSourcePlane)) := (w.1, w.2 i)
    have hsel : ContinuousAt sel z := continuousAt_fst.prodMk
      ((continuous_apply i).continuousAt.comp continuousAt_snd)
    have recover := hsel.eventually (b i).recovers
    have cont : ContinuousAt (base i) z := continuousAt_fst.prodMk
      ((heightAxis c).continuous.continuousAt.comp
        (A.contDiffAt_projectionInSourceCharts s p i).continuousAt)
    have ctr : base i z = (s, heightAxis c (A.projection s (p i))) := by
      simp [base, P, z, sourceChartCenter, projectionInSourceCharts,
        (chartAt FlagSourcePlane (p i)).left_inv (mem_chart_source _ _)]
    have lim : Tendsto (base i) (𝓝 z) (𝓝 (s, heightAxis c (A.projection s (p i)))) :=
      ctr ▸ cont.tendsto
    have read := lim.eventually (lift i)
    filter_upwards [recover, read] with w hw hread
    have hsource : (b i).source (base i w) = w.2 i := hw
    have lateral : (A.sourceLift (p i) (w.1, (b i).source (base i w))).1.2.1 =
        -(f i (base i w)).1 := congrArg (fun u : FlagAmbientSpace => u.1.2.1) hread
    rw [hsource] at lateral
    exact lateral.symm
  exact ⟨c, g, hg, agrees, hr.graph_difference_rank c g
    (fun i => (hg i).differentiable (by simp) _) agrees⟩

/-- In an MM5 graph solve the first transverse pair for its still coordinate
`x=X(s,t)`. Total triple rank then makes the third residual a submersion in
`(s,t)`. The curve root of that residual gives the time minor and height
Hessian by `confluence_graph_minors` (F l.599–601). -/
theorem triple_residual_rank {G : FlagSourcePlane × ℝ → FlagSourcePlane}
    {X : FlagSourcePlane → ℝ} {p : FlagSourcePlane}
    (hG : DifferentiableAt ℝ G (p, X p)) (hX : DifferentiableAt ℝ X p)
    (hr : Surjective (fderiv ℝ G (p, X p)))
    (hp : (fderiv ℝ G (p, X p) (0, 1)).1 ≠ 0)
    (pair : (fun u => (G (u, X u)).1) =ᶠ[𝓝 p] fun _ => 0) :
    Surjective (fderiv ℝ (fun u => (G (u, X u)).2) p) :=
  let L := fderiv ℝ G (p, X p)
  let d := fderiv ℝ X p
  have chain := hG.hasFDerivAt.comp (f := fun u => (u, X u)) p
    ((hasFDerivAt_id p).prodMk hX.hasFDerivAt)
  have zero := (chain.fst.congr_of_eventuallyEq pair.symm).unique (hasFDerivAt_const 0 p)
  have row (u) : (L (u, d u)).1 = 0 := DFunLike.congr_fun zero u
  fun y =>
    let ⟨v, hv⟩ := hr (0, y)
    have diff : v - (v.1, d v.1) = (v.2 - d v.1) • ((0, 1) : FlagSourcePlane × ℝ) :=
      Prod.ext (by simp) (by simp)
    have eqn := congrArg (fun z => (L z).1) diff
    have mult : (v.2 - d v.1) * (L (0, 1)).1 = 0 := by
      simpa only [map_sub, map_smul, Prod.smul_fst, smul_eq_mul, Prod.fst_sub,
        show L v = (0, y) from hv, row, sub_zero] using eqn.symm
    have same : (v.1, d v.1) = v := Prod.ext rfl ((sub_eq_zero.mp
      ((mul_eq_zero.mp mult).resolve_right hp)).symm)
    ⟨v.1, (DFunLike.congr_fun chain.snd.fderiv v.1).trans
      (show (L (v.1, d v.1)).2 = y from (congrArg (fun z => (L z).2) same).trans
        (congrArg Prod.snd hv))⟩

/-- Solve the transverse still pair and obtain the full-rank third residual
in the same neighborhood. This is the two-variable scalar equation to which
the MM5 graph Hessian calculation applies (F l.599–601). -/
theorem exists_triple_residual {G : FlagSourcePlane × ℝ → FlagSourcePlane}
    {p : FlagSourcePlane} {r : ℝ} (hG : ContDiffAt ℝ ∞ G (p, r)) (h0 : (G (p, r)).1 = 0)
    (hr : Surjective (fderiv ℝ G (p, r))) (hp : (fderiv ℝ G (p, r) (0, 1)).1 ≠ 0) :
    ∃ X : FlagSourcePlane → ℝ, X p = r ∧ ContDiffAt ℝ ∞ X p ∧
      (∀ᶠ z in 𝓝 (p, r), (G z).1 = 0 ↔ z.2 = X z.1) ∧
      Surjective (fderiv ℝ (fun u => (G (u, X u)).2) p) :=
  let F (z) := (G z).1
  have hf : ContDiffAt ℝ ∞ F (p, r) := hG.fst
  let d := fderiv ℝ F (p, r) ∘L ContinuousLinearMap.inr ℝ FlagSourcePlane ℝ
  have val : d 1 = (fderiv ℝ G (p, r) (0, 1)).1 :=
    DFunLike.congr_fun (hG.differentiableAt (by simp)).hasFDerivAt.fst.fderiv (0, 1)
  have hinv : d.IsInvertible :=
    (ContinuousLinearMap.isInvertible_iff_surjective_of_finrank_eq rfl).mpr
      (LinearMap.surjective_iff_ne_zero.mpr (fun hz => hp
        (val.symm.trans (LinearMap.congr_fun (show d.toLinearMap = 0 from hz) 1))))
  let X := hf.implicitFunction (by simp) hinv
  have hc : X p = r := hf.implicitFunction_apply_self (by simp) hinv
  have hx := hf.contDiffAt_implicitFunction (by simp) hinv
  have pair : (fun u => (G (u, X u)).1) =ᶠ[𝓝 p] fun _ => 0 :=
    (hf.eventually_apply_implicitFunction (by simp) hinv).mono fun _ h => h.trans h0
  ⟨X, hc, hx, (hf.eventually_apply_eq_iff_implicitFunction (by simp) hinv).mono
    (fun z h => (show F z = 0 ↔ F z = F (p, r) by rw [show F (p, r) = 0 from h0]).trans
      (h.trans eq_comm)),
    triple_residual_rank (G := G) (hc ▸ hG.differentiableAt (by simp))
      (hx.differentiableAt (by simp)) (hc ▸ hr) (hc ▸ hp) pair⟩

end ExoticS4.Movie.FlagFamily
