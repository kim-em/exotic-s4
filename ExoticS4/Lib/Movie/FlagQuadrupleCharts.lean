module

public import ExoticS4.Lib.Movie.FlagGeneric
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import TauCeti.Topology.Algebra.Module.FiniteDimension

/-! # Fixed-outer-time triple charts at MM10

F l.599–601 and Bar-Natan Fig. 12. A fixed-time triple differential of
full rank makes its incidence equation an implicit graph over outer time.
-/

@[expose] public section

namespace ExoticS4.Movie.FlagFamily

open Filter Function Set
open scoped ContDiff Manifold Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]

/-- The actual projection differences are smooth at the center of the
standard source charts (F l.599–601). -/
theorem contDiffAt_multipleDifference [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
    (A : FlagFamily M) {k : ℕ} (s : ℝ) (x : Fin (k + 1) → M) :
    ContDiffAt ℝ ∞ (A.multipleDifference x)
      (s, fun i => chartAt FlagSourcePlane (x i) (x i)) := by
  let z := (s, fun i => chartAt FlagSourcePlane (x i) (x i))
  have hs (j : Fin (k + 1)) : ContMDiffAt 𝓘(ℝ, FlagSourcePlane) 𝓘(ℝ, FlagSourcePlane) ∞
      (chartAt FlagSourcePlane (x j)).symm (z.2 j) :=
    contMDiffOn_chart_symm.contMDiffAt
      ((chartAt FlagSourcePlane (x j)).open_target.mem_nhds (mem_chart_target _ _))
  have hj (j : Fin (k + 1)) : ContDiffAt ℝ ∞
      (fun w : ℝ × (Fin (k + 1) → FlagSourcePlane) =>
        A.projection w.1 ((chartAt FlagSourcePlane (x j)).symm (w.2 j))) z :=
    (A.smooth.contMDiffAt.comp z
      ((contDiffAt_fst : ContDiffAt ℝ ∞ Prod.fst z).contMDiffAt.prodMk
        ((hs j).comp z (((contDiffAt_apply ℝ _ j z.2).comp z contDiffAt_snd).contMDiffAt))
      )).contDiffAt.fst
  exact contDiffAt_pi.mpr fun i => (hj i.succ).sub (hj 0)

/-- At a regular fixed-time triple, all nearby solutions in the standard
source coordinates lie on one smooth graph over outer time (F l.599–601). -/
theorem exists_regularTriple_graph [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
    (A : FlagFamily M) {s : ℝ} {x : Fin 3 → M}
    (hx : ∀ i j, A.projection s (x i) = A.projection s (x j))
    (h : A.IsRegularTripleAtTime s x) :
    let z := (s, fun i => chartAt FlagSourcePlane (x i) (x i))
    ∃ ψ : ℝ → Fin 3 → FlagSourcePlane,
      ψ s = z.2 ∧ ContDiffAt ℝ ∞ ψ s ∧
      (∀ᶠ w in 𝓝 z, A.multipleDifference x w = 0 ↔ ψ w.1 = w.2) ∧
      (∀ᶠ t in 𝓝 s, A.multipleDifference x (t, ψ t) = 0) := by
  dsimp only
  let c := (s, fun i : Fin 3 => chartAt FlagSourcePlane (x i) (x i))
  have hzero : A.multipleDifference x c = 0 := funext fun i =>
    sub_eq_zero.mpr (by
      simpa only [c, (chartAt FlagSourcePlane (x i.succ)).left_inv
        (mem_chart_source _ _), (chartAt FlagSourcePlane (x 0)).left_inv
        (mem_chart_source _ _)] using hx i.succ 0)
  have hsm := A.contDiffAt_multipleDifference s x
  have hpart : fderiv ℝ (fun w => A.multipleDifference x (s, w)) c.2 =
      fderiv ℝ (A.multipleDifference x) c ∘L
        ContinuousLinearMap.inr ℝ ℝ (Fin 3 → FlagSourcePlane) :=
    ((hsm.differentiableAt (by simp)).hasFDerivAt.comp c.2
      (hasFDerivAt_prodMk_right s c.2)).fderiv
  have hdim : Module.finrank ℝ (Fin 3 → FlagSourcePlane) =
      Module.finrank ℝ (Fin 2 → FlagProjectionSpace) := by
    simp [FlagSourcePlane, FlagProjectionSpace, Module.finrank_pi_fintype, Module.finrank_prod]
  have hinv : (fderiv ℝ (A.multipleDifference x) c ∘L
      ContinuousLinearMap.inr ℝ ℝ (Fin 3 → FlagSourcePlane)).IsInvertible :=
    hpart ▸ (ContinuousLinearMap.isInvertible_iff_surjective_of_finrank_eq hdim).mpr h
  exact ⟨hsm.implicitFunction (by simp) hinv,
    hsm.implicitFunction_apply_self (by simp) hinv,
    hsm.contDiffAt_implicitFunction (by simp) hinv,
    hzero ▸ hsm.eventually_apply_eq_iff_implicitFunction (by simp) hinv,
    hzero ▸ hsm.eventually_apply_implicitFunction (by simp) hinv⟩

end ExoticS4.Movie.FlagFamily

namespace ExoticS4.Movie.FlagGeneric

open Filter Function Set
open scoped ContDiff Manifold Topology

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace FlagSourcePlane M]
  [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M] {A : FlagFamily M}

/-- Each triple extracted from an actual quadruple has its own smooth
projection-incidence graph over outer time (F l.599–601, Bar-Natan Fig. 12). -/
theorem exists_quadrupleTriple_graph (hA : FlagGeneric A) (q : A.multiple 4)
    (hq : q.val.1 ∈ Icc (0 : ℝ) 1) (hc : ∀ i, q.val.2 i ∈ A.core)
    (e : Fin 3 ↪ Fin 4) :
    let x := q.val.2 ∘ e
    let z := (q.val.1, fun i => chartAt FlagSourcePlane (x i) (x i))
    ∃ ψ : ℝ → Fin 3 → FlagSourcePlane,
      ψ q.val.1 = z.2 ∧ ContDiffAt ℝ ∞ ψ q.val.1 ∧
      (∀ᶠ w in 𝓝 z, A.multipleDifference x w = 0 ↔ ψ w.1 = w.2) ∧
      (∀ᶠ t in 𝓝 q.val.1, (t, fun i => (chartAt FlagSourcePlane (x i)).symm (ψ t i))
        ∈ A.multiple 3) := by
  obtain ⟨ψ, hψ, hsm, hgraph, hsol⟩ := A.exists_regularTriple_graph
    (fun i j => q.property.2 (e i) (e j)) (hA.quadruple_triple_regular q hq hc e)
  let x := q.val.2 ∘ e
  let y (t : ℝ) (i : Fin 3) := (chartAt FlagSourcePlane (x i)).symm (ψ t i)
  have hy0 (i : Fin 3) : y q.val.1 i = x i :=
    (congrArg (chartAt FlagSourcePlane (x i)).symm (congrFun hψ i)).trans
      ((chartAt FlagSourcePlane (x i)).left_inv (mem_chart_source _ _))
  have hy (i : Fin 3) : ContinuousAt (fun t => y t i) q.val.1 :=
    ((chartAt FlagSourcePlane (x i)).continuousOn_symm.continuousAt
      ((chartAt FlagSourcePlane (x i)).open_target.mem_nhds
        ((congrFun hψ i).symm ▸ mem_chart_target _ (x i)))).comp
      (((contDiffAt_apply ℝ _ i _).comp _ hsm).continuousAt)
  have hdistinct : ∀ᶠ t in 𝓝 q.val.1, Injective (y t) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      if hij : i = j then Eventually.of_forall (fun _ _ => hij)
      else ((hy i).ne_iff_eventually_ne (hy j)).mp
        ((hy0 i).symm ▸ (hy0 j).symm ▸ (q.property.1.comp e.injective).ne hij)
        |>.mono fun _ hne heq => (hne heq).elim
  exact ⟨ψ, hψ, hsm, hgraph, (hdistinct.and hsol).mono fun t ⟨ht, hz⟩ =>
    let home : ∀ i : Fin 3, A.projection t (y t i) = A.projection t (y t 0) :=
      Fin.cases rfl (fun i => sub_eq_zero.mp (congrFun hz i))
    ⟨ht, fun i j => (home i).trans (home j).symm⟩⟩

end ExoticS4.Movie.FlagGeneric
