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

/-- The standard coordinates centered on a tuple of actual source points (F l.596–601). -/
def sourceChartCenter {k : ℕ} (x : Fin k → M) : Fin k → FlagSourcePlane :=
  fun i => chartAt FlagSourcePlane (x i) (x i)

/-- Evaluate the actual projected sheet in the standard coordinates of its source
(F l.596–601). -/
def projectionInSourceCharts {k : ℕ} (A : FlagFamily M) (x : Fin k → M)
    (w : ℝ × (Fin k → FlagSourcePlane)) (i : Fin k) : FlagProjectionSpace :=
  A.projection w.1 ((chartAt FlagSourcePlane (x i)).symm (w.2 i))

/-- The charted projection is smooth at the actual event (F l.596–601). -/
theorem contDiffAt_projectionInSourceCharts [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
    {k : ℕ} (A : FlagFamily M) (s : ℝ) (x : Fin k → M) (j : Fin k) :
    ContDiffAt ℝ ∞ (fun w => A.projectionInSourceCharts x w j) (s, sourceChartCenter x) :=
  let z := (s, sourceChartCenter x)
  have hs : ContMDiffAt 𝓘(ℝ, FlagSourcePlane) 𝓘(ℝ, FlagSourcePlane) ∞
      (chartAt FlagSourcePlane (x j)).symm (z.2 j) :=
    contMDiffOn_chart_symm.contMDiffAt
      ((chartAt FlagSourcePlane (x j)).open_target.mem_nhds (mem_chart_target _ _))
  (A.smooth.contMDiffAt.comp z
    ((contDiffAt_fst : ContDiffAt ℝ ∞ Prod.fst z).contMDiffAt.prodMk
      (hs.comp z (((contDiffAt_apply ℝ _ j z.2).comp z contDiffAt_snd).contMDiffAt))
    )).contDiffAt.fst

/-- The actual projection differences are smooth at the center of the
standard source charts (F l.599–601). -/
theorem contDiffAt_multipleDifference [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
    (A : FlagFamily M) {k : ℕ} (s : ℝ) (x : Fin (k + 1) → M) :
    ContDiffAt ℝ ∞ (A.multipleDifference x)
      (s, fun i => chartAt FlagSourcePlane (x i) (x i)) :=
  contDiffAt_pi.mpr fun i => (A.contDiffAt_projectionInSourceCharts s x i.succ).sub
    (A.contDiffAt_projectionInSourceCharts s x 0)

/-- The derivative with outer time fixed is the restriction to the source
directions of the actual configuration derivative (F l.587–601). -/
theorem fderiv_multipleDifference_atTime [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
    (A : FlagFamily M) {k : ℕ} (s : ℝ) (x : Fin (k + 1) → M) :
    let z := (s, fun i => chartAt FlagSourcePlane (x i) (x i))
    fderiv ℝ (fun w => A.multipleDifference x (s, w)) z.2 =
      fderiv ℝ (A.multipleDifference x) z ∘L
        ContinuousLinearMap.inr ℝ ℝ (Fin (k + 1) → FlagSourcePlane) :=
  ((A.contDiffAt_multipleDifference s x).differentiableAt (by simp)).hasFDerivAt.comp
    (fun i => chartAt FlagSourcePlane (x i) (x i))
    (hasFDerivAt_prodMk_right s (fun i => chartAt FlagSourcePlane (x i) (x i))) |>.fderiv

/-- Fixed-time rank implies the spacetime projection-incidence rank even on
stationary end bands (F l.587–601). -/
theorem IsRegularMultipleAtTime.isRegularMultiple [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
    {A : FlagFamily M} {k : ℕ} {q : A.multiple (k + 1)}
    (h : A.IsRegularMultipleAtTime q.val.1 q.val.2) : A.IsRegularMultiple q :=
  let z := (q.val.1, fun i => chartAt FlagSourcePlane (q.val.2 i) (q.val.2 i))
  let D := fderiv ℝ (A.multipleDifference q.val.2) z
  let S := ContinuousLinearMap.inr ℝ ℝ (Fin (k + 1) → FlagSourcePlane)
  have hr : Surjective (D ∘L S) := A.fderiv_multipleDifference_atTime q.val.1 q.val.2 ▸ h
  Function.Surjective.of_comp (f := ⇑D) (g := ⇑S) hr

/-- On a stationary parameter band the spacetime rank and the fixed-time
rank are equivalent (F l.587–601). -/
theorem isRegularMultiple_iff_at_stationaryTime [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
    (A : FlagFamily M) {k : ℕ} (q : A.multiple (k + 1))
    (h : ∀ᶠ t in 𝓝 q.val.1, A.embed t = A.embed q.val.1) :
    A.IsRegularMultiple q ↔ A.IsRegularMultipleAtTime q.val.1 q.val.2 :=
  let z := (q.val.1, fun i => chartAt FlagSourcePlane (q.val.2 i) (q.val.2 i))
  let F := A.multipleDifference q.val.2
  let G (w : Fin (k + 1) → FlagSourcePlane) := F (z.1, w)
  have ht : Tendsto Prod.fst (𝓝 z) (𝓝 q.val.1) := continuous_fst.continuousAt.tendsto
  have heq : F =ᶠ[𝓝 z] G ∘ Prod.snd :=
    (ht.eventually h).mono fun w hw => funext fun i => by
      simp only [F, G, comp_apply, FlagFamily.multipleDifference, FlagFamily.projection, hw, z]
  have hG : DifferentiableAt ℝ G z.2 :=
    ((A.contDiffAt_multipleDifference z.1 q.val.2).differentiableAt (by simp)).comp z.2
      (hasFDerivAt_prodMk_right z.1 z.2).differentiableAt
  let S := ContinuousLinearMap.snd ℝ ℝ (Fin (k + 1) → FlagSourcePlane)
  have hF : fderiv ℝ F z = fderiv ℝ G z.2 ∘L S :=
    heq.fderiv_eq.trans (hG.hasFDerivAt.comp (f := ⇑S) z S.hasFDerivAt).fderiv
  ⟨fun hr =>
    have hr' : Surjective (fderiv ℝ F z) := hr
    have hs : Surjective (fderiv ℝ G z.2 ∘L S) := hF ▸ hr'
    Function.Surjective.of_comp (f := ⇑(fderiv ℝ G z.2)) (g := ⇑S) hs,
    IsRegularMultipleAtTime.isRegularMultiple⟩

/-- Projection coincidence together with actual movie height for a labelled pair
in its standard source charts (F l.587–601). -/
def pairValues (A : FlagFamily M) (x : Fin 2 → M)
    (w : ℝ × (Fin 2 → FlagSourcePlane)) : (Fin 1 → FlagProjectionSpace) × ℝ :=
  (A.multipleDifference x w, (A.projectionInSourceCharts x w 0).2.2)

/-- The still-pair equation is smooth near the actual pair (F l.587–601). -/
theorem contDiffAt_pairValues [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
    (A : FlagFamily M) (s : ℝ) (x : Fin 2 → M) :
    ContDiffAt ℝ ∞ (A.pairValues x) (s, sourceChartCenter x) :=
  (A.contDiffAt_multipleDifference s x).prodMk
    (A.contDiffAt_projectionInSourceCharts s x 0).snd.snd

/-- Fixed-outer-time transversality gives an invertible vertical derivative
of the still-pair equation (F l.587–601). -/
theorem IsTransverseStillPair.isInvertible_pairValues [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
    {A : FlagFamily M} {s : ℝ} {x : Fin 2 → M} (h : A.IsTransverseStillPair s x) :
    (fderiv ℝ (A.pairValues x) (s, sourceChartCenter x) ∘L
      ContinuousLinearMap.inr ℝ ℝ (Fin 2 → FlagSourcePlane)).IsInvertible :=
  let z := sourceChartCenter x
  have hfixed : fderiv ℝ (fun w => A.pairValues x (s, w)) z =
      fderiv ℝ (A.pairValues x) (s, z) ∘L
        ContinuousLinearMap.inr ℝ ℝ (Fin 2 → FlagSourcePlane) :=
    (((A.contDiffAt_pairValues s x).differentiableAt (by simp)).hasFDerivAt.comp z
      (hasFDerivAt_prodMk_right s z)).fderiv
  hfixed ▸ (ContinuousLinearMap.isInvertible_iff_surjective_of_finrank_eq
    (by simp [FlagSourcePlane, FlagProjectionSpace, Module.finrank_pi_fintype,
      Module.finrank_prod])).mpr h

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
    A.fderiv_multipleDifference_atTime s x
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

namespace ExoticS4.Movie.RegularFlagSlice

open scoped ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M] {A : FlagFamily M} {s : ℝ}

/-- An ordinary double or triple on a stationary end already meets the
spacetime incidence-rank requirement of the flag family (F l.587–601). -/
theorem isRegularMultiple (h : RegularFlagSlice A s) {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k ≤ 2)
    {q : A.multiple (k + 1)} (hq : q.val.1 = s) (hc : ∀ i, q.val.2 i ∈ A.core) :
    A.IsRegularMultiple q :=
  FlagFamily.IsRegularMultipleAtTime.isRegularMultiple
    (hq.symm ▸ h.regular_multiple_at_time k hk₁ hk₂ q hq hc)

end ExoticS4.Movie.RegularFlagSlice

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
