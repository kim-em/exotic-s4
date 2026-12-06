/-
Reduction of the actual resolved projection branch (F l.599–601, S8 l.125–136, 158).
-/
module

public import ExoticS4.Lib.Movie.FlagGeneric
public import ExoticS4.Lib.Movie.FlagSquaredSeparation
import Mathlib.Analysis.Calculus.ImplicitContDiff
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-! # Reduction of the signed branch chart to squared separation -/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Filter Set TauCeti
open scoped ContDiff Manifold Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]

omit [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M] in
/-- The two projection values continue to agree on the closure of the
distinct double locus (S8 §3). -/
theorem FlagFamily.projection_eq_of_mem_closure_multiple (A : FlagFamily M)
    {z : ℝ × (Fin 2 → M)} (hz : z ∈ closure (A.multiple 2)) :
    A.projection z.1 (z.2 0) = A.projection z.1 (z.2 1) := by
  have hProjection : Continuous (fun z : ℝ × M => A.projection z.1 z.2) :=
    continuous_fst.comp A.smooth.continuous
  have hClosed : IsClosed {z : ℝ × (Fin 2 → M) |
      A.projection z.1 (z.2 0) = A.projection z.1 (z.2 1)} :=
    isClosed_eq
      (hProjection.comp (continuous_fst.prodMk ((continuous_apply 0).comp continuous_snd)))
      (hProjection.comp (continuous_fst.prodMk ((continuous_apply 1).comp continuous_snd)))
  have hSubset : A.multiple 2 ⊆ {z : ℝ × (Fin 2 → M) |
      A.projection z.1 (z.2 0) = A.projection z.1 (z.2 1)} := fun _ h => h.2 0 1
  exact closure_minimal hSubset hClosed hz

/-- Reduce the signed branch chart and its common projection together. The
time, height and projection extensions agree simultaneously on the physical
side, with height obtained from the extended projection (S8 l.125–136, 158).
The signed chart, its sheet involution and smoothness on an open chart
neighborhood are inputs. -/
theorem exists_flagBranchChart_of_signed {A : FlagFamily M} {s : ℝ} {p : M}
    {hDiag : (s, fun _ : Fin 2 => p) ∈ closure (A.multiple 2)}
    (c : FlagStratumChart (closure (A.multiple 2)) ⟨(s, fun _ => p), hDiag⟩ FlagSourcePlane)
    {U : Set FlagSourcePlane} (hU : IsOpen U) (h0 : 0 ∈ U)
    (hSmooth : ContDiffOn ℝ ∞ (fun z : FlagSourcePlane =>
      (c.time z, chartAt FlagSourcePlane p ((c.chart z).val.2 0))) U)
    (hBoundary : ∀ᶠ z : FlagSourcePlane in 𝓝 0,
      ((c.chart z).val.2 0 = (c.chart z).val.2 1 ↔ z.2 = 0))
    (hTime : ∀ᶠ z : FlagSourcePlane in 𝓝 0, c.time (z.1, -z.2) = c.time z)
    (hSwap : ∀ᶠ z : FlagSourcePlane in 𝓝 0,
      ∀ i j : Fin 2, i ≠ j → (c.chart (z.1, -z.2)).val.2 i = (c.chart z).val.2 j) :
    ∃ b : FlagBranchChart A s p, b.signed = c ∧
      ∃ F : FlagSourcePlane → ℝ × FlagProjectionSpace, ContDiff ℝ ∞ F ∧
        b.reduced.time = (fun z => (F z).1) ∧ b.reduced.height = (fun z => (F z).2.2.2) ∧
        ∀ᶠ z : FlagSourcePlane in 𝓝 0,
          (F (z.1, z.2 ^ 2)).2 = A.projection (c.time z) ((c.chart z).val.2 0) := by
  let source := chartAt FlagSourcePlane p
  let read : FlagSourcePlane → ℝ × FlagSourcePlane :=
    fun z => (c.time z, source ((c.chart z).val.2 0))
  let g : FlagSourcePlane → ℝ × FlagProjectionSpace :=
    fun z => (c.time z, A.projection (c.time z) ((c.chart z).val.2 0))
  have hNear : ∀ᶠ z in 𝓝 (0 : FlagSourcePlane), (c.chart z).val.2 0 ∈ source.source := by
    have hcont : ContinuousAt (fun z => (c.chart z).val.2 0) 0 :=
      ((continuous_apply 0).comp (continuous_snd.comp continuous_subtypeVal)).continuousAt.comp
        (c.chart.continuousOn.continuousAt (c.chart.open_source.mem_nhds c.zero_mem))
    exact hcont.eventually (source.open_source.eventually_mem (by
      change (c.chart 0).val.2 0 ∈ source.source
      rw [c.centered]
      exact mem_chart_source _ _))
  have hBoth : ∀ᶠ z in 𝓝 (0 : FlagSourcePlane),
      z ∈ U ∧ (c.chart z).val.2 0 ∈ source.source :=
    (show ∀ᶠ z in 𝓝 (0 : FlagSourcePlane), z ∈ U from hU.eventually_mem h0).and hNear
  obtain ⟨V, hVU, hV, h0V⟩ := mem_nhds_iff.mp hBoth
  let D : Set (ℝ × FlagSourcePlane) := univ ×ˢ source.target
  have hRead : MapsTo read V D :=
    fun z hz => ⟨mem_univ _, source.map_source (hVU hz).2⟩
  have hProjection : ContDiffOn ℝ ∞
      (fun z : ℝ × FlagSourcePlane => A.projection z.1 (source.symm z.2)) D :=
    (contDiffOn_family_chart A.smooth p).fst
  have hg : ContDiffOn ℝ ∞ g V := by
    refine (((hSmooth.mono fun z hz => (hVU hz).1).fst).prodMk
      (hProjection.comp (hSmooth.mono fun z hz => (hVU hz).1) hRead)).congr ?_
    intro z hz
    exact Prod.ext rfl (congrArg (A.projection (c.time z)) (source.left_inv (hVU hz).2).symm)
  have hgEven : ∀ᶠ z in 𝓝 (0 : FlagSourcePlane), g (z.1, -z.2) = g z := by
    filter_upwards [hTime, hSwap] with z ht hswap
    exact Prod.ext ht (by
      change A.projection (c.time (z.1, -z.2)) ((c.chart (z.1, -z.2)).val.2 0) =
        A.projection (c.time z) ((c.chart z).val.2 0)
      rw [ht, hswap 0 1 (by decide)]
      exact (A.projection_eq_of_mem_closure_multiple (c.chart z).property).symm)
  obtain ⟨F, hF, hFg⟩ := exists_smooth_squareSeparation_of_even_germ
    (p := (0 : ℝ)) hV h0V hg hgEven
  let reduced : ReducedBranchFlag :=
    ⟨fun z => (F z).1, fun z => (F z).2.2.2, hF.fst.contDiffAt, hF.snd.snd.snd.contDiffAt⟩
  let b : FlagBranchChart A s p := {
    on_diagonal := hDiag
    signed := c
    reduced := reduced
    realizes := hFg.mono fun z hz =>
      ⟨(congrArg Prod.fst hz).symm, (congrArg (fun w => w.2.2.2) hz).symm⟩
    boundary := hBoundary
    interchange := hSwap }
  exact ⟨b, rfl, F, hF, rfl, rfl, hFg.mono fun _ hz => congrArg Prod.snd hz⟩

/-- A transverse partial-diagonal equation has an implicit graph over squared
separation. Its time derivative is the independent test in S8 l.158. -/
theorem exists_branchSheetImplicitGraph {I : (ℝ × FlagSourcePlane) × ℝ → FlagProjectionSpace}
    (hI : ContDiffAt ℝ ∞ I 0) (h0 : I 0 = 0)
    (L : (ℝ × FlagSourcePlane) ≃L[ℝ] FlagProjectionSpace)
    (hL : fderiv ℝ (fun x => I (x, 0)) 0 = (L : _ →L[ℝ] _))
    {time : FlagSourcePlane → ℝ} (htime : DifferentiableAt ℝ time 0) :
    ∃ g : ℝ → ℝ × FlagSourcePlane, g 0 = 0 ∧ ContDiffAt ℝ ∞ g 0 ∧
      (∀ᶠ z in 𝓝 (0 : (ℝ × FlagSourcePlane) × ℝ), I z = 0 ↔ g z.2 = z.1) ∧
      HasDerivAt (fun ξ => time ((g ξ).1, ξ))
        (fderiv ℝ time 0 ((L.symm (-(fderiv ℝ I 0 (0, 1)))).1, 1)) 0 := by
  let F : ℝ × (ℝ × FlagSourcePlane) → FlagProjectionSpace := fun z => I z.swap
  have hSwap : ContDiffAt ℝ ∞ (fun z : ℝ × (ℝ × FlagSourcePlane) => z.swap) 0 :=
    contDiffAt_snd.prodMk contDiffAt_fst
  have hF : ContDiffAt ℝ ∞ F 0 :=
    ContDiffAt.comp (0 : ℝ × (ℝ × FlagSourcePlane)) hI hSwap
  have hFdiff := hF.differentiableAt (by simp)
  have hRight : fderiv ℝ F 0 ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × FlagSourcePlane) =
      (L : _ →L[ℝ] _) := (fderiv_slice_right hFdiff).symm.trans hL
  have hInv : (fderiv ℝ F 0 ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × FlagSourcePlane)).IsInvertible :=
    hRight ▸ ContinuousLinearMap.isInvertible_equiv
  let g := hF.implicitFunction (by simp) hInv
  have hg0 : g 0 = 0 := hF.implicitFunction_apply_self (by simp) hInv
  have hg := hF.contDiffAt_implicitFunction (by simp) hInv
  have hGraph := hF.eventually_apply_eq_iff_implicitFunction (by simp) hInv
  have hGraph' := (continuous_swap.tendsto' (0 : (ℝ × FlagSourcePlane) × ℝ)
    (0 : ℝ × (ℝ × FlagSourcePlane)) rfl).eventually hGraph
  refine ⟨g, hg0, hg, hGraph'.mono (fun z hz => ?_), ?_⟩
  · exact (show F 0 = 0 from h0) ▸ hz
  have hD := (hF.hasStrictFDerivAt_implicitFunction (by simp) hInv).hasFDerivAt.hasDerivAt
  rw [hRight] at hD
  have hLeft : fderiv ℝ F 0 (1, 0) = fderiv ℝ I 0 (0, 1) := by
    exact congrArg (fun D : ℝ →L[ℝ] FlagProjectionSpace => D 1)
      ((fderiv_slice_left hFdiff).symm.trans (fderiv_slice_right (hI.differentiableAt (by simp))))
  have hG : HasDerivAt g (L.symm (-(fderiv ℝ I 0 (0, 1)))) 0 := by
    simpa [g, hLeft, map_neg] using hD
  have hFirst : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ FlagSourcePlane) (g 0) :=
    hasFDerivAt_fst
  have hPath : HasDerivAt (fun ξ => ((g ξ).1, ξ))
      ((L.symm (-(fderiv ℝ I 0 (0, 1)))).1, 1) 0 :=
    (hFirst.comp_hasDerivAt 0 hG).prodMk (hasDerivAt_id 0)
  exact htime.hasFDerivAt.comp_hasDerivAt_of_eq 0 hPath (by rw [hg0]; rfl)

end ExoticS4.Movie
