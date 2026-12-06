/-
Partial-diagonal triple incidence in the actual flag (F l.599–601, S8 l.158).
-/
module

public import ExoticS4.Lib.Movie.FlagBranchReduction

/-! # The partial-diagonal MM8 triple curve -/

@[expose] public noncomputable section

namespace ExoticS4.Movie.FlagBranchChart

open Filter Set
open scoped ContDiff Manifold Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M] {A : FlagFamily M} {s : ℝ} {p q : M}

omit [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M] in
private theorem time_zero (b : FlagBranchChart A s p) : b.reduced.time 0 = s := by
  have ht : b.signed.time 0 = b.reduced.time 0 := by
    simpa [Prod.mk_zero_zero] using b.realizes.self_of_nhds.1
  rw [← ht]
  change (b.signed.chart 0).val.1 = s
  rw [b.signed.centered]

/-- The partial-diagonal equation uses the smooth family in the actual chart
of the separate sheet and the extended projection of the resolved pair
(S8 l.158). -/
theorem contDiffAt_sheetIncidence (b : FlagBranchChart A s p)
    {γ : FlagSourcePlane → FlagProjectionSpace} (hγ : ContDiffAt ℝ ∞ γ 0) :
    ContDiffAt ℝ ∞ (b.sheetIncidence q γ) 0 := by
  let source := chartAt FlagSourcePlane q
  let read : (ℝ × FlagSourcePlane) × ℝ → FlagSourcePlane := fun z => (z.1.1, z.2)
  let v : (ℝ × FlagSourcePlane) × ℝ → ℝ × FlagSourcePlane :=
    fun z => (b.reduced.time (read z), source q + z.1.2)
  have hread : ContDiffAt ℝ ∞ read 0 := contDiffAt_fst.fst.prodMk contDiffAt_snd
  have htime : ContDiffAt ℝ ∞ (fun z => b.reduced.time (read z)) 0 :=
    ContDiffAt.comp (0 : (ℝ × FlagSourcePlane) × ℝ) b.reduced.smooth_time hread
  have hoffset : ContDiffAt ℝ ∞
      (fun z : (ℝ × FlagSourcePlane) × ℝ => source q + z.1.2) 0 :=
    contDiffAt_const.add contDiffAt_fst.snd
  have hv : ContDiffAt ℝ ∞ v 0 :=
    htime.prodMk hoffset
  have hv0 : v 0 = (s, source q) := by simp [v, read, Prod.mk_zero_zero, time_zero]
  have hproj := (contDiffOn_family_chart A.smooth q).fst
  have hAt := hproj.contDiffAt ((isOpen_univ.prod source.open_target).mem_nhds
    (show (s, source q) ∈ (univ : Set ℝ) ×ˢ source.target from
      ⟨mem_univ _, source.map_source (mem_chart_source _ _)⟩))
  rw [← hv0] at hAt
  have hQ := hAt.comp 0 hv
  exact (ContDiffAt.comp (0 : (ℝ × FlagSourcePlane) × ℝ) hγ hread).sub hQ

/-- In the physical signed chart the two ordered sheets are followed by the
source chart of the separate sheet (S8 l.158). -/
def signedTripleSources (b : FlagBranchChart A s p) (q : M) (g : ℝ → ℝ × FlagSourcePlane)
    (u : ℝ) : Fin 3 → M :=
  let z := ((g (u ^ 2)).1, u)
  let source := chartAt FlagSourcePlane q
  ![(b.signed.chart z).val.2 0, (b.signed.chart z).val.2 1, source.symm (source q + (g (u ^ 2)).2)]

omit [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M] in
private theorem triple_mem_multiple {t : ℝ} {x y z : M}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (h₁ : A.projection t x = A.projection t y) (h₂ : A.projection t x = A.projection t z) :
    (t, ![x, y, z]) ∈ A.multiple 3 := by
  refine ⟨fun i j h => ?_, fun i j => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all
  · fin_cases i <;> fin_cases j <;> simp_all

/-- An MM8 incidence admits an actual triple curve after resolving the paired
sheets. Its reduced separation parameter unfolds family time with a nonzero
derivative (F l.599–601, S8 l.158). -/
theorem IsTransverseSheet.exists_actualTriple {b : FlagBranchChart A s p}
    (h : b.IsTransverseSheet q) (hpq : p ≠ q)
    (hProj : A.projection s p = A.projection s q) :
    ∃ g : ℝ → ℝ × FlagSourcePlane, g 0 = 0 ∧ ContDiffAt ℝ ∞ g 0 ∧
      deriv (fun ξ => b.reduced.time ((g ξ).1, ξ)) 0 ≠ 0 ∧
      ∀ᶠ u in 𝓝 (0 : ℝ), u ≠ 0 →
        (b.reduced.time ((g (u ^ 2)).1, u ^ 2), b.signedTripleSources q g u) ∈ A.multiple 3 := by
  let : T2Space M := (A.embedding s).t2Space
  obtain ⟨γ, hγ, hγEq, L, hL, hSlope⟩ := h
  let I := b.sheetIncidence q γ
  let source := chartAt FlagSourcePlane q
  have hγ0 : γ 0 = A.projection s p := by
    have h' := hγEq.self_of_nhds
    simpa [FlagStratumChart.time, b.signed.centered, Prod.mk_zero_zero] using h'
  have hI0 : I 0 = 0 := by
    change γ 0 - A.projection (b.reduced.time 0) (source.symm (source q + 0)) = 0
    rw [hγ0, time_zero, add_zero, source.left_inv (mem_chart_source _ _), hProj, sub_self]
  obtain ⟨g, hg0, hg, hGraph, hD⟩ := exists_branchSheetImplicitGraph
    (b.contDiffAt_sheetIncidence hγ) hI0 L hL (b.reduced.smooth_time.differentiableAt (by simp))
  refine ⟨g, hg0, hg, fun ht => hSlope (hD.deriv.symm.trans ht), ?_⟩
  let z : ℝ → FlagSourcePlane := fun u => ((g (u ^ 2)).1, u)
  let third : ℝ → M := fun u => source.symm (source q + (g (u ^ 2)).2)
  have hpow : ContinuousAt (fun u : ℝ => u ^ 2) 0 := continuousAt_id.pow 2
  have hgcont : ContinuousAt (fun u : ℝ => g (u ^ 2)) 0 :=
    hg.continuousAt.comp_of_eq hpow (by simp)
  have hzcont : ContinuousAt z 0 := hgcont.fst.prodMk continuousAt_id
  have hz : Tendsto z (𝓝 0) (𝓝 0) := by
    simpa [z, hg0, Prod.mk_zero_zero] using hzcont.tendsto
  have hGraphNear : ∀ᶠ u : ℝ in 𝓝 0, I (g (u ^ 2), u ^ 2) = 0 := by
    have hArg : Tendsto (fun u : ℝ => (g (u ^ 2), u ^ 2)) (𝓝 0) (𝓝 0) := by
      simpa [hg0, Prod.mk_zero_zero] using (hgcont.prodMk hpow).tendsto
    exact (hArg.eventually hGraph).mono fun _ hu => hu.mpr rfl
  have hThirdAt : third 0 = q := by simp [third, hg0, source.left_inv (mem_chart_source _ _)]
  have hThirdCont : ContinuousAt third 0 := by
    have hSrc := source.symm.continuousOn.continuousAt
      (source.open_target.mem_nhds (source.map_source (mem_chart_source _ _)))
    exact hSrc.comp_of_eq (continuousAt_const.add hgcont.snd) (by simp [hg0])
  have hOther (i : Fin 2) : ∀ᶠ u : ℝ in 𝓝 0, (b.signed.chart (z u)).val.2 i ≠ third u := by
    have hRead : ContinuousAt (fun w : FlagSourcePlane => (b.signed.chart w).val.2 i) 0 :=
      ((continuous_apply i).comp (continuous_snd.comp continuous_subtypeVal)).continuousAt.comp
        (b.signed.chart.continuousOn.continuousAt
          (b.signed.chart.open_source.mem_nhds b.signed.zero_mem))
    have hProd := (hRead.comp_of_eq hzcont (by simp [z, hg0])).prodMk hThirdCont
    exact hProd.eventually ((isOpen_ne_fun continuous_fst continuous_snd).eventually_mem (by
      change (b.signed.chart (z 0)).val.2 i ≠ third 0
      simpa [z, hg0, Prod.mk_zero_zero, b.signed.centered, hThirdAt] using hpq))
  filter_upwards [hz.eventually b.realizes, hz.eventually b.boundary, hz.eventually hγEq,
    hGraphNear, hOther 0, hOther 1] with u huTime huPair huγ huGraph hu₀ hu₁
  intro hu
  have hPair := A.projection_eq_of_mem_closure_multiple (b.signed.chart (z u)).property
  change A.projection (b.signed.time (z u)) ((b.signed.chart (z u)).val.2 0) =
    A.projection (b.signed.time (z u)) ((b.signed.chart (z u)).val.2 1) at hPair
  rw [huTime.1] at hPair
  have hCoincide := sub_eq_zero.mp huGraph
  exact triple_mem_multiple (fun hEq => hu (huPair.mp hEq)) hu₀ hu₁
    hPair
    (by
      change γ ((g (u ^ 2)).1, u ^ 2) = A.projection (b.reduced.time _) (third u) at hCoincide
      rw [← hCoincide]
      simpa [z, huTime.1] using huγ.symm)

end ExoticS4.Movie.FlagBranchChart
