module

public import ExoticS4.Lib.Movie.FlagQuadrupleCharts
import TauCeti.Analysis.Calculus.ImplicitFunction.Basic
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# A common braid coordinate for a transverse quadruple

F lines 587–601 and Bar-Natan Figure 12. Each sheet contributes a nonzero
tangent in the still plane. Avoid its single forbidden braid direction on
all four sheets, then use actual height and this common braid coordinate on
each physical lift.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.FlagFamily

open Filter Function Set
open scoped ContDiff Manifold Topology

/-- Planar braid axis `x + c y` paired with actual movie height. -/
def heightAxis (c : ℝ) : FlagProjectionSpace →L[ℝ] FlagSourcePlane :=
  let x := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let yt := ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)
  let y := ContinuousLinearMap.fst ℝ ℝ ℝ ∘L yt
  let t := ContinuousLinearMap.snd ℝ ℝ ℝ ∘L yt
  t.prod (x + c • y)

@[simp] theorem heightAxis_apply (c : ℝ) (p : FlagProjectionSpace) :
    heightAxis c p = (p.2.2, p.1 + c * p.2.1) := rfl

/-- A finite collection of nonzero still tangents admits one braid axis. -/
theorem exists_braid_axis {ι : Type*} [Finite ι] (v : ι → FlagSourcePlane)
    (hv : ∀ i, v i ≠ 0) : ∃ c : ℝ, ∀ i, (v i).1 + c * (v i).2 ≠ 0 := by
  classical
  let _ := Fintype.ofFinite ι
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset
    (Finset.univ.image (fun i => -(v i).1 / (v i).2))
  refine ⟨c, fun i e => ?_⟩
  by_cases h : (v i).2 = 0
  · exact hv i (Prod.ext (by simpa [h] using e) h)
  · have he : c = -(v i).1 / (v i).2 := (eq_div_iff h).mpr (by linarith)
    exact hc (he ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))

private theorem eval_plane {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : FlagSourcePlane →L[ℝ] W) (p : FlagSourcePlane) :
    L p = p.1 • L (1, 0) + p.2 • L (0, 1) := by
  rw [← map_smul, ← map_smul, ← map_add]
  congr 1
  ext <;> simp

/-- The two-dimensional source derivative of (height, axis) is invertible
for every sheet using the same axis. -/
theorem exists_common_heightAxis {ι : Type*} [Finite ι]
    (L : ι → FlagSourcePlane →L[ℝ] FlagProjectionSpace) (hL : ∀ i, Injective (L i))
    (ht : ∀ i, ∃ u, ((L i) u).2.2 ≠ 0) :
    ∃ c : ℝ, ∀ i, ((heightAxis c).comp (L i)).IsInvertible := by
  let H (i : ι) := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp ((heightAxis 0).comp (L i))
  let u (i : ι) : FlagSourcePlane := (-(H i (0, 1)), H i (1, 0))
  have hu (i : ι) : u i ≠ 0 := by
    intro e
    have h1 : H i (1, 0) = 0 := congrArg Prod.snd e
    have h2 : H i (0, 1) = 0 := neg_eq_zero.mp (congrArg Prod.fst e)
    obtain ⟨w, hw⟩ := ht i
    exact hw (show H i w = 0 by rw [eval_plane, h1, h2]; simp)
  have huH (i : ι) : H i (u i) = 0 := by
    rw [eval_plane]
    simp [u, mul_comm]
  let v (i : ι) : FlagSourcePlane := ((L i (u i)).1, (L i (u i)).2.1)
  have hv (i : ι) : v i ≠ 0 := by
    intro e
    apply hu i
    apply hL i
    rw [map_zero]
    have hx := congrArg (fun p : FlagSourcePlane => p.1) e
    have hy := congrArg (fun p : FlagSourcePlane => p.2) e
    exact Prod.ext hx (Prod.ext hy (huH i))
  obtain ⟨c, hc⟩ := exists_braid_axis v hv
  refine ⟨c, fun i => ?_⟩
  let X := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp ((heightAxis c).comp (L i))
  have hXu : X (u i) ≠ 0 := hc i
  have det : -(H i (0, 1)) * X (1, 0) + H i (1, 0) * X (0, 1) ≠ 0 := by
    simpa only [eval_plane X (u i), u, smul_eq_mul] using hXu
  have hinj : Injective ((heightAxis c).comp (L i)) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro p hp
    have h : H i p = 0 := congrArg Prod.fst hp
    have x : X p = 0 := congrArg Prod.snd hp
    rw [eval_plane] at h x
    simp only [smul_eq_mul] at h x
    apply Prod.ext
    · apply (mul_eq_zero.mp (show p.1 * (-(H i (0, 1)) * X (1, 0) + H i (1, 0) * X (0, 1)) = 0 by
        linear_combination X (0, 1) * h - H i (0, 1) * x)).resolve_right det
    · apply (mul_eq_zero.mp (show p.2 * (-(H i (0, 1)) * X (1, 0) + H i (1, 0) * X (0, 1)) = 0 by
        linear_combination H i (1, 0) * x - X (1, 0) * h)).resolve_right det
  exact (ContinuousLinearMap.isInvertible_iff_injective_of_finrank_eq rfl).mpr hinj

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]

/-- Actual lifted sheet in a source chart, including depth, before changing
its two local coordinates to height and braid axis. -/
def sourceLift (A : FlagFamily M) (p : M) (z : ℝ × FlagSourcePlane) : FlagAmbientSpace :=
  A.embed z.1 ((chartAt FlagSourcePlane p).symm z.2)

/-- The physical lift is jointly smooth at its source-chart center. -/
theorem contDiffAt_sourceLift_of_mem (A : FlagFamily M) (p : M) (z : ℝ × FlagSourcePlane)
    (hz : z.2 ∈ (chartAt FlagSourcePlane p).target) : ContDiffAt ℝ ∞ (A.sourceLift p) z := by
  have hc := contMDiffOn_chart_symm (I := 𝓘(ℝ, FlagSourcePlane)) (x := p) (n := ∞)
  have hs := hc.contMDiffAt ((chartAt FlagSourcePlane p).open_target.mem_nhds hz)
  exact (A.smooth.contMDiffAt.comp z
    ((contDiffAt_fst : ContDiffAt ℝ ∞ Prod.fst z).contMDiffAt.prodMk
      (hs.comp z (contDiffAt_snd : ContDiffAt ℝ ∞ Prod.snd z).contMDiffAt))).contDiffAt

/-- Joint smoothness at the physical source point. -/
theorem contDiffAt_sourceLift (A : FlagFamily M) (s : ℝ) (p : M) :
    ContDiffAt ℝ ∞ (A.sourceLift p) (s, chartAt FlagSourcePlane p p) :=
  A.contDiffAt_sourceLift_of_mem p _ (mem_chart_target _ _)

/-- Fixed-outer-time projected sheet derivative in its own source chart. -/
def projectedSheetDerivative (A : FlagFamily M) (s : ℝ) (p : M) :
    FlagSourcePlane →L[ℝ] FlagProjectionSpace :=
  fderiv ℝ (fun w => (A.sourceLift p (s, w)).1) (chartAt FlagSourcePlane p p)

/-- Linearize the physical still crossing at fixed outer time. The second
output is the first sheet's physical height velocity (F l.599–601). -/
theorem IsTransverseStillPair.surjective_tangents {A : FlagFamily M} {s : ℝ} {x : Fin 2 → M}
    (hr : A.IsTransverseStillPair s x) :
    let L (i : Fin 2) := A.projectedSheetDerivative s (x i)
    Surjective (fun w : Fin 2 → FlagSourcePlane =>
      ((fun i : Fin 1 => L i.succ (w i.succ) - L 0 (w 0)), (L 0 (w 0)).2.2)) := by
  let z (i : Fin 2) := chartAt FlagSourcePlane (x i) (x i)
  let L (i : Fin 2) := A.projectedSheetDerivative s (x i)
  let D (i : Fin 2) := (L i).comp (ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin 2 => FlagSourcePlane) i)
  have hd (i : Fin 2) : HasFDerivAt (fun w : Fin 2 → FlagSourcePlane =>
      (A.sourceLift (x i) (s, w i)).1) (D i) z := by
    have h : HasFDerivAt (fun w => (A.sourceLift (x i) (s, w)).1) (L i) (z i) :=
      (((A.contDiffAt_sourceLift s (x i)).fst.comp (z i)
        (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)).hasFDerivAt
    have he : HasFDerivAt (fun w : Fin 2 → FlagSourcePlane => w i)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => FlagSourcePlane) i) z :=
      hasFDerivAt_apply i z
    exact h.comp (f := fun w : Fin 2 → FlagSourcePlane => w i) z he
  let P := (ContinuousLinearMap.pi (fun j : Fin 1 => D j.succ - D 0)).prod
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp (D 0)))
  have hP : HasFDerivAt (fun w : Fin 2 → FlagSourcePlane =>
      (A.multipleDifference x (s, w),
        A.height s ((chartAt FlagSourcePlane (x 0)).symm (w 0)))) P z :=
    (hasFDerivAt_pi.mpr fun j : Fin 1 => (hd j.succ).sub (hd 0)).prodMk (hd 0).snd.snd
  change Surjective (fderiv ℝ _ z) at hr
  rw [hP.fderiv] at hr
  exact hr

/-- The fixed-time pair rank makes the first sheet immersed with noncritical
height. Relabelling supplies the corresponding statement for every sheet. -/
theorem IsTransverseStillPair.first_sheet {A : FlagFamily M} {s : ℝ} {x : Fin 2 → M}
    (hr : A.IsTransverseStillPair s x) :
    Injective (A.projectedSheetDerivative s (x 0)) ∧
      ∃ v, (A.projectedSheetDerivative s (x 0) v).2.2 ≠ 0 := by
  let L (i : Fin 2) := A.projectedSheetDerivative s (x i)
  let D (i : Fin 2) := (L i).comp (ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin 2 => FlagSourcePlane) i)
  let P := (ContinuousLinearMap.pi (fun j : Fin 1 => D j.succ - D 0)).prod
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp (D 0)))
  have hr : Surjective P := hr.surjective_tangents
  have hi := (ContinuousLinearMap.isInvertible_iff_surjective_of_finrank_eq
    (A := P) (by simp [FlagSourcePlane, FlagProjectionSpace, Module.finrank_pi_fintype,
      Module.finrank_prod])).mpr hr |>.injective
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    have he : P ![v, 0] = 0 := by
      apply Prod.ext
      · funext j
        fin_cases j
        simp [P, D, L, hv]
      · simp [P, D, L, hv]
    have he' : (![v, 0] : Fin 2 → FlagSourcePlane) = 0 := hi (he.trans P.map_zero.symm)
    exact congrFun he' 0
  · obtain ⟨w, hw⟩ := hr (0, 1)
    exact ⟨w 0, (show (L 0 (w 0)).2.2 = 1 from congrArg Prod.snd hw).trans_ne one_ne_zero⟩

/-- One braid angle gives an invertible actual height-and-axis derivative
on all four source charts of the same generic quadruple. -/
theorem exists_quadruple_heightAxis {A : FlagFamily M} (h : FlagGeneric A)
    (q : A.multiple 4) (hs : q.val.1 ∈ Icc (0 : ℝ) 1) (hq : ∀ i, q.val.2 i ∈ A.core) :
    ∃ c : ℝ, ∀ i,
      ((heightAxis c).comp (A.projectedSheetDerivative q.val.1 (q.val.2 i))).IsInvertible := by
  have each (i : Fin 4) : Injective (A.projectedSheetDerivative q.val.1 (q.val.2 i)) ∧
      ∃ v, (A.projectedSheetDerivative q.val.1 (q.val.2 i) v).2.2 ≠ 0 := by
    let e : Fin 2 ↪ Fin 4 := (Fin.castLEEmb (by decide : 2 ≤ 4)).trans (Equiv.swap 0 i).toEmbedding
    have h0 : e 0 = i := by simp [e]
    simpa only [Function.comp_apply, h0] using (h.quadruple_still_transverse q hs hq e).first_sheet
  exact exists_common_heightAxis _ (fun i => (each i).1) (fun i => (each i).2)

/-- Read actual outer time, height and braid coordinate on a source-chart point. -/
def readAxis (A : FlagFamily M) (p : M) (c : ℝ) (z : ℝ × FlagSourcePlane) :
    ℝ × FlagSourcePlane := (z.1, heightAxis c (A.sourceLift p z).1)

/-- Source coordinates for the actual lifted sheet over outer time, height and
the chosen braid coordinate. Both inverse identities hold on neighborhoods. -/
structure BraidChart (A : FlagFamily M) (s : ℝ) (p : M) (c : ℝ) where
  /-- Actual source-chart point over the prescribed outer time, height and braid position. -/
  source : ℝ × FlagSourcePlane → FlagSourcePlane
  center : source (s, heightAxis c (A.projection s p)) = chartAt FlagSourcePlane p p
  smooth : ContDiff ℝ ∞ source
  reads : ∀ᶠ z in 𝓝 (s, heightAxis c (A.projection s p)),
    A.readAxis p c (z.1, source z) = z
  recovers : ∀ᶠ w in 𝓝 (s, chartAt FlagSourcePlane p p),
    source (A.readAxis p c w) = w.2

/-- Solve simultaneously for both source coordinates. The global smooth
representative agrees with the physical inverse on its original chart germ. -/
theorem nonempty_braidChart {A : FlagFamily M} {s : ℝ} {p : M} {c : ℝ}
    (hi : ((heightAxis c).comp (A.projectedSheetDerivative s p)).IsInvertible) :
    Nonempty (BraidChart A s p c) := by
  let w₀ := chartAt FlagSourcePlane p p
  let z₀ := (s, heightAxis c (A.projection s p))
  let F (z : (ℝ × FlagSourcePlane) × FlagSourcePlane) :=
    heightAxis c (A.sourceLift p (z.1.1, z.2)).1 - z.1.2
  let O : Set ((ℝ × FlagSourcePlane) × FlagSourcePlane) :=
    Prod.snd ⁻¹' (chartAt FlagSourcePlane p).target
  have ho : IsOpen O := (chartAt FlagSourcePlane p).open_target.preimage continuous_snd
  have hmem : (z₀, w₀) ∈ O := mem_chart_target _ _
  have hsmooth : ContDiffOn ℝ ∞ F O := by
    intro z hz
    have hsrc := contMDiffOn_chart_symm (I := 𝓘(ℝ, FlagSourcePlane)) (x := p) (n := ∞)
    have hchart := hsrc.contMDiffAt ((chartAt FlagSourcePlane p).open_target.mem_nhds hz)
    have hg : ContDiffAt ℝ ∞ (fun w : (ℝ × FlagSourcePlane) × FlagSourcePlane =>
        A.sourceLift p (w.1.1, w.2)) z :=
      (A.smooth.contMDiffAt.comp z
        (((contDiffAt_fst.comp z contDiffAt_fst).contMDiffAt).prodMk
          (hchart.comp z contDiffAt_snd.contMDiffAt))).contDiffAt
    exact (((heightAxis c).contDiff.contDiffAt.comp z hg.fst).sub
      (contDiffAt_snd.comp z contDiffAt_fst)).contDiffWithinAt
  have hf := hsmooth.contDiffAt (ho.mem_nhds hmem)
  have hpart : fderiv ℝ F (z₀, w₀) ∘L ContinuousLinearMap.inr ℝ (ℝ × FlagSourcePlane)
      FlagSourcePlane = (heightAxis c).comp (A.projectedSheetDerivative s p) := by
    have h₁ := (hf.differentiableAt (by simp)).hasFDerivAt.comp w₀
      (hasFDerivAt_prodMk_right z₀ w₀)
    have h₂ := (((A.contDiffAt_sourceLift s p).fst.comp w₀
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)).hasFDerivAt
    exact h₁.fderiv.symm.trans (((heightAxis c).hasFDerivAt.comp w₀ h₂).sub_const z₀.2).fderiv
  have hinv := hpart ▸ hi
  let g := hf.implicitFunction (by simp) hinv
  obtain ⟨V, hV, hV₀, hg⟩ := hsmooth.exists_isOpen_contDiffOn_implicitFunction
    ho hmem (by simp) hinv
  obtain ⟨G, hG, _, _, _, hGg⟩ := hg.exists_contDiff_eventuallyEq_on_isCompact
    (isCompact_singleton (x := z₀)) hV (singleton_subset_iff.mpr hV₀)
  have he : G =ᶠ[𝓝 z₀] g := hGg z₀ (mem_singleton z₀)
  have hF₀ : F (z₀, w₀) = 0 := by
    simp [F, sourceLift, w₀, z₀, projection,
      (chartAt FlagSourcePlane p).left_inv (mem_chart_source _ _)]
  have hg0 : g z₀ = w₀ := hf.implicitFunction_apply_self (by simp) hinv
  refine ⟨⟨G, he.self_of_nhds.trans hg0, hG, ?_, ?_⟩⟩
  · filter_upwards [he, hf.eventually_apply_implicitFunction (by simp) hinv] with z hze hzf
    refine Prod.ext (by rfl) ?_
    rw [hF₀] at hzf
    change heightAxis c (A.sourceLift p (z.1, G z)).1 = z.2
    rw [hze]
    exact sub_eq_zero.mp hzf
  · have hread : ContinuousAt (A.readAxis p c) (s, w₀) :=
      continuousAt_fst.prodMk ((heightAxis c).continuous.continuousAt.comp
        (A.contDiffAt_sourceLift s p).continuousAt.fst)
    have hcenter : A.readAxis p c (s, w₀) = z₀ := by
      simp [readAxis, sourceLift, w₀, z₀, projection,
      (chartAt FlagSourcePlane p).left_inv (mem_chart_source _ _)]
    have hread' : Tendsto (A.readAxis p c) (𝓝 (s, w₀)) (𝓝 z₀) := hcenter ▸ hread
    have htrack := hread'.prodMk_nhds continuous_snd.continuousAt
    filter_upwards [he.comp_tendsto hread', htrack.eventually
      (hf.eventually_apply_eq_iff_implicitFunction (by simp) hinv)] with w hwe hwf
    have hzero : F (A.readAxis p c w, w.2) = 0 := by simp [F, readAxis]
    exact hwe.trans (hwf.mp (hzero.trans hF₀.symm))

/-- The four physical sheets admit graph coordinates with the same braid
direction. The chart recovers every nearby source point as well as its depth. -/
theorem exists_quadruple_braidCharts {A : FlagFamily M} (h : FlagGeneric A)
    (q : A.multiple 4) (hs : q.val.1 ∈ Icc (0 : ℝ) 1) (hq : ∀ i, q.val.2 i ∈ A.core) :
    ∃ c : ℝ, Nonempty (∀ i, BraidChart A q.val.1 (q.val.2 i) c) := by
  obtain ⟨c, hc⟩ := exists_quadruple_heightAxis h q hs hq
  exact ⟨c, ⟨fun i => (nonempty_braidChart (hc i)).some⟩⟩

/-- The inverse planar coordinates for the braid axis and the signed lateral
coordinate `−y`. This convention preserves the orientation of the still plane. -/
def unpackBraid (c : ℝ) (z g : ℝ × ℝ) : FlagAmbientSpace :=
  ((z.2 + c * g.1, -g.1, z.1), g.2)

/-- Read the lateral position and the depth of the original physical source
on each fiber of the common chart. A globally smooth representative has the
same germ, so the supported deformation applies without extending the surface. -/
theorem BraidChart.exists_lifted_graph {A : FlagFamily M} {s : ℝ} {p : M} {c : ℝ}
    (b : BraidChart A s p c) :
    ∃ f : ℝ × FlagSourcePlane → ℝ × ℝ, ContDiff ℝ ∞ f ∧
      ∀ᶠ z in 𝓝 (s, heightAxis c (A.projection s p)),
        A.sourceLift p (z.1, b.source z) = unpackBraid c z.2 (f z) := by
  let z₀ := (s, heightAxis c (A.projection s p))
  let lift (z : ℝ × FlagSourcePlane) := A.sourceLift p (z.1, b.source z)
  let g (z : ℝ × FlagSourcePlane) : ℝ × ℝ := (-(lift z).1.2.1, (lift z).2)
  let O := b.source ⁻¹' (chartAt FlagSourcePlane p).target
  have ho : IsOpen O := (chartAt FlagSourcePlane p).open_target.preimage b.smooth.continuous
  have hmem : z₀ ∈ O := by
    change b.source z₀ ∈ (chartAt FlagSourcePlane p).target
    rw [show b.source z₀ = _ from b.center]
    exact mem_chart_target _ _
  have hg : ContDiffOn ℝ ∞ g O := by
    intro z hz
    have h := (A.contDiffAt_sourceLift_of_mem p (z.1, b.source z) hz).comp z
      (contDiffAt_fst.prodMk b.smooth.contDiffAt)
    exact (h.fst.snd.fst.neg.prodMk h.snd).contDiffWithinAt
  obtain ⟨f, hf, _, he⟩ := hg.exists_contDiff_eventuallyEq_of_finiteDimensional (ho.mem_nhds hmem)
  refine ⟨f, hf, ?_⟩
  filter_upwards [he, b.reads] with z hz hr
  have ht : (lift z).1.2.2 = z.2.1 := congrArg (fun w : ℝ × FlagSourcePlane => w.2.1) hr
  have hb : (lift z).1.1 + c * (lift z).1.2.1 = z.2.2 :=
    congrArg (fun w : ℝ × FlagSourcePlane => w.2.2) hr
  rw [hz]
  change lift z = _
  refine Prod.ext ?_ (by rfl)
  apply Prod.ext
  · dsimp [unpackBraid, g]
    linarith
  · exact Prod.ext (by simp [unpackBraid, g]) ht

end ExoticS4.Movie.FlagFamily
