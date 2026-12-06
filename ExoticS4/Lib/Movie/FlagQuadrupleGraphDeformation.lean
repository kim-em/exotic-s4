module

public import ExoticS4.Lib.Movie.FlagQuadrupleAxis
public import ExoticS4.Lib.Movie.ExceptionalGraphChamber

/-!
# Supported tangent deformation at a physical flagged quadruple

F lines 587–601. The common braid charts put the actual lifted sheets into
centered graph coordinates. Fixed-outer-time rank on the three independent
sources descends to the two lateral differences on the common (height, axis)
plane. This supplies the derivative isomorphisms of the supported deformation.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.FlagFamily

open Filter Function Set ExceptionalGraphDeformation
open scoped ContDiff Manifold Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]

/-- The actual common outer time, height and braid position of the quadruple. -/
def braidCenter {A : FlagFamily M} (q : A.multiple 4) (c : ℝ) : ℝ × FlagSourcePlane :=
  (q.val.1, heightAxis c (A.projection q.val.1 (q.val.2 0)))

/-- Centered graph representatives and the physical source changes for all four
sheets, with one joint germ of the lifted identities. -/
structure QuadrupleGraphPatch (A : FlagFamily M) (q : A.multiple 4) (c : ℝ) where
  /-- The physical source chart of each of the four participating sheets. -/
  charts : ∀ i, BraidChart A q.val.1 (q.val.2 i) c
  /-- Centered lateral and depth functions for the four lifted sheets. -/
  graph : FourGraphs
  smooth : ContDiff ℝ ∞ graph
  lifts : ∀ᶠ z in 𝓝 0, ∀ i : Fin 4,
    let w := braidCenter q c + z
    A.sourceLift (q.val.2 i) (w.1, (charts i).source w) = unpackBraid c w.2 (graph z i)

namespace QuadrupleGraphPatch

variable {A : FlagFamily M} {q : A.multiple 4} {c : ℝ}

/-- The patched graphs start at the same planar point as the original lifts. -/
theorem source_center (P : QuadrupleGraphPatch A q c) (i : Fin 4) :
    (P.charts i).source (braidCenter q c) = chartAt FlagSourcePlane (q.val.2 i) (q.val.2 i) := by
  simpa only [braidCenter, q.property.2 i 0] using (P.charts i).center

theorem lateral_center (P : QuadrupleGraphPatch A q c) (i : Fin 4) :
    (P.graph 0 i).1 = (P.graph 0 0).1 := by
  have hj (j : Fin 4) : (A.projection q.val.1 (q.val.2 j)).2.1 = -(P.graph 0 j).1 := by
    have h := P.lifts.self_of_nhds j
    simp only [add_zero, P.source_center] at h
    simpa only [sourceLift, OpenPartialHomeomorph.left_inv _ (mem_chart_source _ _),
      unpackBraid, braidCenter, projection] using congrArg (fun w : FlagAmbientSpace => w.1.2.1) h
  exact neg_injective ((hj i).symm.trans ((congrArg (fun p : FlagProjectionSpace => p.2.1)
    (q.property.2 i 0)).trans (hj 0)))

/-- Select actual centered graph functions from the fixed-time pair ranks. -/
theorem exists_patch [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M] (h : FlagGeneric A)
    (q : A.multiple 4) (hs : q.val.1 ∈ Icc (0 : ℝ) 1) (hq : ∀ i, q.val.2 i ∈ A.core) :
    ∃ c, Nonempty (QuadrupleGraphPatch A q c) := by
  obtain ⟨c, ⟨b⟩⟩ := exists_quadruple_braidCharts h q hs hq
  choose f hf he using fun i => (b i).exists_lifted_graph
  let z₀ := braidCenter q c
  have hc : Tendsto (fun z => z₀ + z) (𝓝 0) (𝓝 z₀) := by
    simpa only [add_zero, id_eq] using (tendsto_const_nhds (x := z₀)).add (tendsto_id (x := 𝓝 0))
  refine ⟨c, ⟨⟨b, fun z i => f i (z₀ + z),
    contDiff_pi.mpr fun i => (hf i).comp (contDiff_const.add contDiff_id), ?_⟩⟩⟩
  refine Filter.eventually_all.mpr fun i => ?_
  have he' := he i
  rw [q.property.2 i 0] at he'
  exact hc.eventually he'

private def liftDiff (c : ℝ) : FlagSourcePlane →L[ℝ] (Fin 2 → FlagProjectionSpace) :=
  .pi fun j =>
    let l : FlagSourcePlane →L[ℝ] ℝ := if j = 0 then .fst ℝ ℝ ℝ else .snd ℝ ℝ ℝ
    (c • l).prod ((-l).prod 0)

/-- The three source-chart velocities corresponding to one still velocity. -/
private def config (P : QuadrupleGraphPatch A q c) (i : Fin 4) (e : FlagSourcePlane)
    (j : Fin 3) : FlagSourcePlane :=
  (P.charts (i.succAbove j)).source (braidCenter q c + (0, e))

private theorem difference_germ (P : QuadrupleGraphPatch A q c) (i : Fin 4) :
    ∀ᶠ e in 𝓝 0,
      A.multipleDifference (q.val.2 ∘ i.succAbove) (q.val.1, P.config i e) =
        liftDiff c (tripleDifference i (P.graph (0, e))) := by
  have ht : Tendsto (fun e : FlagSourcePlane => ((0 : ℝ), e)) (𝓝 0) (𝓝 0) :=
    continuousAt_const.prodMk continuousAt_id
  filter_upwards [ht.eventually P.lifts] with e he
  have ha (j : Fin 3) : A.projection q.val.1
      ((chartAt FlagSourcePlane (q.val.2 (i.succAbove j))).symm (P.config i e j)) =
      (unpackBraid c ((braidCenter q c).2 + e) (P.graph (0, e) (i.succAbove j))).1 := by
    simpa only [sourceLift, braidCenter, Prod.fst_add, add_zero, Prod.snd_add, config,
      Prod.mk_zero_zero, projection] using congrArg Prod.fst (he (i.succAbove j))
  funext j
  simp only [multipleDifference, Function.comp_apply]
  rw [ha j.succ, ha 0]
  fin_cases j <;> ext <;> simp [liftDiff, tripleDifference, unpackBraid] <;> ring

private theorem config_smooth (P : QuadrupleGraphPatch A q c) (i : Fin 4) :
    ContDiff ℝ ∞ (P.config i) :=
  contDiff_pi.mpr fun j => (P.charts (i.succAbove j)).smooth.comp (contDiff_const.add
    (contDiff_const.prodMk contDiff_id))

variable [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]

private theorem config_injective_derivative (P : QuadrupleGraphPatch A q c) (i : Fin 4) :
    Injective (fderiv ℝ (P.config i) 0) := by
  let p := q.val.2 (i.succAbove 0)
  let R (x : Fin 3 → FlagSourcePlane) := heightAxis c (A.sourceLift p (q.val.1, x 0)).1
  have hz : P.config i 0 0 = chartAt FlagSourcePlane p p := by
    change (P.charts _).source (braidCenter q c + 0) = _
    rw [add_zero, source_center]
  have hR : DifferentiableAt ℝ R (P.config i 0) := by
    have hs := A.contDiffAt_sourceLift q.val.1 p
    rw [← hz] at hs
    have h := hs.comp (f := fun w : Fin 3 → FlagSourcePlane => (q.val.1, w 0))
      (P.config i 0) (contDiffAt_const.prodMk (contDiffAt_apply ℝ _ (0 : Fin 3) _))
    exact ((heightAxis c).contDiff.contDiffAt.comp _ h.fst).differentiableAt (by simp)
  have hread : R ∘ P.config i =ᶠ[𝓝 0] fun e => (braidCenter q c).2 + e := by
    have hh := (P.charts (i.succAbove 0)).reads
    rw [q.property.2 (i.succAbove 0) 0] at hh
    have ht : Tendsto (fun e : FlagSourcePlane => braidCenter q c + (0, e))
        (𝓝 0) (𝓝 (braidCenter q c)) := by
      have ht : Tendsto (fun e : FlagSourcePlane => ((0 : ℝ), e)) (𝓝 0) (𝓝 0) :=
        continuousAt_const.prodMk continuousAt_id
      simpa only [add_zero] using (tendsto_const_nhds (x := braidCenter q c)).add ht
    filter_upwards [ht.eventually hh] with e he
    simpa only [readAxis, braidCenter, Prod.fst_add, Prod.snd_add, add_zero, R, config, p,
      Function.comp_apply]
      using congrArg Prod.snd he
  have hd := hread.fderiv_eq (𝕜 := ℝ)
  have ht : HasFDerivAt (fun e : FlagSourcePlane => (braidCenter q c).2 + e)
      (ContinuousLinearMap.id ℝ FlagSourcePlane) 0 := (hasFDerivAt_id _).const_add _
  rw [fderiv_comp _ hR ((P.config_smooth i).differentiable (by simp) _), ht.fderiv] at hd
  exact Injective.of_comp (f := fderiv ℝ R (P.config i 0))
    (show Injective ((fderiv ℝ R (P.config i 0)) ∘L fderiv ℝ (P.config i) 0) by
      rw [hd]; exact injective_id)

/-- Descend the source triple-rank test to the two lateral differences.
A vector annihilated by both graph differences gives three equal physical
projection velocities and therefore vanishes by the actual fixed-time rank. -/
theorem triple_invertible (P : QuadrupleGraphPatch A q c) (h : FlagGeneric A)
    (hs : q.val.1 ∈ Icc (0 : ℝ) 1) (hq : ∀ i, q.val.2 i ∈ A.core) (i : Fin 4) :
    (fderiv ℝ (tripleDifference i ∘ P.graph) 0 ∘L
      ContinuousLinearMap.inr ℝ ℝ FlagSourcePlane).IsInvertible := by
  let x := q.val.2 ∘ i.succAbove
  let D (v : Fin 3 → FlagSourcePlane) := A.multipleDifference x (q.val.1, v)
  let g (e : FlagSourcePlane) := tripleDifference i (P.graph (0, e))
  have hcenter : P.config i 0 = fun j => chartAt FlagSourcePlane (x j) (x j) := by
    funext j
    change (P.charts _).source (braidCenter q c + 0) = _
    rw [add_zero, source_center]
    rfl
  have hD : DifferentiableAt ℝ D (P.config i 0) := by
    rw [hcenter]
    exact (((A.contDiffAt_multipleDifference q.val.1 x).comp _
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp))
  have hinj : Injective (fderiv ℝ D (P.config i 0)) := by
    rw [hcenter]
    apply (ContinuousLinearMap.isInvertible_iff_surjective_of_finrank_eq (A := fderiv ℝ D _)
      (by simp [FlagSourcePlane, FlagProjectionSpace, Module.finrank_pi_fintype,
        Module.finrank_prod])).mpr _ |>.injective
    exact h.quadruple_triple_regular q hs hq i.succAboveEmb
  have hg : ContDiff ℝ ∞ g :=
    (tripleDifference i).contDiff.comp (P.smooth.comp (contDiff_const.prodMk contDiff_id))
  have he : D ∘ P.config i =ᶠ[𝓝 0] liftDiff c ∘ g := P.difference_germ i
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ hD ((P.config_smooth i).differentiable (by simp) _),
    fderiv_comp _ (liftDiff c).differentiableAt (hg.differentiable (by simp) _),
    (liftDiff c).fderiv] at hd
  have htotal := ((tripleDifference i).contDiff.comp P.smooth).differentiable (by simp) 0
  have hfixed := htotal.hasFDerivAt.comp (0 : FlagSourcePlane)
    (hasFDerivAt_prodMk_right (0 : ℝ) (0 : FlagSourcePlane))
  change HasFDerivAt g _ 0 at hfixed
  rw [← hfixed.fderiv]
  apply (ContinuousLinearMap.isInvertible_iff_injective_of_finrank_eq rfl).mpr
  intro v w hvw
  apply P.config_injective_derivative i
  apply hinj
  exact (DFunLike.congr_fun hd v).trans ((congrArg (liftDiff c) hvw).trans
    (DFunLike.congr_fun hd w).symm)

/-- From the generic flag itself obtain one centered physical four-graph patch,
a compactly supported deformation to the tangent patch, and the true unique
triple events on a single small window for the entire deformation. -/
theorem exists_supported_quadruple_patch (h : FlagGeneric A) (q : A.multiple 4)
    (hs : q.val.1 ∈ Icc (0 : ℝ) 1) (hq : ∀ i, q.val.2 i ∈ A.core)
    {U : Set (ℝ × FlagSourcePlane)} (hU : IsOpen U) (hU0 : 0 ∈ U) :
    ∃ (c : ℝ) (P : QuadrupleGraphPatch A q c) (χ : ℝ × FlagSourcePlane → ℝ),
      ContDiff ℝ ∞ χ ∧ IsCompact (tsupport χ) ∧ tsupport χ ⊆ U ∧
      (∀ z ∉ tsupport χ, ∀ u, supported χ P.graph u z = P.graph z) ∧
      (∀ᶠ z in 𝓝 0, supported χ P.graph 1 z = P.graph 0 + fderiv ℝ P.graph 0 z) ∧
      ∃ W : Set FlagSourcePlane, IsOpen W ∧ 0 ∈ W ∧
        ∀ᶠ s : ℝ in 𝓝 0, ∀ u ∈ Icc (0 : ℝ) 1, ∀ i : Fin 4,
          ∃! e, e ∈ W ∧ ∀ j : Fin 3, (supported χ P.graph u (s, e) (i.succAbove j)).1 =
            (supported χ P.graph u (s, e) (i.succAbove 0)).1 := by
  obtain ⟨c, ⟨P⟩⟩ := exists_patch h q hs hq
  choose B hB using P.triple_invertible h hs hq
  exact ⟨c, P, exists_supported_four_graphs P.smooth P.lateral_center B
    (fun i => (hB i).symm) hU hU0⟩

omit [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M] in
/-- All physical over/under comparisons hold on a common neighborhood for
the entire supported deformation, using the true depths of the original flag. -/
theorem eventually_supported_depth_order (P : QuadrupleGraphPatch A q c)
    {χ : ℝ × FlagSourcePlane → ℝ} (hχ : ContDiff ℝ ∞ χ) :
    ∀ᶠ z in 𝓝 0, ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j : Fin 4, i ≠ j →
      ((supported χ P.graph u z i).2 < (supported χ P.graph u z j).2 ↔
        (A.embed q.val.1 (q.val.2 i)).2 < (A.embed q.val.1 (q.val.2 j)).2) := by
  let d (i : Fin 4) := (A.embed q.val.1 (q.val.2 i)).2
  let g (i : Fin 4) (v : (ℝ × FlagSourcePlane) × ℝ) := (supported χ P.graph v.2 v.1 i).2
  have hd0 (i : Fin 4) : (P.graph 0 i).2 = d i := by
    have he := P.lifts.self_of_nhds i
    simp only [add_zero, P.source_center] at he
    simpa only [sourceLift, OpenPartialHomeomorph.left_inv _ (mem_chart_source _ _), unpackBraid,
      braidCenter, d] using (congrArg Prod.snd he).symm
  have hg (i : Fin 4) : Continuous (g i) :=
    ((continuous_apply i).comp ((smooth_supported hχ P.smooth).continuous.comp continuous_swap)).snd
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro u _
  have hu (i : Fin 4) : g i (0, u) = d i := by simp [g, supported, rescale, hd0]
  refine Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => ?_
  by_cases he : i = j
  · exact Filter.Eventually.of_forall fun _ hn => (hn he).elim
  have hd : d i ≠ d j := fun hij => he (q.property.1 ((A.embedding _).injective
    (Prod.ext (q.property.2 i j) hij)))
  rcases lt_or_gt_of_ne hd with h | h
  · exact ((hg i).continuousAt.eventually_lt (hg j).continuousAt
      (show g i (0, u) < g j (0, u) by simpa only [hu] using h)).mono fun _ hz _ => iff_of_true hz h
  · exact ((hg j).continuousAt.eventually_lt (hg i).continuousAt
      (show g j (0, u) < g i (0, u) by simpa only [hu] using h)).mono
        fun _ hz _ => iff_of_false hz.not_gt h.not_gt

end QuadrupleGraphPatch
end ExoticS4.Movie.FlagFamily
