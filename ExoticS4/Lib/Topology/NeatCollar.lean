/-
Compatible collars of neat embeddings.
-/
module

public import TauCeti.Geometry.Manifold.Boundary.BoundaryFlow.Collar
public import TauCeti.Geometry.Manifold.Boundary.BoundaryFlow.Global
public import TauCeti.Geometry.Manifold.Boundary.BoundaryFlow.Basic
public import TauCeti.Geometry.Manifold.Boundary.BoundaryFlow.LocalDiffeomorph
public import TauCeti.Geometry.Manifold.Boundary.Collar.Smooth
public import TauCeti.Geometry.Manifold.Boundary.Collar.Scale
public import TauCeti.Geometry.Manifold.Boundary.Depth
public import TauCeti.Geometry.Manifold.Boundary.SmoothMap
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
public import TauCeti.Geometry.Manifold.Boundary.Orientation
public import TauCeti.Geometry.Manifold.Boundary.Charts
public import Mathlib.Geometry.Manifold.Immersion
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Compatible collars of neat embeddings

Let `e : S → W` be a smooth embedding of a compact manifold with boundary which carries boundary
points exactly to boundary points. Then `S` and `W` have smooth collars which `e` intertwines
(`ExoticS4.exists_smoothCollar_comp_eq`).

A field on `W` that is constant in the normal-form charts of `e` is tangent to the image and,
by neatness, points inward along the boundary (`ExoticS4.exists_pos_equiv_inl_apply_zero`). Such
local fields glue by a partition of unity to a smooth field `v` on `W`, inward along `∂W` and
tangent to `e(S)` (`ExoticS4.exists_inward_field_tangent`). It pulls back to a smooth inward field
`u` on `S` (`ExoticS4.exists_pullback_inward_field`). By uniqueness of integral curves, `e` carries
the flow lines of `u` from `∂S` to flow lines of `v` from `∂W`. Rescaling both flow-outs by a
common smooth depth on `∂W` gives the two collars.

## References

* M. Hirsch, *Differential Topology*, Springer GTM 33 (1976), Chapter 4, Theorem 6.2.
* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013), Theorem 9.25.
-/

@[expose] public noncomputable section

open Set Function Filter Topology Bundle Manifold TauCeti TauCeti.EuclideanHalfSpace
open scoped ContDiff Manifold

namespace ExoticS4

section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E E'' F H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup E''] [NormedSpace 𝕜 E'']
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 E'' G}
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace G N]
  {n : WithTop ℕ∞} {f : M → N} {x : M}
  (h : IsImmersionAtOfComplement F I J n f x)

/-- The derivative of an immersion in its normal-form charts. -/
theorem mfderiv_codChart_extend_comp_mfderiv (hn : 1 ≤ n) {y : M} (hy : y ∈ h.domChart.source) :
    (mfderiv J 𝓘(𝕜, E'') (h.codChart.extend J) (f y)).comp (mfderiv I J f y) =
      (h.equiv.toContinuousLinearMap.comp (ContinuousLinearMap.inl 𝕜 E F)).comp
        (mfderiv I 𝓘(𝕜, E) (h.domChart.extend I) y) := by
  have hfy : f y ∈ h.codChart.source := h.source_subset_preimage_source hy
  have hψm := IsManifold.maximalAtlas_subset_of_le hn h.codChart_mem_maximalAtlas
  have hφm := IsManifold.maximalAtlas_subset_of_le hn h.domChart_mem_maximalAtlas
  have hψ : MDifferentiableAt J 𝓘(𝕜, E'') (h.codChart.extend J) (f y) :=
    (h.codChart.contMDiffAt_extend hψm hfy).mdifferentiableAt one_ne_zero
  have hφ : MDifferentiableAt I 𝓘(𝕜, E) (h.domChart.extend I) y :=
    (h.domChart.contMDiffAt_extend hφm hy).mdifferentiableAt one_ne_zero
  have hf' : MDifferentiableAt I J f y :=
    ((h.contMDiffOn y hy).contMDiffAt (h.domChart.open_source.mem_nhds hy)).mdifferentiableAt
      (by positivity)
  let P := h.equiv.toContinuousLinearMap.comp (ContinuousLinearMap.inl 𝕜 E F)
  have heq : h.codChart.extend J ∘ f =ᶠ[𝓝 y] P ∘ h.domChart.extend I := by
    filter_upwards [h.domChart.open_source.mem_nhds hy] with z hz
    have hz' : h.domChart.extend I z ∈ (h.domChart.extend I).target :=
      (h.domChart.extend I).map_source (by simpa using hz)
    have := h.writtenInCharts hz'
    simpa [P, h.domChart.left_inv hz] using this
  exact hasMFDerivAt_unique (hψ.hasMFDerivAt.comp y hf'.hasMFDerivAt)
    ((P.hasMFDerivAt.comp y hφ.hasMFDerivAt).congr_of_eventuallyEq heq)

end

section

variable {E H M EX HX X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX] {K : ModelWithCorners ℝ EX HX}
  [TopologicalSpace X] [ChartedSpace HX X]

/-- A vector field written through an extended chart of the maximal atlas: at a point `g x` of the
chart target, push the vector `c x` forward by the inverse chart. It is smooth when `g` and `c`
are. -/
theorem contMDiffOn_mfderivWithin_extend_symm {ψ : OpenPartialHomeomorph M H}
    (hψ : ψ ∈ IsManifold.maximalAtlas I ∞ M) {g c : X → E} {U : Set X}
    (hg : ContMDiffOn K 𝓘(ℝ, E) ∞ g U) (hc : ContMDiffOn K 𝓘(ℝ, E) ∞ c U)
    (hgU : MapsTo g U (ψ.extend I).target) :
    ContMDiffOn K I.tangent ∞ (fun x ↦ (⟨(ψ.extend I).symm (g x),
      mfderivWithin 𝓘(ℝ, E) I (ψ.extend I).symm (range I) (g x) (c x)⟩ : TangentBundle I M))
      U := by
  intro x hx
  have hT : (ψ.extend I).target ∈ 𝓝[range I] g x := by
    have h := (ψ.extend I).map_target (hgU hx)
    have h' := ψ.extend_target_mem_nhdsWithin (I := I) (y := (ψ.extend I).symm (g x))
      (by simpa using h)
    rwa [(ψ.extend I).right_inv (hgU hx)] at h'
  have hf : ContMDiffWithinAt 𝓘(ℝ, E) I ∞ (ψ.extend I).symm (range I) (g x) := by
    have h := contMDiffOn_extend_symm hψ (g x) (by rw [← ψ.extend_target']; exact hgU hx)
    rw [← ψ.extend_target'] at h
    exact h.mono_of_mem_nhdsWithin hT
  let p : X → TangentBundle 𝓘(ℝ, E) E := fun x ↦ (tangentBundleModelSpaceHomeomorph
    𝓘(ℝ, E)).symm (g x, c x)
  have hp : ContMDiffWithinAt K 𝓘(ℝ, E).tangent ∞ p U x :=
    contMDiff_tangentBundleModelSpaceHomeomorph_symm.contMDiffAt.comp_contMDiffWithinAt x
      ((hg x hx).prodMk_space (hc x hx))
  have htm := ContMDiffWithinAt.contMDiffWithinAt_tangentMapWithin (x₀ := p x)
    (m := ∞) (s := range I) (f := (ψ.extend I).symm) (I := 𝓘(ℝ, E)) (I' := I)
    (ψ.extend_target_subset_range (hgU hx)) hf (by simp) I.uniqueMDiffOn
  exact htm.comp x hp fun y hy ↦ ψ.extend_target_subset_range (hgU hy)

/-- The chart reading of a smooth family of tangent vectors is smooth. -/
theorem contMDiffOn_mfderiv_extend_apply {ψ : OpenPartialHomeomorph M H}
    (hψ : ψ ∈ IsManifold.maximalAtlas I ∞ M) {p : X → TangentBundle I M} {U : Set X}
    (hp : ContMDiffOn K I.tangent ∞ p U) (hpU : MapsTo (fun x ↦ (p x).proj) U ψ.source) :
    ContMDiffOn K 𝓘(ℝ, E) ∞ (fun x ↦
      mfderiv I 𝓘(ℝ, E) (ψ.extend I) (p x).proj (p x).snd) U := by
  have hT := (ψ.contMDiffOn_extend hψ).contMDiffOn_tangentMapWithin (m := ∞) (by simp)
    ψ.open_source.uniqueMDiffOn
  have hm : ContMDiff 𝓘(ℝ, E).tangent 𝓘(ℝ, E × E) ∞
      (fun q : TangentBundle 𝓘(ℝ, E) E ↦ ((q.proj, q.snd) : E × E)) := by
    have := contMDiff_tangentBundleModelSpaceHomeomorph (I := 𝓘(ℝ, E)) (n := ∞)
    rw [← modelWithCornersSelf_prod] at this
    exact this
  have hc := ((ContinuousLinearMap.snd ℝ E E).contMDiff.comp hm).comp_contMDiffOn
    (hT.comp hp hpU)
  refine hc.congr fun x hx ↦ ?_
  simp [tangentMapWithin, mfderivWithin_of_isOpen ψ.open_source (hpU hx)]
  rfl

end

section

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) 1 M]

omit [IsManifold (𝓡∂ (n + 1)) 1 M] in
/-- In any chart of the maximal atlas around a boundary point `q`, a tangent vector `v` points
inward (that is, `-v` points outward) exactly when its zeroth chart coordinate is positive. -/
theorem isOutwardPointing_neg_iff_of_mem_maximalAtlas
    {ψ : OpenPartialHomeomorph M (EuclideanHalfSpace (n + 1))}
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡∂ (n + 1)) 1 M) {q : M} (hqψ : q ∈ ψ.source)
    (hq : q ∈ (𝓡∂ (n + 1)).boundary M) (v : TangentSpace (𝓡∂ (n + 1)) q) :
    IsOutwardPointing q (-v) ↔
      0 < EuclideanSpace.proj (0 : Fin (n + 1))
        (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (ψ.extend (𝓡∂ (n + 1))) q
          v) := by
  let pr : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let f : M → ℝ := fun y ↦ ψ.extend (𝓡∂ (n + 1)) y 0
  have hext := ψ.mdifferentiableAt_extend hψ hqψ
  have hφ : mvfderiv (𝓡∂ (n + 1)) f q =
      pr.comp (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
        (ψ.extend (𝓡∂ (n + 1))) q) := by
    rw [← pr.mfderiv_eq (x := ψ.extend (𝓡∂ (n + 1)) q)]
    exact mfderiv_comp (q : M) pr.mdifferentiableAt hext
  have hmin : IsLocalMin f q := by
    have h0 : f q = 0 := by
      simpa [f] using (ModelWithCorners.mem_boundary_euclideanHalfSpace_iff hqψ).1 hq
    filter_upwards [ψ.open_source.mem_nhds hqψ] with y _
    rw [h0]
    exact (ψ y).property
  have hne : mvfderiv (𝓡∂ (n + 1)) f q ≠ 0 := by
    intro h0
    obtain ⟨w, hw⟩ := (isInvertible_mfderiv_extend hψ hqψ).surjective
      (EuclideanSpace.single 0 1)
    have h1 : pr (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
        (ψ.extend (𝓡∂ (n + 1))) q w) = 0 := by
      have := DFunLike.congr_fun (hφ.symm.trans h0) w
      exact this
    rw [hw] at h1
    simp [pr] at h1
  rw [isOutwardPointing_neg_iff_mvfderiv_pos_of_isLocalMin hq hmin hne, hφ]
  rfl

end

section

variable {k m : ℕ} {M N F : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (k + 1)) M] [TopologicalSpace N]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) N] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : WithTop ℕ∞} {f : M → N} {x : M}

/-- In the normal-form charts of an immersion that carries boundary points exactly to boundary
points, at a boundary point, the normal coordinate of the target restricted to the source slice is
a positive multiple of the normal coordinate of the source. -/
theorem exists_pos_equiv_inl_apply_zero
    (h : IsImmersionAtOfComplement F (𝓡∂ (k + 1)) (𝓡∂ (m + 1)) n f x)
    (hb : ∀ y, f y ∈ (𝓡∂ (m + 1)).boundary N ↔ y ∈ (𝓡∂ (k + 1)).boundary M)
    (hx : x ∈ (𝓡∂ (k + 1)).boundary M) :
    ∃ c : ℝ, 0 < c ∧ ∀ a : EuclideanSpace ℝ (Fin (k + 1)), h.equiv (a, 0) 0 = c * a 0 := by
  set φ := h.domChart
  set T := (φ.extend (𝓡∂ (k + 1))).target
  set ℓ : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (0 : Fin (m + 1))).comp
      (h.equiv.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ _ F))
  have hℓ (a) : ℓ a = h.equiv (a, 0) 0 := rfl
  -- Reading the normal coordinates through the charts.
  have key (u) (hu : u ∈ T) : 0 ≤ ℓ u ∧ (ℓ u = 0 ↔ u 0 = 0) := by
    set p := φ.symm ((𝓡∂ (k + 1)).symm u)
    have hp : p ∈ φ.source := by
      simpa using (φ.extend (𝓡∂ (k + 1))).map_target hu
    have hfp : f p ∈ h.codChart.source := h.source_subset_preimage_source hp
    have hcod : (h.codChart (f p)).val = h.equiv (u, 0) := by
      simpa using h.writtenInCharts hu
    have hdom : (φ p).val = u := by
      simpa using (φ.extend (𝓡∂ (k + 1))).right_inv hu
    have h1 := ModelWithCorners.mem_boundary_euclideanHalfSpace_iff hfp
    have h2 := ModelWithCorners.mem_boundary_euclideanHalfSpace_iff hp
    rw [hb, h2, hcod, hdom] at h1
    rw [hℓ, ← hcod]
    exact ⟨(h.codChart (f p)).property, by rw [hcod]; exact h1.symm⟩
  -- A neighbourhood of the base point in the half-space lies in the chart target.
  have hx₀ : x ∈ φ.source := h.mem_domChart_source
  set u₀ := φ.extend (𝓡∂ (k + 1)) x
  have hu₀ : u₀ ∈ T := (φ.extend (𝓡∂ (k + 1))).map_source (by simpa using hx₀)
  have hu₀0 : u₀ 0 = 0 := by
    simpa [u₀] using (ModelWithCorners.mem_boundary_euclideanHalfSpace_iff hx₀).1 hx
  have hℓu₀ : ℓ u₀ = 0 := (key u₀ hu₀).2.2 hu₀0
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1
    (φ.extend_target_mem_nhdsWithin (I := 𝓡∂ (k + 1)) hx₀)
  -- Small displacements of `u₀` in the half-space stay in the chart target.
  have hmem (a : EuclideanSpace ℝ (Fin (k + 1))) :
      ∃ t : ℝ, 0 < t ∧ ((u₀ + t • a) 0 ≥ 0 → u₀ + t • a ∈ T) := by
    refine ⟨ε / (2 * (‖a‖ + 1)), by positivity, fun h0 ↦ hball ⟨?_, ?_⟩⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      calc ε / (2 * (‖a‖ + 1)) * ‖a‖ ≤ ε / (2 * (‖a‖ + 1)) * (‖a‖ + 1) := by
            gcongr; linarith
        _ = ε / 2 := by field_simp
        _ < ε := by linarith
    · rw [range_modelWithCornersEuclideanHalfSpace]
      exact h0
  have hH (a : EuclideanSpace ℝ (Fin (k + 1))) (ha : a 0 = 0) : ℓ a = 0 := by
    obtain ⟨t, ht, htT⟩ := hmem a
    have h0 : (u₀ + t • a) 0 = 0 := by simp [hu₀0, ha]
    have := (key _ (htT h0.ge)).2.2 h0
    rw [map_add, map_smul, hℓu₀, zero_add, smul_eq_mul] at this
    exact (mul_eq_zero.1 this).resolve_left ht.ne'
  set e₀ : EuclideanSpace ℝ (Fin (k + 1)) := EuclideanSpace.single 0 1
  have hc : 0 < ℓ e₀ := by
    obtain ⟨t, ht, htT⟩ := hmem e₀
    have h0 : (u₀ + t • e₀) 0 = t := by simp [e₀, hu₀0]
    have hk := key _ (htT (h0.symm ▸ ht.le))
    have hpos : 0 < ℓ (u₀ + t • e₀) :=
      hk.1.lt_of_ne fun h ↦ ht.ne' (h0 ▸ (hk.2.1 h.symm))
    rw [map_add, map_smul, hℓu₀, zero_add, smul_eq_mul] at hpos
    exact pos_of_mul_pos_right hpos ht.le
  refine ⟨ℓ e₀, hc, fun a ↦ ?_⟩
  have hsplit : a = (a - a 0 • e₀) + a 0 • e₀ := by abel
  have ha0 : (a - a 0 • e₀) 0 = 0 := by simp [e₀]
  rw [← hℓ, hsplit, map_add, hH _ ha0, zero_add, map_smul, smul_eq_mul, mul_comm]
  simp [e₀]

end

section

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M]

/-- The vector field which is constant, equal to `w₀`, in a chart `ψ` of the maximal atlas. -/
noncomputable def chartField (ψ : OpenPartialHomeomorph M (EuclideanHalfSpace (n + 1)))
    (w₀ : EuclideanSpace ℝ (Fin (n + 1))) (y : M) : TangentSpace (𝓡∂ (n + 1)) y :=
  mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (𝓡∂ (n + 1))
    (ψ.extend (𝓡∂ (n + 1))).symm (range (𝓡∂ (n + 1))) (ψ.extend (𝓡∂ (n + 1)) y) w₀

variable {ψ : OpenPartialHomeomorph M (EuclideanHalfSpace (n + 1))}
  (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡∂ (n + 1)) ∞ M) (w₀ : EuclideanSpace ℝ (Fin (n + 1)))
include hψ

/-- A chart-constant field is smooth on the chart source. -/
theorem contMDiffOn_chartField :
    ContMDiffOn (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent ∞
      (fun y ↦ (⟨y, chartField ψ w₀ y⟩ : TangentBundle (𝓡∂ (n + 1)) M)) ψ.source := by
  have h := contMDiffOn_mfderivWithin_extend_symm hψ (K := 𝓡∂ (n + 1))
    (g := ψ.extend (𝓡∂ (n + 1))) (c := fun _ ↦ w₀) (U := ψ.source)
    (ψ.contMDiffOn_extend hψ) contMDiffOn_const
    (fun y hy ↦ (ψ.extend (𝓡∂ (n + 1))).map_source (by simpa using hy))
  refine h.congr fun y hy ↦ ?_
  have hy' : (ψ.extend (𝓡∂ (n + 1))).symm (ψ.extend (𝓡∂ (n + 1)) y) = y :=
    (ψ.extend (𝓡∂ (n + 1))).left_inv (by simpa using hy)
  rw [chartField]
  ext
  · exact hy'.symm
  · rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- A chart-constant field reads as its constant in the chart. -/
theorem mfderiv_extend_chartField {y : M} (hy : y ∈ ψ.source) :
    mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (ψ.extend (𝓡∂ (n + 1))) y
      (chartField ψ w₀ y) = w₀ := by
  have h := mfderiv_extend_comp_mfderivWithin_extend_symm'
    (IsManifold.maximalAtlas_subset_of_le (by simp) hψ) (y := y) (by simpa using hy)
  exact DFunLike.congr_fun h w₀

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- A chart-constant field with positive normal component points inward along the boundary. -/
theorem isOutwardPointing_neg_chartField (hw₀ : 0 < w₀ 0) {y : M} (hy : y ∈ ψ.source)
    (hby : y ∈ (𝓡∂ (n + 1)).boundary M) :
    IsOutwardPointing y (-chartField ψ w₀ y) := by
  rw [isOutwardPointing_neg_iff_of_mem_maximalAtlas
    (IsManifold.maximalAtlas_subset_of_le (by simp) hψ) hy hby,
    mfderiv_extend_chartField hψ w₀ hy]
  exact hw₀

end

section

variable {k m : ℕ} {S W F : Type*} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace (k + 1)) S] [IsManifold (𝓡∂ (k + 1)) ∞ S]
  [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (m + 1)) W]
  [IsManifold (𝓡∂ (m + 1)) ∞ W] [NormedAddCommGroup F] [NormedSpace ℝ F] {e : S → W} {x₀ : S}

omit [IsManifold (𝓡∂ (k + 1)) ∞ S] [IsManifold (𝓡∂ (m + 1)) ∞ W] in
/-- A field which is constant in the codomain chart of an immersion, equal to the image of a
vector of the source slice, is tangent to the image along the domain chart. -/
theorem chartField_mem_range_mfderiv
    (h : IsImmersionAtOfComplement F (𝓡∂ (k + 1)) (𝓡∂ (m + 1)) ∞ e x₀)
    (a : EuclideanSpace ℝ (Fin (k + 1))) {x : S} (hx : x ∈ h.domChart.source) :
    chartField h.codChart (h.equiv (a, 0)) (e x) ∈
      LinearMap.range (mfderiv (𝓡∂ (k + 1)) (𝓡∂ (m + 1)) e x).toLinearMap := by
  have hψ := h.codChart_mem_maximalAtlas
  have hφ : h.domChart ∈ IsManifold.maximalAtlas (𝓡∂ (k + 1)) 1 S :=
    IsManifold.maximalAtlas_subset_of_le (by simp) h.domChart_mem_maximalAtlas
  have hex : e x ∈ h.codChart.source := h.source_subset_preimage_source hx
  set b : TangentSpace (𝓡∂ (k + 1)) x := mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)))
    (𝓡∂ (k + 1)) (h.domChart.extend (𝓡∂ (k + 1))).symm (range (𝓡∂ (k + 1)))
    (h.domChart.extend (𝓡∂ (k + 1)) x) a
  have hb : mfderiv (𝓡∂ (k + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)))
      (h.domChart.extend (𝓡∂ (k + 1))) x b = a :=
    DFunLike.congr_fun (mfderiv_extend_comp_mfderivWithin_extend_symm' hφ
      (by simpa using hx)) a
  have hA := DFunLike.congr_fun (mfderiv_codChart_extend_comp_mfderiv h (by simp) hx) b
  have hA' : mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1)))
      (h.codChart.extend (𝓡∂ (m + 1))) (e x) (mfderiv (𝓡∂ (k + 1)) (𝓡∂ (m + 1)) e x b) =
      h.equiv (a, 0) := by
    have := hA
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply] at this
    rw [this]
    change h.equiv (ContinuousLinearMap.inl ℝ _ F (mfderiv (𝓡∂ (k + 1))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))) (h.domChart.extend (𝓡∂ (k + 1))) x b)) = _
    rw [hb]
    rfl
  refine ⟨b, ?_⟩
  have hψ1 : h.codChart ∈ IsManifold.maximalAtlas (𝓡∂ (m + 1)) 1 W :=
    IsManifold.maximalAtlas_subset_of_le (by simp) hψ
  have hinj := (isInvertible_mfderiv_extend hψ1 hex).injective
  apply hinj
  rw [mfderiv_extend_chartField hψ _ hex]
  exact hA'

omit [IsManifold (𝓡∂ (k + 1)) ∞ S] in
/-- **An inward field tangent to a neat submanifold.** For a smooth embedding of a compact
manifold with boundary carrying boundary points exactly to boundary points, there is a smooth
vector field on the target, pointing inward along the boundary, and tangent to the image. -/
theorem exists_inward_field_tangent [CompactSpace S] [T2Space W] [SigmaCompactSpace W]
    (he : IsSmoothEmbedding (𝓡∂ (k + 1)) (𝓡∂ (m + 1)) ∞ e)
    (hb : ∀ x, e x ∈ (𝓡∂ (m + 1)).boundary W ↔ x ∈ (𝓡∂ (k + 1)).boundary S) :
    ∃ v : (y : W) → TangentSpace (𝓡∂ (m + 1)) y,
      ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)).tangent ∞
        (fun y ↦ (⟨y, v y⟩ : TangentBundle (𝓡∂ (m + 1)) W)) ∧
      (∀ y ∈ (𝓡∂ (m + 1)).boundary W, IsOutwardPointing y (-v y)) ∧
      ∀ x, v (e x) ∈ LinearMap.range (mfderiv (𝓡∂ (k + 1)) (𝓡∂ (m + 1)) e x).toLinearMap := by
  set B := (𝓡∂ (m + 1)).boundary W
  let t : (y : W) → Set (TangentSpace (𝓡∂ (m + 1)) y) := fun y ↦
    {w | (y ∈ B → IsOutwardPointing y (-w)) ∧
      ∀ x, e x = y → w ∈ LinearMap.range (mfderiv (𝓡∂ (k + 1)) (𝓡∂ (m + 1)) e x).toLinearMap}
  have ht (y : W) : Convex ℝ (t y) := by
    intro w₁ h₁ w₂ h₂ a b ha hb hab
    refine ⟨fun hy ↦ ?_, fun x hx ↦ ?_⟩
    · have := IsOutwardPointing.convex (n := m) y (h₁.1 hy) (h₂.1 hy) ha hb hab
      simpa [neg_add, smul_neg, add_comm] using this
    · exact Submodule.add_mem _ (Submodule.smul_mem _ a (h₁.2 x hx))
        (Submodule.smul_mem _ b (h₂.2 x hx))
  have hB : IsClosed B := (𝓡∂ (m + 1)).isClosed_boundary one_ne_zero
  have hR : IsClosed (range e) := (isCompact_range he.contMDiff.continuous).isClosed
  have hloc : ∀ y₀ : W, ∃ U ∈ 𝓝 y₀, ∃ s : (y : W) → TangentSpace (𝓡∂ (m + 1)) y,
      ContMDiffOn (𝓡∂ (m + 1)) (𝓡∂ (m + 1)).tangent ∞
        (fun y ↦ (⟨y, s y⟩ : TangentBundle (𝓡∂ (m + 1)) W)) U ∧ ∀ y ∈ U, s y ∈ t y := by
    intro y₀
    by_cases hy₀ : y₀ ∈ B
    · by_cases hr : y₀ ∈ range e
      · obtain ⟨x₀, rfl⟩ := hr
        have hx₀ := (hb x₀).1 hy₀
        have h := he.isImmersion.isImmersionOfComplement_complement.isImmersionAt x₀
        obtain ⟨c, hc, hcL⟩ := exists_pos_equiv_inl_apply_zero h hb hx₀
        set a : EuclideanSpace ℝ (Fin (k + 1)) := EuclideanSpace.single 0 1
        have hw₀ : 0 < h.equiv (a, 0) 0 := by simp [hcL, a, hc]
        obtain ⟨O, hO, hOe⟩ := he.isEmbedding.isInducing.isOpen_iff.1 h.domChart.open_source
        have hψ := h.codChart_mem_maximalAtlas
        refine ⟨h.codChart.source ∩ O, inter_mem (h.codChart.open_source.mem_nhds
            h.mem_codChart_source) (hO.mem_nhds (by
              rw [← mem_preimage, hOe]; exact h.mem_domChart_source)),
          chartField h.codChart (h.equiv (a, 0)),
          (contMDiffOn_chartField hψ _).mono inter_subset_left, fun y hy ↦ ⟨fun hyB ↦
            isOutwardPointing_neg_chartField hψ _ hw₀ hy.1 hyB, fun x hx ↦ ?_⟩⟩
        have hxs : x ∈ h.domChart.source := by
          rw [← hOe, mem_preimage, hx]; exact hy.2
        rw [← hx]
        exact chartField_mem_range_mfderiv h a hxs
      · set ψ := chartAt (EuclideanHalfSpace (m + 1)) y₀
        have hψ : ψ ∈ IsManifold.maximalAtlas (𝓡∂ (m + 1)) ∞ W :=
          IsManifold.chart_mem_maximalAtlas y₀
        refine ⟨ψ.source ∩ (range e)ᶜ, inter_mem (ψ.open_source.mem_nhds
            (mem_chart_source _ y₀)) (hR.isOpen_compl.mem_nhds hr),
          chartField ψ (EuclideanSpace.single 0 1),
          (contMDiffOn_chartField hψ _).mono inter_subset_left, fun y hy ↦ ⟨fun hyB ↦
            isOutwardPointing_neg_chartField hψ _ (by simp) hy.1 hyB, fun x hx ↦ ?_⟩⟩
        exact (hy.2 ⟨x, hx⟩).elim
    · refine ⟨Bᶜ, hB.isOpen_compl.mem_nhds hy₀, fun _ ↦ 0,
        (Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡∂ (m + 1)))).contMDiffOn,
        fun y hy ↦ ⟨fun h ↦ (hy h).elim, fun x _ ↦ Submodule.zero_mem _⟩⟩
  obtain ⟨s, hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local
    (𝓡∂ (m + 1)) (TangentSpace (𝓡∂ (m + 1))) t ht hloc
  exact ⟨fun y ↦ s y, s.contMDiff, fun y hy ↦ (hs y).1 hy, fun x ↦ (hs (e x)).2 x rfl⟩

/-- **Pulling back an inward tangent field.** A smooth vector field on the target of a smooth
embedding which is tangent to the image is the push-forward of a smooth field on the source. If
the embedding carries boundary points exactly to boundary points and the field points inward
along the boundary of the target, the pulled-back field points inward along the boundary of the
source. -/
theorem exists_pullback_inward_field
    (he : IsSmoothEmbedding (𝓡∂ (k + 1)) (𝓡∂ (m + 1)) ∞ e)
    (hb : ∀ x, e x ∈ (𝓡∂ (m + 1)).boundary W ↔ x ∈ (𝓡∂ (k + 1)).boundary S)
    {v : (y : W) → TangentSpace (𝓡∂ (m + 1)) y}
    (hv : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)).tangent ∞
      (fun y ↦ (⟨y, v y⟩ : TangentBundle (𝓡∂ (m + 1)) W)))
    (hin : ∀ y ∈ (𝓡∂ (m + 1)).boundary W, IsOutwardPointing y (-v y))
    (htan : ∀ x, v (e x) ∈
      LinearMap.range (mfderiv (𝓡∂ (k + 1)) (𝓡∂ (m + 1)) e x).toLinearMap) :
    ∃ u : (x : S) → TangentSpace (𝓡∂ (k + 1)) x,
      ContMDiff (𝓡∂ (k + 1)) (𝓡∂ (k + 1)).tangent ∞
        (fun x ↦ (⟨x, u x⟩ : TangentBundle (𝓡∂ (k + 1)) S)) ∧
      (∀ x, mfderiv (𝓡∂ (k + 1)) (𝓡∂ (m + 1)) e x (u x) = v (e x)) ∧
      ∀ x ∈ (𝓡∂ (k + 1)).boundary S, IsOutwardPointing x (-u x) := by
  choose u hu using htan
  set hF := he.isImmersion.isImmersionOfComplement_complement
  -- In the normal-form charts at any point, `v ∘ e` reads as the chart reading of `u`.
  have hA (x₀ : S) {x : S} (hx : x ∈ (hF.isImmersionAt x₀).domChart.source) :
      mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1)))
        ((hF.isImmersionAt x₀).codChart.extend (𝓡∂ (m + 1))) (e x) (v (e x)) =
      (hF.isImmersionAt x₀).equiv (mfderiv (𝓡∂ (k + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)))
        ((hF.isImmersionAt x₀).domChart.extend (𝓡∂ (k + 1))) x (u x), 0) := by
    have h := DFunLike.congr_fun
      (mfderiv_codChart_extend_comp_mfderiv (hF.isImmersionAt x₀) (by simp) hx) (u x)
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply] at h
    rw [← hu x]
    exact h
  refine ⟨u, fun x₀ ↦ ?_, fun x ↦ hu x, fun x hx ↦ ?_⟩
  · set h := hF.isImmersionAt x₀
    set φ := h.domChart
    set ψ := h.codChart
    have hφ := h.domChart_mem_maximalAtlas
    have hψ := h.codChart_mem_maximalAtlas
    have hφ1 : φ ∈ IsManifold.maximalAtlas (𝓡∂ (k + 1)) 1 S :=
      IsManifold.maximalAtlas_subset_of_le (by simp) hφ
    let cS : S → EuclideanSpace ℝ (Fin (k + 1)) := fun x ↦ (h.equiv.symm
      (mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) (ψ.extend (𝓡∂ (m + 1)))
        (e x) (v (e x)))).1
    have hread : ContMDiffOn (𝓡∂ (k + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) ∞
        (fun x ↦ mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1)))
          (ψ.extend (𝓡∂ (m + 1))) (e x) (v (e x))) φ.source :=
      contMDiffOn_mfderiv_extend_apply hψ (p := fun x ↦ ⟨e x, v (e x)⟩)
        (hv.comp he.contMDiff).contMDiffOn fun x hx ↦ h.source_subset_preimage_source hx
    have hcS : ContMDiffOn (𝓡∂ (k + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))) ∞ cS φ.source :=
      ((ContinuousLinearMap.fst ℝ _ he.isImmersion.complement).contMDiff.comp
        h.equiv.symm.toContinuousLinearMap.contMDiff).comp_contMDiffOn hread
    have hG := contMDiffOn_mfderivWithin_extend_symm hφ (K := 𝓡∂ (k + 1))
      (g := φ.extend (𝓡∂ (k + 1))) (c := cS) (U := φ.source) (φ.contMDiffOn_extend hφ) hcS
      (fun y hy ↦ (φ.extend (𝓡∂ (k + 1))).map_source (by simpa using hy))
    refine (hG.congr fun x hx ↦ ?_).contMDiffAt
      (φ.open_source.mem_nhds h.mem_domChart_source)
    have hx' : (φ.extend (𝓡∂ (k + 1))).symm (φ.extend (𝓡∂ (k + 1)) x) = x :=
      (φ.extend (𝓡∂ (k + 1))).left_inv (by simpa using hx)
    have hc : cS x = mfderiv (𝓡∂ (k + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)))
        (φ.extend (𝓡∂ (k + 1))) x (u x) := by
      have := hA x₀ hx
      simp only [cS]
      rw [this, ContinuousLinearEquiv.symm_apply_apply]
    have hinv := DFunLike.congr_fun
      (mfderivWithin_extend_symm_comp_mfderiv_extend' hφ1 hx) (u x)
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply] at hinv
    ext
    · exact hx'.symm
    · rw [hc]
      exact (heq_of_eq hinv).symm
  · set h := hF.isImmersionAt x
    have hψ1 : h.codChart ∈ IsManifold.maximalAtlas (𝓡∂ (m + 1)) 1 W :=
      IsManifold.maximalAtlas_subset_of_le (by simp) h.codChart_mem_maximalAtlas
    have hφ1 : h.domChart ∈ IsManifold.maximalAtlas (𝓡∂ (k + 1)) 1 S :=
      IsManifold.maximalAtlas_subset_of_le (by simp) h.domChart_mem_maximalAtlas
    obtain ⟨c, hc, hcL⟩ := exists_pos_equiv_inl_apply_zero h hb hx
    have hW := (isOutwardPointing_neg_iff_of_mem_maximalAtlas hψ1 h.mem_codChart_source
      ((hb x).2 hx) (v (e x))).1 (hin _ ((hb x).2 hx))
    rw [hA x h.mem_domChart_source] at hW
    have hW' : 0 < h.equiv (_, 0) 0 := hW
    have key := hcL (mfderiv (𝓡∂ (k + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)))
      (h.domChart.extend (𝓡∂ (k + 1))) x (u x))
    rw [isOutwardPointing_neg_iff_of_mem_maximalAtlas hφ1 h.mem_domChart_source hx]
    exact pos_of_mul_pos_right (key ▸ hW') hc.le

end

section

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M]

/-- At a negative time `t`, the map `u ↦ normalRay (-u)` is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_normalRay_neg {t : ℝ} (ht : t < 0) :
    IsLocalDiffeomorphAt 𝓘(ℝ) (𝓡∂ 1) ∞ (fun u ↦ normalRay (-u)) t :=
  IsLocalDiffeomorphAt.comp
    (hf := (ContinuousLinearEquiv.neg ℝ).toDiffeomorph.isLocalDiffeomorph t)
    (hg := isLocalDiffeomorphAt_normalRay (neg_pos.2 ht))

variable [T2Space M] [CompactSpace M]

/-- **The forward flow-out of the boundary on a compact manifold.** For a smooth vector field `u`
pointing inward along the boundary of a compact Hausdorff manifold, the map
`(x, h) ↦ forwardIntegralCurve u x h⁰` from `∂M × [0, ∞)` is a local diffeomorphism at every
point. -/
theorem isLocalDiffeomorphAt_forwardFlowOut {u : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (hu : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent ∞
      (fun x ↦ (⟨x, u x⟩ : TangentBundle (𝓡∂ (n + 1)) M)))
    (hin : ∀ a ∈ (𝓡∂ (n + 1)).boundary M, IsOutwardPointing a (-u a))
    (p : ↥((𝓡∂ (n + 1)).boundary M) × EuclideanHalfSpace 1) :
    IsLocalDiffeomorphAt ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n + 1)) ∞
      (fun p : ↥((𝓡∂ (n + 1)).boundary M) × EuclideanHalfSpace 1 ↦
        forwardIntegralCurve u p.1 (p.2.val 0)) p := by
  have hV : IsOutwardPointingField (-u) :=
    isOutwardPointingField_iff.2 ⟨fun x ↦ (hu x).neg_section, fun x hx ↦ hin x hx⟩
  have hVu : -(-u) = u := neg_neg u
  rcases p.2.property.eq_or_lt with h0 | hpos
  · have hp : p = (p.1, 0) := Prod.ext rfl (normalRay_normalCoord p.2 ▸ by
      rw [← h0, normalRay_zero])
    rw [hp]
    have := hV.isLocalDiffeomorphAt_flowOut_zero p.1
    rwa [hVu] at this
  · have : Nonempty ↥((𝓡∂ (n + 1)).boundary M) := ⟨p.1⟩
    obtain ⟨Φ, hsrc, hval, -⟩ := hV.exists_partialDiffeomorph_backwardFlow
    set q : ℝ × ↥((𝓡∂ (n + 1)).boundary M) := (-(p.2.val 0), p.1)
    have hq : q.1 < 0 := neg_neg_of_pos hpos
    have hqΦ : q ∈ Φ.source := by rw [hsrc]; exact hq
    let θ : ℝ × ↥((𝓡∂ (n + 1)).boundary M) → ↥((𝓡∂ (n + 1)).boundary M) × EuclideanHalfSpace 1 :=
      fun r ↦ (r.2, normalRay (-r.1))
    have hθ : IsLocalDiffeomorphAt (𝓘(ℝ).prod (𝓡 n)) ((𝓡 n).prod (𝓡∂ 1)) ∞ θ q :=
      (IsLocalDiffeomorphAt.comp (hf := (isLocalDiffeomorphAt_normalRay_neg hq).prodMap
        ((Diffeomorph.refl (𝓡 n) ((𝓡∂ (n + 1)).boundary M) ∞).isLocalDiffeomorph q.2))
        (hg := (Diffeomorph.prodComm (𝓡∂ 1) (𝓡 n) (EuclideanHalfSpace 1)
          ((𝓡∂ (n + 1)).boundary M) ∞).isLocalDiffeomorph _)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    have hθq : θ q = p := by
      simp only [θ, q, neg_neg]
      exact Prod.ext rfl (normalRay_normalCoord p.2)
    have hΦq : IsLocalDiffeomorphAt (𝓘(ℝ).prod (𝓡 n)) (𝓡∂ (n + 1)) ∞
        (Subtype.val ∘ Φ) q :=
      IsLocalDiffeomorphAt.comp (hf := PartialDiffeomorph.isLocalDiffeomorphAt _ _ _ Φ hqΦ)
        (hg := (𝓡∂ (n + 1)).isLocalDiffeomorph_subtypeVal_interior _)
    have heq : (Subtype.val ∘ Φ) =ᶠ[𝓝 q] (fun p : ↥((𝓡∂ (n + 1)).boundary M) ×
        EuclideanHalfSpace 1 ↦ forwardIntegralCurve u p.1 (p.2.val 0)) ∘ θ := by
      filter_upwards [(isOpen_Iio.preimage continuous_fst).mem_nhds
        (hq : q ∈ Prod.fst ⁻¹' Iio 0)] with r hr
      have hr' : r.1 < 0 := hr
      simp only [comp_apply, θ, normalRay_coe_apply, max_eq_left (neg_nonneg.2 hr'.le)]
      rw [hval r (by rw [hsrc]; exact hr), hVu]
    have h := (hΦq.congr_of_eventuallyEq heq.symm).of_comp_right hθ
    rwa [hθq] at h

end

section

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M]
  [SigmaCompactSpace M]

/-- A forward flow that is locally invertible along the boundary has a positive smooth time bound
within which it stays in the flow domain and is locally invertible. -/
theorem exists_flowOut_depth {W : Set (M × ℝ)}
    (hW : ∀ x : (𝓡∂ (n + 1)).boundary M, W ∈ 𝓝 ((x : M), (0 : ℝ))) {Φ : M → ℝ → M}
    (hΦ₀ : ∀ x : (𝓡∂ (n + 1)).boundary M, IsLocalDiffeomorphAt ((𝓡 n).prod (𝓡∂ 1))
      (𝓡∂ (n + 1)) ∞
      (fun p : (𝓡∂ (n + 1)).boundary M × EuclideanHalfSpace 1 ↦ Φ p.1 (p.2.val 0)) (x, 0)) :
    ∃ δ : (let := isManifold_boundary (n := n) (k := ∞) M;
        C^∞⟮𝓡 n, (𝓡∂ (n + 1)).boundary M; 𝓘(ℝ), ℝ⟯),
      (∀ x, 0 < δ x) ∧ ∀ (x : (𝓡∂ (n + 1)).boundary M) (t : EuclideanHalfSpace 1),
        t.val 0 ≤ δ x → ((x : M), t.val 0) ∈ W ∧ IsLocalDiffeomorphAt ((𝓡 n).prod (𝓡∂ 1))
          (𝓡∂ (n + 1)) ∞
          (fun p : (𝓡∂ (n + 1)).boundary M × EuclideanHalfSpace 1 ↦ Φ p.1 (p.2.val 0))
          (x, t) := by
  let := isManifold_boundary (n := n) (k := ∞) M
  let F : (𝓡∂ (n + 1)).boundary M × EuclideanHalfSpace 1 → M := fun p ↦ Φ p.1 (p.2.val 0)
  let U : Set ((𝓡∂ (n + 1)).boundary M × ℝ) := {p | ((p.1 : M), p.2) ∈ W ∧
    IsLocalDiffeomorphAt ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n + 1)) ∞ F (p.1, normalRay p.2)}
  have hW' : Continuous (Prod.map (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) (id : ℝ → ℝ)) :=
    continuous_subtypeVal.prodMap continuous_id
  have hRay : Continuous (Prod.map (id : (𝓡∂ (n + 1)).boundary M → _) normalRay) :=
    continuous_id.prodMap continuous_normalRay
  have hU (x : (𝓡∂ (n + 1)).boundary M) : U ∈ 𝓝 (x, 0) := by
    have hloc : IsLocalDiffeomorphAt ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n + 1)) ∞ F
        (x, normalRay 0) := by
      simpa only [normalRay_zero] using hΦ₀ x
    have hWₓ := hW'.continuousAt (x := (x, 0)) |>.preimage_mem_nhds (hW x)
    have hΦₓ := hRay.continuousAt (x := (x, 0)) |>.preimage_mem_nhds
      (t := {q | IsLocalDiffeomorphAt ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n + 1)) ∞ F q}) hloc.eventually
    exact inter_mem hWₓ hΦₓ
  obtain ⟨δ, hδ, -, hδU⟩ := exists_contMDiffMap_depth_boundary hU
  refine ⟨δ, hδ, fun x t ht ↦ ?_⟩
  have hmem := hδU x (t.val 0) ⟨t.property, ht⟩
  exact ⟨hmem.1, by simpa only [normalRay_normalCoord] using hmem.2⟩

end

section

variable {k m : ℕ} {S W : Type*} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace (k + 1)) S] [IsManifold (𝓡∂ (k + 1)) ∞ S]
  [T2Space S] [CompactSpace S]
  [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (m + 1)) W]
  [IsManifold (𝓡∂ (m + 1)) ∞ W] [T2Space W] [SigmaCompactSpace W] {e : S → W}

/-- **Compatible collars of a neat submanifold.** For a smooth embedding of a compact manifold
with boundary carrying boundary points exactly to boundary points, there are smooth collars of
the source and of the target such that the embedding carries the source collar into the target
collar, fibre by fibre. -/
theorem exists_smoothCollar_comp_eq
    (he : IsSmoothEmbedding (𝓡∂ (k + 1)) (𝓡∂ (m + 1)) ∞ e)
    (hb : ∀ x, e x ∈ (𝓡∂ (m + 1)).boundary W ↔ x ∈ (𝓡∂ (k + 1)).boundary S) :
    ∃ (cs : SmoothCollar k ∞ S) (cw : SmoothCollar m ∞ W),
      ∀ (x : (𝓡∂ (k + 1)).boundary S) (t : normalIioOpens 1),
        e (cs (x, t)) = cw (⟨e x, (hb x).2 x.property⟩, t) := by
  let := isManifold_boundary (n := k) (k := ∞) S
  let := isManifold_boundary (n := m) (k := ∞) W
  obtain ⟨v, hv, hvin, hvtan⟩ := exists_inward_field_tangent he hb
  obtain ⟨u, hu, hue, huin⟩ := exists_pullback_inward_field he hb hv hvin hvtan
  -- The inward flow of the boundary of `W`, with a smooth time bound.
  obtain ⟨Wd, hWd, hWd₀, Φ, -, hΦ⟩ := exists_contMDiffOn_boundaryFlow v hv hvin
  have hWnhds (x : (𝓡∂ (m + 1)).boundary W) := hWd.mem_nhds (hWd₀ x x.property)
  have hΦ₀ (x : (𝓡∂ (m + 1)).boundary W) := isLocalDiffeomorphAt_flowOut_boundary v hv
    (hvin x x.property) (hWnhds x) (Φ := Φ)
    (fun y _ t hyt ht ↦ ⟨(hΦ y t hyt ht).2.1, (hΦ y t hyt ht).2.2.1⟩)
  obtain ⟨δ, hδ, hdepth⟩ := exists_flowOut_depth hWnhds hΦ₀
  -- The boundary restriction of `e` and the induced time bound on the boundary of `S`.
  let eB : (𝓡∂ (k + 1)).boundary S → (𝓡∂ (m + 1)).boundary W :=
    fun x ↦ ⟨e x, (hb x).2 x.property⟩
  have heB : ContMDiff (𝓡 k) (𝓡 m) ∞ eB :=
    contMDiff_iff_comp_subtypeVal_boundary.2 he.contMDiff.comp_subtypeVal_boundary
  let δS : C^∞⟮𝓡 k, (𝓡∂ (k + 1)).boundary S; 𝓘(ℝ), ℝ⟯ := ⟨δ ∘ eB, δ.contMDiff.comp heB⟩
  have hδS : ∀ x, 0 < δS x := fun x ↦ hδ (eB x)
  -- The collar of `W`.
  let sW := prodScaleDiffeomorph δ δ.contMDiff hδ
  let ιW : (𝓡∂ (m + 1)).boundary W × normalIioOpens 1 →
      (𝓡∂ (m + 1)).boundary W × EuclideanHalfSpace 1 := Prod.map id Subtype.val
  let FW : (𝓡∂ (m + 1)).boundary W × EuclideanHalfSpace 1 → W := fun p ↦ Φ p.1 (p.2.val 0)
  have htimeW (p : (𝓡∂ (m + 1)).boundary W × normalIioOpens 1) :
      (sW (ιW p)).2.val 0 = δ p.1 * p.2.val.val 0 :=
    prodScaleDiffeomorph_normalCoord δ δ.contMDiff hδ (ιW p)
  have hfstW (p : (𝓡∂ (m + 1)).boundary W × normalIioOpens 1) : (sW (ιW p)).1 = p.1 := by
    simp [sW, ιW, prodScaleDiffeomorph_apply]
  have hlt (r : ℝ) (t : normalIioOpens 1) (hr : 0 < r) : r * t.val.val 0 ≤ r :=
    (mul_lt_of_lt_one_right hr (mem_normalIioOpens.1 t.property)).le
  have hgoodW (p : (𝓡∂ (m + 1)).boundary W × normalIioOpens 1) :=
    hdepth (sW (ιW p)).1 (sW (ιW p)).2 (by rw [htimeW, hfstW]; exact hlt _ _ (hδ p.1))
  have hιW : IsLocalDiffeomorph ((𝓡 m).prod (𝓡∂ 1)) ((𝓡 m).prod (𝓡∂ 1)) ∞ ιW :=
    (Diffeomorph.refl (𝓡 m) _ ∞).isLocalDiffeomorph.prodMap isLocalDiffeomorph_subtype_val
  have hΦinj := injOn_flowOut_boundary (v := v) (fun x ↦ (hv x).of_le (by simp))
    (fun x _ t hxt ht ↦ hΦ x t hxt ht)
  let cw : SmoothCollar m ∞ W :=
    ⟨FW ∘ sW ∘ ιW, fun p ↦ ((hιW p).comp _ _ (sW.isLocalDiffeomorph _)).comp _ _ (hgoodW p).2,
      by
        intro p q hpq
        have hmem (r : (𝓡∂ (m + 1)).boundary W × normalIioOpens 1) :
            (((sW (ιW r)).1 : W), (sW (ιW r)).2.val 0) ∈
              Wd ∩ (𝓡∂ (m + 1)).boundary W ×ˢ Ici 0 :=
          ⟨(hgoodW r).1, (sW (ιW r)).1.property, (sW (ιW r)).2.property⟩
        have h := hΦinj (hmem p) (hmem q) hpq
        have heq : sW (ιW p) = sW (ιW q) := Prod.ext (Subtype.ext (congrArg Prod.fst h)) (by
          simpa only [normalRay_normalCoord] using congrArg (fun z : W × ℝ ↦ normalRay z.2) h)
        exact (injective_id.prodMap Subtype.val_injective) (sW.injective heq),
      by
        intro x
        have hz := hWd₀ x x.property
        simpa [FW, ιW, sW, prodScaleDiffeomorph_apply] using (hΦ x 0 hz le_rfl).2.1⟩
  have hcw (p : (𝓡∂ (m + 1)).boundary W × normalIioOpens 1) :
      cw p = Φ p.1 (δ p.1 * p.2.val.val 0) := by
    change FW (sW (ιW p)) = _
    simp only [FW]
    rw [htimeW, hfstW]
  -- The collar of `S`.
  let sS := prodScaleDiffeomorph δS δS.contMDiff hδS
  let ιS : (𝓡∂ (k + 1)).boundary S × normalIioOpens 1 →
      (𝓡∂ (k + 1)).boundary S × EuclideanHalfSpace 1 := Prod.map id Subtype.val
  let FS : (𝓡∂ (k + 1)).boundary S × EuclideanHalfSpace 1 → S :=
    fun p ↦ forwardIntegralCurve u p.1 (p.2.val 0)
  have htimeS (p : (𝓡∂ (k + 1)).boundary S × normalIioOpens 1) :
      (sS (ιS p)).2.val 0 = δS p.1 * p.2.val.val 0 :=
    prodScaleDiffeomorph_normalCoord δS δS.contMDiff hδS (ιS p)
  have hfstS (p : (𝓡∂ (k + 1)).boundary S × normalIioOpens 1) : (sS (ιS p)).1 = p.1 := by
    simp [sS, ιS, prodScaleDiffeomorph_apply]
  have hιS : IsLocalDiffeomorph ((𝓡 k).prod (𝓡∂ 1)) ((𝓡 k).prod (𝓡∂ 1)) ∞ ιS :=
    (Diffeomorph.refl (𝓡 k) _ ∞).isLocalDiffeomorph.prodMap isLocalDiffeomorph_subtype_val
  have hSinj := injOn_forwardIntegralCurve_of_isOutwardPointing_neg hu huin
  let cs : SmoothCollar k ∞ S :=
    ⟨FS ∘ sS ∘ ιS, fun p ↦ ((hιS p).comp _ _ (sS.isLocalDiffeomorph _)).comp _ _
        (isLocalDiffeomorphAt_forwardFlowOut hu huin _),
      by
        intro p q hpq
        have hmem (r : (𝓡∂ (k + 1)).boundary S × normalIioOpens 1) :
            (((sS (ιS r)).1 : S), (sS (ιS r)).2.val 0) ∈
              (𝓡∂ (k + 1)).boundary S ×ˢ Ici 0 :=
          ⟨(sS (ιS r)).1.property, (sS (ιS r)).2.property⟩
        have h := hSinj (hmem p) (hmem q) hpq
        have heq : sS (ιS p) = sS (ιS q) := Prod.ext (Subtype.ext (congrArg Prod.fst h)) (by
          simpa only [normalRay_normalCoord] using congrArg (fun z : S × ℝ ↦ normalRay z.2) h)
        exact (injective_id.prodMap Subtype.val_injective) (sS.injective heq),
      by
        intro x
        simp [FS, ιS, sS, prodScaleDiffeomorph_apply, forwardIntegralCurve_zero]⟩
  have hcs (p : (𝓡∂ (k + 1)).boundary S × normalIioOpens 1) :
      cs p = forwardIntegralCurve u p.1 (δS p.1 * p.2.val.val 0) := by
    change FS (sS (ιS p)) = _
    simp only [FS]
    rw [htimeS, hfstS]
  refine ⟨cs, cw, fun x t ↦ ?_⟩
  rw [hcs, hcw]
  -- The image of an integral curve of `u` is an integral curve of `v`.
  set s := δ (eB x) * t.val.val 0
  have hs : 0 ≤ s := mul_nonneg (hδ _).le t.val.property
  have hsW : ((eB x : W), s) ∈ Wd := by
    have := (hdepth (eB x) (normalRay s) (by
      rw [normalRay_coe_apply_of_nonneg hs]; exact hlt _ _ (hδ _))).1
    rwa [normalRay_coe_apply_of_nonneg hs] at this
  obtain ⟨-, hΦ0, hΦc, -⟩ := hΦ _ s hsW hs
  have hγ : IsMIntegralCurveOn (e ∘ forwardIntegralCurve u x) v (Icc 0 s) :=
    ((isMIntegralCurveOn_forwardIntegralCurve_of_isOutwardPointing_neg hu huin x).mono
      Icc_subset_Ici_self).map_of_mfderiv_eq
      (fun _ _ ↦ he.contMDiff.mdifferentiableAt (by simp)) (fun _ _ ↦ hue _)
  have heq := hγ.eqOn_of_isPreconnected hΦc isPreconnected_Icc (left_mem_Icc.2 hs)
    (fun _ _ ↦ (hv _).of_le (by simp)) (by simp [forwardIntegralCurve_zero, hΦ0, eB])
  exact heq (right_mem_Icc.2 hs)

end

end ExoticS4
