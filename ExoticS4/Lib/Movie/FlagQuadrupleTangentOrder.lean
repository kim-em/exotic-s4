module

public import ExoticS4.Lib.Movie.FlagQuadrupleTangentModel

/-!
# The two MM10 event orders throughout the physical supported deformation

F lines 587–601. Identify the derivative of each genuine implicit event track
with the unit-outer-time direction of its three tangent sheets. Compactness
of the deformation interval makes the side ordering uniform in its parameter.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.FlagFamily.QuadrupleGraphPatch

open Set Filter Function
open ExceptionalQuadruple ExceptionalQuadruple.Tangent ExceptionalGraphDeformation
open scoped ContDiff Manifold Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M] {A : FlagFamily M} {q : A.multiple 4} {c : ℝ}

omit [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M] in
private theorem track_slope (P : QuadrupleGraphPatch A q c) (F : Space ≃ₗ[ℝ] Rows)
    (hF : ∀ v, F v = P.tangentRows v) (hr : Ranked F outerRef heightRef) (i : Fin 4)
    (χ : Base → ℝ) (g : ℝ → Plane) (hg : g 0 = 0)
    (htrack : ∀ᶠ z : Base in 𝓝 0, tripleDifference i (supported χ P.graph 1 z) = 0 ↔
      z.2 = rescale g 0 z.1)
    (hend : ∀ᶠ z : Base in 𝓝 0, supported χ P.graph 1 z = P.graph 0 + fderiv ℝ P.graph 0 z) :
    (fderiv ℝ g 0 1).1 = slope F outerRef heightRef i := by
  let v : Space := (column F outerRef i)⁻¹ • F.symm (Pi.single i 1)
  have hv : v.1.1 = 1 := by
    change outerRef ((column F outerRef i)⁻¹ • _) = _
    rw [map_smul]
    exact inv_mul_cancel₀ (hr.outer_ne i)
  have ht : v.1.2 = slope F outerRef heightRef i := by
    change heightRef ((column F outerRef i)⁻¹ • _) = _
    simp [column, Tangent.slope, div_eq_inv_mul]
  have hrow (j : Fin 3) : v.2.2 = P.lateral (i.succAbove j) v := by
    apply sub_eq_zero.mp
    change P.tangentRows v (i.succAbove j) = 0
    rw [← hF]
    simp [v, Fin.succAbove_ne]
  let e : Plane := (v.1.2, v.2.1)
  have hb : base v = ((1, e) : Base) := Prod.ext hv rfl
  have htangent (s : ℝ) : tripleDifference i (P.graph 0 + fderiv ℝ P.graph 0 (s, s • e)) = 0 := by
    apply (tripleDifference_eq_zero ..).mpr
    intro j
    have he : (s, s • e) = s • base v := by rw [hb]; simp
    rw [he, map_smul]
    change (P.graph 0 (i.succAbove j)).1 + s * P.lateral (i.succAbove j) v =
      (P.graph 0 (i.succAbove 0)).1 + s * P.lateral (i.succAbove 0) v
    rw [← hrow j, ← hrow 0, P.lateral_center (i.succAbove j), P.lateral_center (i.succAbove 0)]
  have hlim : Tendsto (fun s : ℝ => (s, s • e)) (𝓝 0) (𝓝 (0 : Base)) := by
    change Tendsto _ _ (𝓝 ((0, 0) : Base))
    simpa using (continuous_id.prodMk
      (continuous_id.smul (continuous_const (y := e)))).tendsto (0 : ℝ)
  have near : ∀ᶠ s : ℝ in 𝓝 0, s • e = s • fderiv ℝ g 0 1 := by
    filter_upwards [hlim.eventually htrack, hlim.eventually hend] with s he h₁
    have hline := he.mp (h₁ ▸ htangent s)
    simpa only [rescale_zero, hg, zero_add] using
      hline.trans (by simp [hg])
  obtain ⟨s, he, hs⟩ := ((near.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  exact (congrArg Prod.fst (smul_right_injective Plane (ne_of_gt hs) he).symm).trans ht

/-- A single supported deformation and actual triple tracks in a common germ.
All four measured slopes are distinct. At every positive small outer time their
order is the physical height order, and at negative times it reverses, uniformly
up to and including the affine endpoint (F lines 596–601). -/
theorem exists_supported_ordered_tracks (P : QuadrupleGraphPatch A q c) (h : FlagGeneric A)
    (hs : q.val.1 ∈ Icc (0 : ℝ) 1) (hq : ∀ i, q.val.2 i ∈ A.core)
    (F : Space ≃ₗ[ℝ] Rows) (hF : ∀ v, F v = P.tangentRows v)
    {U : Set Base} (hU : IsOpen U) (hU0 : 0 ∈ U) :
    ∃ (χ : Base → ℝ) (g : Fin 4 → ℝ → Plane), ContDiff ℝ ∞ χ ∧ IsCompact (tsupport χ) ∧
      tsupport χ ⊆ U ∧ (∀ z ∉ tsupport χ, ∀ u, supported χ P.graph u z = P.graph z) ∧
      (∀ i, ContDiff ℝ 2 (g i) ∧ g i 0 = 0) ∧ Injective (slope F outerRef heightRef) ∧
      (∀ᶠ z : Base in 𝓝 0, ∀ u ∈ Icc (0 : ℝ) 1, ∀ i : Fin 4,
        tripleDifference i (supported χ P.graph u z) = 0 ↔ z.2 = rescale (g i) (1 - u) z.1) ∧
      (∀ᶠ s : ℝ in 𝓝 0, ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j : Fin 4,
        slope F outerRef heightRef i < slope F outerRef heightRef j →
        (0 < s → (rescale (g i) (1 - u) s).1 < (rescale (g j) (1 - u) s).1) ∧
        (s < 0 → (rescale (g j) (1 - u) s).1 < (rescale (g i) (1 - u) s).1)) := by
  have hr := P.ranked_tangent_rows h hs hq F hF
  choose B hB using P.triple_invertible h hs hq
  have hz (i : Fin 4) : tripleDifference i (P.graph 0) = 0 :=
    (tripleDifference_eq_zero ..).mpr fun j => (P.lateral_center _).trans (P.lateral_center _).symm
  obtain ⟨χ, g, hc, hK, hKU, hg, hout, he, hend⟩ := exists_supported_event_tracks P.smooth
    tripleDifference hz B (fun i => (hB i).symm) hU hU0
  have hsl (i : Fin 4) := P.track_slope F hF hr i χ (g i) (hg i).2
    (he.mono fun z h => by simpa using h 1 (by simp) i) hend
  refine ⟨χ, g, hc, hK, hKU, hout, hg, hr.distinct, he, ?_⟩
  have pair (i j : Fin 4) : ∀ᶠ s : ℝ in 𝓝 0, ∀ u ∈ Icc (0 : ℝ) 1,
      slope F outerRef heightRef i < slope F outerRef heightRef j →
      (0 < s → (rescale (g i) (1 - u) s).1 < (rescale (g j) (1 - u) s).1) ∧
      (s < 0 → (rescale (g j) (1 - u) s).1 < (rescale (g i) (1 - u) s).1) := by
    by_cases hij : slope F outerRef heightRef i < slope F outerRef heightRef j
    · have hh := eventually_height_order (hg i).1 (hg j).1 ((hg i).2.trans (hg j).2.symm)
        (ContinuousLinearMap.fst ℝ ℝ ℝ) (show (fderiv ℝ (g i) 0 1).1 < (fderiv ℝ (g j) 0 1).1 by
          rwa [hsl, hsl])
      exact hh.mono fun s hs u hu _ => hs (1 - u) ⟨sub_nonneg.mpr hu.2, sub_le_self _ hu.1⟩
    · exact .of_forall fun _ _ _ hf => (hij hf).elim
  filter_upwards [Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (pair i))] with s hs
  exact fun u hu i j => hs i j u hu

end ExoticS4.Movie.FlagFamily.QuadrupleGraphPatch
