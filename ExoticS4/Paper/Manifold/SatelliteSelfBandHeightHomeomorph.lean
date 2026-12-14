import ExoticS4.Paper.Manifold.SatelliteIntrinsicRadialRescaledSelfBandsLocal

/-!
# Relative height reparametrization of the standard self bands

Given one height homeomorphism fixing both endpoints of each closed self
band, the two maps extend in the cuff coordinates and fix the complement
of the bands in the marked genus-two surface. The treatment uses the annuli
of the handle-bar marking and the two strand annuli of the knot bar
(X, lines 648–655, 856–860, 867–874).
-/

open TauCeti Set Topology Filter
open scoped Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants

open StandardMarking BarAtlas

private def bandInclusion (i : Fin 2) (q : Circle × UnitBandHeight) : MarkedSurface :=
  cuffInclusion i.castSucc (q.1, q.2.val)

/-- The closed band of standard heights from minus one to one around a
self cuff (X, lines 648–655, 856–860, 867–874). -/
def closedSelfBand (i : Fin 2) : Set MarkedSurface := range (bandInclusion i)

private theorem cuffIndex_eq {j k : Fin 3} {p q : Circle × ℝ}
    (h : cuffInclusion j p = cuffInclusion k q) : j = k :=
  congrArg Sigma.fst (OpenGlue.inl_injective h)

private theorem isClosed_closedSelfBand (i : Fin 2) : IsClosed (closedSelfBand i) := by
  apply IsCompact.isClosed
  exact isCompact_range ((isOpenEmbedding_cuffInclusion i.castSucc).continuous.comp
    (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)))

private def clip : ℝ → UnitBandHeight := projIcc (-1 : ℝ) 1 (by norm_num)

private def extendHeight (φ : UnitBandHeight ≃ₜ UnitBandHeight) (v : ℝ) : ℝ :=
  v + ((φ (clip v)).val - (clip v).val)

private theorem continuous_extendHeight (φ : UnitBandHeight ≃ₜ UnitBandHeight) :
    Continuous (extendHeight φ) := by
  have hc : Continuous clip := continuous_projIcc
  exact continuous_id.add
    ((continuous_subtypeVal.comp (φ.continuous.comp hc)).sub (continuous_subtypeVal.comp hc))

private theorem extendHeight_inside (φ : UnitBandHeight ≃ₜ UnitBandHeight) (v : UnitBandHeight) :
    extendHeight φ v.val = (φ v).val := by
  unfold extendHeight clip
  rw [projIcc_of_mem _ v.property]
  ring

private theorem extendHeight_outside (φ : UnitBandHeight ≃ₜ UnitBandHeight)
    (hφ : ∀ v : UnitBandHeight, v.val = -1 ∨ v.val = 1 → φ v = v)
    {v : ℝ} (hv : v ∉ Icc (-1) 1) : extendHeight φ v = v := by
  have he : (clip v).val = -1 ∨ (clip v).val = 1 := by
    by_cases h : v < -1
    · exact Or.inl (by rw [clip, projIcc_of_le_left _ h.le])
    · have h' : 1 < v := lt_of_not_ge (fun h' ↦ hv ⟨le_of_not_gt h, h'⟩)
      exact Or.inr (by rw [clip, projIcc_of_right_le _ h'.le])
  rw [extendHeight, hφ (clip v) he, sub_self, add_zero]

private def singleHeightMap (i : Fin 2) (φ : UnitBandHeight ≃ₜ UnitBandHeight)
    (x : MarkedSurface) : MarkedSurface := by
  classical
  exact if x ∈ range (cuffInclusion i.castSucc) then
      let q := (markedCuffCollar i.castSucc).symm x
      cuffInclusion i.castSucc (q.1, extendHeight φ q.2)
    else x

private theorem singleHeightMap_cuff (i : Fin 2) (φ : UnitBandHeight ≃ₜ UnitBandHeight)
    (q : Circle × ℝ) :
    singleHeightMap i φ (cuffInclusion i.castSucc q) =
      cuffInclusion i.castSucc (q.1, extendHeight φ q.2) := by
  have hs : q ∈ (markedCuffCollar i.castSucc).source := by
    rw [markedCuffCollar, IsOpenEmbedding.toOpenPartialHomeomorph_source]
    exact mem_univ _
  have he : (markedCuffCollar i.castSucc).symm (cuffInclusion i.castSucc q) = q :=
    (markedCuffCollar i.castSucc).left_inv hs
  rw [singleHeightMap, ite_eq_left (mem_range_self q), he]

private theorem singleHeightMap_inside (i : Fin 2) (φ : UnitBandHeight ≃ₜ UnitBandHeight)
    (q : Circle × UnitBandHeight) :
    singleHeightMap i φ (bandInclusion i q) = bandInclusion i (q.1, φ q.2) := by
  rw [bandInclusion, singleHeightMap_cuff, extendHeight_inside]
  rfl

private theorem singleHeightMap_outside (i : Fin 2) (φ : UnitBandHeight ≃ₜ UnitBandHeight)
    (hφ : ∀ v : UnitBandHeight, v.val = -1 ∨ v.val = 1 → φ v = v)
    {x : MarkedSurface} (hx : x ∉ closedSelfBand i) : singleHeightMap i φ x = x := by
  by_cases h : x ∈ range (cuffInclusion i.castSucc)
  · obtain ⟨q, rfl⟩ := h
    have hq : q.2 ∉ Icc (-1 : ℝ) 1 :=
      fun hq ↦ hx ⟨(q.1, ⟨q.2, hq⟩), rfl⟩
    rw [singleHeightMap_cuff, extendHeight_outside φ hφ hq]
  · exact ite_eq_right h

private theorem singleHeightMap_continuous (i : Fin 2) (φ : UnitBandHeight ≃ₜ UnitBandHeight)
    (hφ : ∀ v : UnitBandHeight, v.val = -1 ∨ v.val = 1 → φ v = v) :
    Continuous (singleHeightMap i φ) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x ∈ closedSelfBand i
  · obtain ⟨q, rfl⟩ := hx
    apply (isOpenEmbedding_cuffInclusion i.castSucc).continuousAt_iff.mp
    have hc : Continuous (fun t : Circle × ℝ ↦
        cuffInclusion i.castSucc (t.1, extendHeight φ t.2)) :=
      (isOpenEmbedding_cuffInclusion i.castSucc).continuous.comp
        (continuous_fst.prodMk ((continuous_extendHeight φ).comp continuous_snd))
    exact hc.continuousAt.congr (Filter.Eventually.of_forall fun t ↦
      (singleHeightMap_cuff i φ t).symm)
  · have hnear : ∀ᶠ y in 𝓝 x, y ∉ closedSelfBand i :=
      (isClosed_closedSelfBand i).isOpen_compl.mem_nhds hx
    exact continuousAt_id.congr
      (hnear.mono fun _ hy ↦ (singleHeightMap_outside i φ hφ hy).symm)

private theorem inverse_height_endpoints (φ : UnitBandHeight ≃ₜ UnitBandHeight)
    (hφ : ∀ v : UnitBandHeight, v.val = -1 ∨ v.val = 1 → φ v = v)
    (v : UnitBandHeight) (hv : v.val = -1 ∨ v.val = 1) : φ.symm v = v :=
  φ.symm_apply_eq.mpr (hφ v hv).symm

private theorem singleHeightMap_leftInverse (i : Fin 2) (φ : UnitBandHeight ≃ₜ UnitBandHeight)
    (hφ : ∀ v : UnitBandHeight, v.val = -1 ∨ v.val = 1 → φ v = v) :
    Function.LeftInverse (singleHeightMap i φ.symm) (singleHeightMap i φ) := by
  intro x
  by_cases hx : x ∈ closedSelfBand i
  · obtain ⟨q, rfl⟩ := hx
    rw [singleHeightMap_inside, singleHeightMap_inside, φ.symm_apply_apply]
  · rw [singleHeightMap_outside i φ hφ hx,
      singleHeightMap_outside i φ.symm (inverse_height_endpoints φ hφ) hx]

private def singleHeightHomeomorph (i : Fin 2) (φ : UnitBandHeight ≃ₜ UnitBandHeight)
    (hφ : ∀ v : UnitBandHeight, v.val = -1 ∨ v.val = 1 → φ v = v) :
    MarkedSurface ≃ₜ MarkedSurface where
  toEquiv := ⟨singleHeightMap i φ, singleHeightMap i φ.symm,
    singleHeightMap_leftInverse i φ hφ, singleHeightMap_leftInverse i φ.symm
      (inverse_height_endpoints φ hφ)⟩
  continuous_toFun := singleHeightMap_continuous i φ hφ
  continuous_invFun := singleHeightMap_continuous i φ.symm (inverse_height_endpoints φ hφ)

/-- Given one interval homeomorphism on each self band, each fixing the two
endpoints, extend them to a homeomorphism of the marked surface
(X, lines 648–655, 856–860, 867–874). -/
def selfBandHeightHomeomorph (φ : Fin 2 → UnitBandHeight ≃ₜ UnitBandHeight)
    (hφ : ∀ (i : Fin 2) (v : UnitBandHeight), v.val = -1 ∨ v.val = 1 → φ i v = v) :
    MarkedSurface ≃ₜ MarkedSurface :=
  (singleHeightHomeomorph 0 (φ 0) (hφ 0)).trans
    (singleHeightHomeomorph 1 (φ 1) (hφ 1))

private theorem cuffPoint_off_band {i : Fin 2} {j : Fin 3} (h : j ≠ i.castSucc)
    (p : Circle × ℝ) : cuffInclusion j p ∉ closedSelfBand i := by
  rintro ⟨q, he⟩
  exact h (cuffIndex_eq he.symm)

private theorem selfBandHeightHomeomorph_cylinder (φ : Fin 2 → UnitBandHeight ≃ₜ UnitBandHeight)
    (hφ : ∀ (i : Fin 2) (v : UnitBandHeight), v.val = -1 ∨ v.val = 1 → φ i v = v)
    (i : Fin 2) (w : Circle) (v : ℝ) :
    selfBandHeightHomeomorph φ hφ (cuffInclusion i.castSucc (w, v)) =
      cuffInclusion i.castSucc (w, extendHeight (φ i) v) := by
  change singleHeightMap 1 (φ 1) (singleHeightMap 0 (φ 0) (cuffInclusion i.castSucc (w, v))) = _
  fin_cases i
  · let j := (0 : Fin 2).castSucc
    change singleHeightMap 1 (φ 1) (singleHeightMap 0 (φ 0) (cuffInclusion j (w, v))) =
      cuffInclusion j (w, extendHeight (φ 0) v)
    rw [singleHeightMap_cuff 0 (φ 0) (w, v)]
    exact singleHeightMap_outside 1 (φ 1) (hφ 1)
      (cuffPoint_off_band (i := 1) (j := j) (by decide) _)
  · let j := (1 : Fin 2).castSucc
    change singleHeightMap 1 (φ 1) (singleHeightMap 0 (φ 0) (cuffInclusion j (w, v))) =
      cuffInclusion j (w, extendHeight (φ 1) v)
    rw [singleHeightMap_outside 0 (φ 0) (hφ 0)
      (cuffPoint_off_band (i := 0) (j := j) (by decide) _)]
    exact singleHeightMap_cuff 1 (φ 1) (w, v)

/-- Given the two endpoint-fixing interval homeomorphisms, their extension
preserves the angle and changes the height by the given map on each self band
(X, lines 648–655, 856–860, 867–874). -/
theorem selfBandHeightHomeomorph_apply (φ : Fin 2 → UnitBandHeight ≃ₜ UnitBandHeight)
    (hφ : ∀ (i : Fin 2) (v : UnitBandHeight), v.val = -1 ∨ v.val = 1 → φ i v = v)
    (i : Fin 2) (w : Circle) (v : UnitBandHeight) :
    selfBandHeightHomeomorph φ hφ (cuffInclusion i.castSucc (w, v.val)) =
      cuffInclusion i.castSucc (w, (φ i v).val) := by
  rw [selfBandHeightHomeomorph_cylinder, extendHeight_inside]

/-- Given endpoint-fixing interval homeomorphisms, with the selected one equal
to the identity near a prescribed band height, the surface homeomorphism is
the identity near each point of the circle at that height
(X, lines 648–655, 856–860, 867–874). -/
theorem selfBandHeightHomeomorph_eventuallyEq_id
    (φ : Fin 2 → UnitBandHeight ≃ₜ UnitBandHeight)
    (hφ : ∀ (i : Fin 2) (v : UnitBandHeight), v.val = -1 ∨ v.val = 1 → φ i v = v)
    (i : Fin 2) (w : Circle) (v : UnitBandHeight) (hv : (φ i : UnitBandHeight → UnitBandHeight)
      =ᶠ[𝓝 v] id) :
    (selfBandHeightHomeomorph φ hφ : MarkedSurface → MarkedSurface)
      =ᶠ[𝓝 (cuffInclusion i.castSucc (w, v.val))] id := by
  rw [Filter.EventuallyEq, ← (isOpenEmbedding_cuffInclusion i.castSucc).map_nhds_eq,
    Filter.eventually_map]
  have hc : ContinuousAt (fun q : Circle × ℝ ↦ clip q.2) (w, v.val) :=
    ((show Continuous clip from continuous_projIcc).comp continuous_snd).continuousAt
  have he : clip v.val = v := projIcc_of_mem _ v.property
  change Tendsto _ _ (𝓝 (clip v.val)) at hc
  rw [he] at hc
  filter_upwards [hc.eventually hv] with q hq
  change selfBandHeightHomeomorph φ hφ (cuffInclusion i.castSucc q) = cuffInclusion i.castSucc q
  rw [show q = (q.1, q.2) from rfl, selfBandHeightHomeomorph_cylinder, extendHeight]
  change φ i (clip q.2) = clip q.2 at hq
  rw [hq, sub_self, add_zero]

/-- Given endpoint-fixing interval homeomorphisms and a point outside both
closed self bands, the extension fixes that point
(X, lines 648–655, 856–860, 867–874). -/
theorem selfBandHeightHomeomorph_of_not_mem (φ : Fin 2 → UnitBandHeight ≃ₜ UnitBandHeight)
    (hφ : ∀ (i : Fin 2) (v : UnitBandHeight), v.val = -1 ∨ v.val = 1 → φ i v = v)
    {x : MarkedSurface} (hx : ∀ i, x ∉ closedSelfBand i) : selfBandHeightHomeomorph φ hφ x = x := by
  change singleHeightMap 1 (φ 1) (singleHeightMap 0 (φ 0) x) = x
  rw [singleHeightMap_outside 0 (φ 0) (hφ 0) (hx 0),
    singleHeightMap_outside 1 (φ 1) (hφ 1) (hx 1)]

/-- Given endpoint-fixing interval homeomorphisms on the two self bands,
their extension fixes the entire external cuff cylinder pointwise
(X, lines 648–655, 856–860, 867–874). -/
theorem selfBandHeightHomeomorph_external (φ : Fin 2 → UnitBandHeight ≃ₜ UnitBandHeight)
    (hφ : ∀ (i : Fin 2) (v : UnitBandHeight), v.val = -1 ∨ v.val = 1 → φ i v = v)
    (q : Circle × ℝ) :
    selfBandHeightHomeomorph φ hφ (cuffInclusion 2 q) = cuffInclusion 2 q :=
  selfBandHeightHomeomorph_of_not_mem φ hφ fun i ↦
    cuffPoint_off_band (Fin.castSucc_ne_last i).symm q

/-- Given two interval homeomorphisms fixing the endpoints and zero signed
height, their extension fixes all three marked cuff parametrizations
(X, lines 648–655, 856–860, 867–874). -/
theorem selfBandHeightHomeomorph_markedCuff (φ : Fin 2 → UnitBandHeight ≃ₜ UnitBandHeight)
    (hφ : ∀ (i : Fin 2) (v : UnitBandHeight), v.val = -1 ∨ v.val = 1 → φ i v = v)
    (hzero : ∀ i, (φ i ⟨0, by norm_num⟩).val = 0) (j : Fin 3) (w : Circle) :
    selfBandHeightHomeomorph φ hφ (markedCuff j w) = markedCuff j w := by
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · exact selfBandHeightHomeomorph_external φ hφ (w, 0)
  · change selfBandHeightHomeomorph φ hφ (cuffInclusion i.castSucc (w, 0)) = _
    rw [show (0 : ℝ) = (⟨0, by norm_num⟩ : UnitBandHeight).val from rfl,
      selfBandHeightHomeomorph_apply, hzero]
    rfl

/-- Given two height homeomorphisms onto the same range on each band,
compose the new height with the inverse of the original height
(X, lines 648–655, 856–860, 867–874). -/
def selfBandHeightChange {Y : Fin 2 → Type*} [∀ i, TopologicalSpace (Y i)]
    (oldHeight newHeight : ∀ i, UnitBandHeight ≃ₜ Y i) (i : Fin 2) :
    UnitBandHeight ≃ₜ UnitBandHeight :=
  (newHeight i).trans (oldHeight i).symm

/-- Given two height homeomorphisms onto the same range on each band,
the original height at the reparametrized argument is the new height
(X, lines 648–655, 856–860, 867–874). -/
theorem selfBandHeightChange_eq {Y : Fin 2 → Type*} [∀ i, TopologicalSpace (Y i)]
    (oldHeight newHeight : ∀ i, UnitBandHeight ≃ₜ Y i) (i : Fin 2) (v : UnitBandHeight) :
    oldHeight i (selfBandHeightChange oldHeight newHeight i v) = newHeight i v :=
  (oldHeight i).apply_symm_apply _

/-- Given two height homeomorphisms onto the same range and a parameter
where they agree, the signed reparametrization fixes that parameter
(X, lines 648–655, 856–860, 867–874). -/
theorem selfBandHeightChange_fix {Y : Fin 2 → Type*} [∀ i, TopologicalSpace (Y i)]
    (oldHeight newHeight : ∀ i, UnitBandHeight ≃ₜ Y i) {i : Fin 2} {v : UnitBandHeight}
    (hv : newHeight i v = oldHeight i v) : selfBandHeightChange oldHeight newHeight i v = v := by
  apply (oldHeight i).injective
  rwa [selfBandHeightChange_eq]

variable (p : ℕ) (hp : Odd p) (n : ℤ)

/-- The compact bar atlas used by its intrinsic boundary (X, lines 856–866). -/
local instance relativeSelfBandBarChart :
    ChartedSpace (EuclideanHalfSpace (2 + 1)) (Bar p hp) :=
  barChartedSpace p hp

/-- Given radii `0 < R b < 1 / 15`, a comparison satisfying
`RadialRescaledSelfBandFormula`, and endpoint-fixing height maps, the
precomposed comparison preserves the angular coordinate and evaluates
the original wall height at the new signed parameter
(X, lines 648–655, 856–860, 867–874). -/
theorem intrinsicRadialRescaledSelfBand_heightHomeomorph {R : Bool → ℝ}
    (hR : ∀ b, R b ∈ Ioo (0 : ℝ) (1 / 15))
    (H : MarkedSurface ≃ₜ (𝓡∂ 3).boundary (Bar p hp))
    (hH : RadialRescaledSelfBandFormula p hp n R hR H)
    (φ : Fin 2 → UnitBandHeight ≃ₜ UnitBandHeight)
    (hφ : ∀ (i : Fin 2) (v : UnitBandHeight), v.val = -1 ∨ v.val = 1 → φ i v = v)
    (i : Fin 2) (w : Circle) (v : UnitBandHeight) :
    let b := decide (i = 1)
    ((selfBandHeightHomeomorph φ hφ).trans H) (cuffInclusion i.castSucc (w, v.val)) =
      (selfBandDiffeomorph p hp n b (w⁻¹, standardSelfHeight (hR b) (φ i v))).val := by
  rw [Homeomorph.trans_apply, selfBandHeightHomeomorph_apply]
  exact hH i w (φ i v)

/-- Given radii `0 < R b < 1 / 15` and a comparison satisfying
`RadialRescaledSelfBandFormula`, supply two height homeomorphisms with common
range on each band that agree at the endpoints. Assume the original height,
composed with the map into the puncture wall heights, is the standard height.
Precomposition by the signed height change then replaces it by the new height
composed with the same map
(X, lines 648–655, 856–860, 867–874). -/
theorem intrinsicRadialRescaledSelfBand_heightChange {R : Bool → ℝ}
    (hR : ∀ b, R b ∈ Ioo (0 : ℝ) (1 / 15))
    (H : MarkedSurface ≃ₜ (𝓡∂ 3).boundary (Bar p hp))
    (hH : RadialRescaledSelfBandFormula p hp n R hR H)
    {Y : Fin 2 → Type*} [∀ i, TopologicalSpace (Y i)]
    (oldHeight newHeight : ∀ i, UnitBandHeight ≃ₜ Y i) (incl : ∀ i, Y i → selfHeights)
    (hOld : ∀ i v, incl i (oldHeight i v) = standardSelfHeight (hR (decide (i = 1))) v)
    (hends : ∀ (i : Fin 2) (v : UnitBandHeight), v.val = -1 ∨ v.val = 1 →
      newHeight i v = oldHeight i v)
    (i : Fin 2) (w : Circle) (v : UnitBandHeight) :
    let b := decide (i = 1)
    let φ := selfBandHeightChange oldHeight newHeight
    let T := selfBandHeightHomeomorph φ (fun i v hv ↦
      selfBandHeightChange_fix oldHeight newHeight (hends i v hv))
    (T.trans H) (cuffInclusion i.castSucc (w, v.val)) =
      (selfBandDiffeomorph p hp n b (w⁻¹, incl i (newHeight i v))).val := by
  dsimp only
  rw [intrinsicRadialRescaledSelfBand_heightHomeomorph p hp n hR H hH, ← hOld,
    selfBandHeightChange_eq]

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
