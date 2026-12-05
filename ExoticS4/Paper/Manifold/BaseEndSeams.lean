/-
Stationary base-end seams of the synthetic bundle.
-/
module

public import ExoticS4.Paper.Manifold.StationarySeams

/-!
# Stationary regions over individual base ends

X l.500–512 splits the fiber over B and C into stationary and rotating regions. Unlike the
fiber-hole collars, these regions need only be fixed over the chosen base end. We assemble
charts on any stationary open region of the product, across both slit bundle blocks, and
transport them to the corner-filled `OSpace`. No assertion about geometric Table 1 classes
is made by this chart construction.
-/

@[expose] public section

open Set Topology
open scoped Manifold ContDiff

namespace ExoticS4.KnotBar

noncomputable local instance : ChartedSpace (ℂ × ℂ) (OpenGlue fillGlue) :=
  inferInstanceAs (ChartedSpace (ℂ × ℂ) OSpace)

local instance : IsManifold 𝓘(ℝ, ℂ × ℂ) ∞ (OpenGlue fillGlue) :=
  inferInstanceAs (IsManifold 𝓘(ℝ, ℂ × ℂ) ∞ OSpace)

/-- Coordinates on a block restricted to an open fiber region. -/
noncomputable def stationaryRegionBlockChart (B : TopologicalSpace.Opens (ℂ × ℂ)) [Nonempty B]
    (U : TopologicalSpace.Opens (ℂ × ℂ)) : OpenPartialHomeomorph B (ℂ × ℂ) :=
  (B.openPartialHomeomorphSubtypeCoe inferInstance).restrOpen
    {p | (p : ℂ × ℂ) ∈ U} (U.isOpen.preimage continuous_subtypeVal)

@[simp]
theorem stationaryRegionBlockChart_apply (B : TopologicalSpace.Opens (ℂ × ℂ)) [Nonempty B]
    (U : TopologicalSpace.Opens (ℂ × ℂ)) (p : B) : stationaryRegionBlockChart B U p = p := rfl

@[simp]
theorem stationaryRegionBlockChart_source (B : TopologicalSpace.Opens (ℂ × ℂ)) [Nonempty B]
    (U : TopologicalSpace.Opens (ℂ × ℂ)) :
    (stationaryRegionBlockChart B U).source = {p : B | (p : ℂ × ℂ) ∈ U} := by
  simp [stationaryRegionBlockChart]

/-- The exact target of a block chart. -/
theorem stationaryRegionBlockChart_target (B : TopologicalSpace.Opens (ℂ × ℂ)) [Nonempty B]
    (U : TopologicalSpace.Opens (ℂ × ℂ)) :
    (stationaryRegionBlockChart B U).target = {p | p ∈ B ∧ p ∈ U} := by
  ext p
  simp [← OpenPartialHomeomorph.image_source_eq_target, stationaryRegionBlockChart_source, and_comm]

variable (U : TopologicalSpace.Opens (ℂ × ℂ))
  (hfix : ∀ w f, (f, w) ∈ U → pw (-1) w f = f)

include hfix in
/-- The two coordinate maps agree wherever the bundle blocks are glued. -/
theorem stationaryRegion_agree (x : blockA) (hx : x ∈ bundleGlue.source)
    (h1 : x ∈ (stationaryRegionBlockChart blockA U).source)
    (_h2 : bundleGlue x ∈ (stationaryRegionBlockChart blockB U).source) :
    stationaryRegionBlockChart blockA U x = stationaryRegionBlockChart blockB U (bundleGlue x) := by
  simp only [stationaryRegionBlockChart_apply, bundleGlue_apply hx,
    hfix _ _ (by simpa only [stationaryRegionBlockChart_source, mem_ofPred_eq] using h1)]

include hfix in
/-- Common coordinate values in the two blocks describe the same bundle point. -/
theorem stationaryRegion_inj (x : blockA) (hx : x ∈ (stationaryRegionBlockChart blockA U).source)
    (y : blockB) (_hy : y ∈ (stationaryRegionBlockChart blockB U).source)
    (h : stationaryRegionBlockChart blockA U x = stationaryRegionBlockChart blockB U y) :
    x ∈ bundleGlue.source ∧ bundleGlue x = y := by
  have hxy : (x : ℂ × ℂ) = y := h
  have hs : x ∈ bundleGlue.source :=
    ⟨x.property.1, mem_baseA_and_baseB.1
      ⟨x.property.2, by simpa only [← hxy] using y.property.2⟩⟩
  refine ⟨hs, Subtype.ext ?_⟩
  simpa only [bundleGlue_apply hs,
    hfix _ _ (by simpa only [stationaryRegionBlockChart_source, mem_ofPred_eq] using hx)] using hxy

/-- Product coordinates across both blocks on any stationary open region. -/
noncomputable def stationaryRegionChart : OpenPartialHomeomorph BundleSpace (ℂ × ℂ) :=
  OpenGlue.partialHomeomorph (e := bundleGlue) (stationaryRegionBlockChart blockA U)
    (stationaryRegionBlockChart blockB U) (stationaryRegion_agree U hfix)
    (stationaryRegion_inj U hfix)

/-- The exact target uses both base charts, so contains no artificial slit. -/
theorem stationaryRegionChart_target :
    (stationaryRegionChart U hfix).target =
      {p | p.1 ∉ punctures ∧ p ∈ U ∧ p.2 ≠ 0 ∧ p.2 ≠ 1} := by
  rw [stationaryRegionChart, OpenGlue.partialHomeomorph_target,
    stationaryRegionBlockChart_target, stationaryRegionBlockChart_target]
  ext p
  change ((p.1 ∉ punctures ∧ p.2 ∈ baseA) ∧ p ∈ U) ∨
    ((p.1 ∉ punctures ∧ p.2 ∈ baseB) ∧ p ∈ U) ↔
    p.1 ∉ punctures ∧ p ∈ U ∧ p.2 ≠ 0 ∧ p.2 ≠ 1
  have hb : (p.2 ∈ baseA ∨ p.2 ∈ baseB) ↔ (p.2 ≠ 0 ∧ p.2 ≠ 1) :=
    Set.ext_iff.mp baseA_union_baseB p.2
  tauto

/-- Block coordinates are smooth on the restricted source. -/
theorem contMDiffOn_stationaryRegionBlockChart (B : TopologicalSpace.Opens (ℂ × ℂ)) [Nonempty B]
    (U : TopologicalSpace.Opens (ℂ × ℂ)) :
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (stationaryRegionBlockChart B U)
      (stationaryRegionBlockChart B U).source :=
  contMDiff_subtypeVal.contMDiffOn

/-- Inverse block coordinates are smooth on the restricted target. -/
theorem contMDiffOn_stationaryRegionBlockChart_symm
    (B : TopologicalSpace.Opens (ℂ × ℂ)) [Nonempty B]
    (U : TopologicalSpace.Opens (ℂ × ℂ)) :
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (stationaryRegionBlockChart B U).symm
      (stationaryRegionBlockChart B U).target := fun _p hp ↦
  (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff _ _ _).1
    (contMDiffWithinAt_id.congr (fun _q hq ↦ (stationaryRegionBlockChart B U).right_inv hq)
      ((stationaryRegionBlockChart B U).right_inv hp))

/-- Stationary bundle charts are smooth in both directions. -/
theorem contMDiffOn_stationaryRegionChart :
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (stationaryRegionChart U hfix)
      (stationaryRegionChart U hfix).source :=
  OpenGlue.contMDiffOn_partialHomeomorph BundleSpace.contMDiffOn_bundleGlue
    BundleSpace.contMDiffOn_bundleGlue_symm _ _ _ _
    (contMDiffOn_stationaryRegionBlockChart _ _) (contMDiffOn_stationaryRegionBlockChart _ _)

/-- Inverse stationary bundle charts are smooth. -/
theorem contMDiffOn_stationaryRegionChart_symm :
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (stationaryRegionChart U hfix).symm
      (stationaryRegionChart U hfix).target :=
  OpenGlue.contMDiffOn_partialHomeomorph_symm BundleSpace.contMDiffOn_bundleGlue
    BundleSpace.contMDiffOn_bundleGlue_symm _ _ _ _
    (contMDiffOn_stationaryRegionBlockChart_symm _ _)
    (contMDiffOn_stationaryRegionBlockChart_symm _ _)

/-- The same product chart in the corner-filled manifold `O°`. -/
noncomputable def stationaryRegionOSpaceChart : OpenPartialHomeomorph OSpace (ℂ × ℂ) :=
  bundleOpenInclusion.symm.trans (stationaryRegionChart U hfix)

/-- Corner filling leaves the stationary coordinate range intact. -/
theorem stationaryRegionOSpaceChart_target :
    (stationaryRegionOSpaceChart U hfix).target = (stationaryRegionChart U hfix).target := by
  simp only [stationaryRegionOSpaceChart, OpenPartialHomeomorph.trans_target,
    OpenPartialHomeomorph.symm_target, bundleInclusion_source, preimage_univ, inter_univ]

/-- The product chart is smooth in `O°`. -/
theorem contMDiffOn_stationaryRegionOSpaceChart :
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (stationaryRegionOSpaceChart U hfix)
      (stationaryRegionOSpaceChart U hfix).source :=
  (contMDiffOn_stationaryRegionChart U hfix).comp' contMDiffOn_bundleInclusion_symm

/-- The inverse product chart is smooth in `O°`. -/
theorem contMDiffOn_stationaryRegionOSpaceChart_symm :
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (stationaryRegionOSpaceChart U hfix).symm
      (stationaryRegionOSpaceChart U hfix).target := by
  rw [stationaryRegionOSpaceChart_target]
  exact (OpenGlue.isLocalDiffeomorph_inl OSpace.contMDiffOn_fillGlue
    OSpace.contMDiffOn_fillGlue_symm).contMDiff.comp_contMDiffOn
      (contMDiffOn_stationaryRegionChart_symm U hfix)

/-- The punctured base disc about an end, with radius `1/4` (X l.500–512). -/
def baseEndAnnulus (c : ℂ) : TopologicalSpace.Opens ℂ :=
  ⟨{w | 0 < ‖w - c‖ ∧ ‖w - c‖ < 1 / 4},
    (isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))).inter
      (isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const)⟩

/-- Stationary part over B, outside the half-turn disc (X l.500–512).
The fiber puncture `y = 3` remains omitted by the bundle chart. -/
def seamFourRegion : TopologicalSpace.Opens (ℂ × ℂ) :=
  ⟨{p | 2 < ‖p.1‖ ∧ p.2 ∈ baseEndAnnulus 0},
    (isOpen_lt continuous_const (continuous_norm.comp continuous_fst)).inter
      ((baseEndAnnulus 0).isOpen.preimage continuous_snd)⟩

/-- Stationary part over C, outside the full-turn disc (X l.500–512).
The fiber puncture `p = -1` remains omitted by the bundle chart. -/
def seamFiveRegion : TopologicalSpace.Opens (ℂ × ℂ) :=
  ⟨{p | 2 < ‖p.1 - 2‖ ∧ p.2 ∈ baseEndAnnulus 1},
    (isOpen_lt continuous_const
      (continuous_norm.comp (continuous_fst.sub continuous_const))).inter
      ((baseEndAnnulus 1).isOpen.preimage continuous_snd)⟩

/-- The small B-end disc lies strictly to the left of the vertical slit. -/
theorem baseEndAnnulus_zero_re {w : ℂ} (hw : w ∈ baseEndAnnulus 0) : w.re < 1 / 2 := by
  linarith [Complex.re_le_norm w, show ‖w‖ < 1 / 4 from (by simpa [baseEndAnnulus] using hw.2)]

/-- The small C-end disc lies strictly to the right of the vertical slit. -/
theorem baseEndAnnulus_one_re {w : ℂ} (hw : w ∈ baseEndAnnulus 1) : 1 / 2 < w.re := by
  have h : - (1 / 4 : ℝ) < (w - 1).re :=
    (neg_lt_neg ((Complex.abs_re_le_norm (w - 1)).trans_lt hw.2)).trans_le
      (neg_abs_le (w - 1).re)
  simpa only [Complex.sub_re, Complex.one_re, sub_add_cancel] using
    (show (1 / 2 : ℝ) < (w - 1).re + 1 by linarith)

/-- The full transition is the identity on the stationary side over B. -/
theorem seamFourRegion_fixed (w f : ℂ) (h : (f, w) ∈ seamFourRegion) :
    pw (-1) w f = f := by
  simp only [pw, ite_eq_left (baseEndAnnulus_zero_re h.2),
    halfTwist_eq_self_of_norm (-1) (le_of_lt h.1), ite_self]

/-- The full transition is the identity on the stationary side over C. -/
theorem seamFiveRegion_fixed (w f : ℂ) (h : (f, w) ∈ seamFiveRegion) :
    pw (-1) w f = f := by
  simp only [pw, ite_eq_right (not_lt_of_ge (le_of_lt (baseEndAnnulus_one_re h.2))),
    neg_neg, fullTwist_eq_self_of_norm 1 (le_of_lt h.1), ite_self]

/-- The stationary product collar of seam 4 in `O°` (X l.500–512). -/
noncomputable def seamFourChart : OpenPartialHomeomorph OSpace (ℂ × ℂ) :=
  stationaryRegionOSpaceChart seamFourRegion seamFourRegion_fixed

/-- The stationary product collar of seam 5 in `O°` (X l.500–512). -/
noncomputable def seamFiveChart : OpenPartialHomeomorph OSpace (ℂ × ℂ) :=
  stationaryRegionOSpaceChart seamFiveRegion seamFiveRegion_fixed

/-- The B-end annulus avoids both deleted base points. -/
theorem baseEndAnnulus_zero_avoids {w : ℂ} (hw : w ∈ baseEndAnnulus 0) :
    w ≠ 0 ∧ w ≠ 1 :=
  ⟨fun h ↦ by norm_num [h, baseEndAnnulus] at hw,
    fun h ↦ by norm_num [h, baseEndAnnulus] at hw⟩

/-- The C-end annulus avoids both deleted base points. -/
theorem baseEndAnnulus_one_avoids {w : ℂ} (hw : w ∈ baseEndAnnulus 1) :
    w ≠ 0 ∧ w ≠ 1 :=
  ⟨fun h ↦ by norm_num [h, baseEndAnnulus] at hw,
    fun h ↦ by norm_num [h, baseEndAnnulus] at hw⟩

/-- Seam 4 has exactly the stationary pants times the B-end annulus as its range. -/
theorem seamFourChart_target :
    seamFourChart.target = {f : ℂ | f ∉ punctures ∧ 2 < ‖f‖} ×ˢ
      (baseEndAnnulus 0 : Set ℂ) := by
  rw [seamFourChart, stationaryRegionOSpaceChart_target, stationaryRegionChart_target]
  exact Set.ext fun p ↦ ⟨fun h ↦ ⟨⟨h.1, h.2.1.1⟩, h.2.1.2⟩,
    fun h ↦ ⟨h.1.1, ⟨h.1.2, h.2⟩, baseEndAnnulus_zero_avoids h.2⟩⟩

/-- Seam 5 has exactly the stationary pants times the C-end annulus as its range. -/
theorem seamFiveChart_target :
    seamFiveChart.target = {f : ℂ | f ∉ punctures ∧ 2 < ‖f - 2‖} ×ˢ
      (baseEndAnnulus 1 : Set ℂ) := by
  rw [seamFiveChart, stationaryRegionOSpaceChart_target, stationaryRegionChart_target]
  exact Set.ext fun p ↦ ⟨fun h ↦ ⟨⟨h.1, h.2.1.1⟩, h.2.1.2⟩,
    fun h ↦ ⟨h.1.1, ⟨h.1.2, h.2⟩, baseEndAnnulus_one_avoids h.2⟩⟩

/-- The seam 4 collar is smooth in both directions. -/
theorem seamFourChart_smooth :
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ seamFourChart seamFourChart.source ∧
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ seamFourChart.symm seamFourChart.target :=
  ⟨contMDiffOn_stationaryRegionOSpaceChart _ _,
    contMDiffOn_stationaryRegionOSpaceChart_symm _ _⟩

/-- The seam 5 collar is smooth in both directions. -/
theorem seamFiveChart_smooth :
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ seamFiveChart seamFiveChart.source ∧
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ seamFiveChart.symm seamFiveChart.target :=
  ⟨contMDiffOn_stationaryRegionOSpaceChart _ _,
    contMDiffOn_stationaryRegionOSpaceChart_symm _ _⟩

end ExoticS4.KnotBar
