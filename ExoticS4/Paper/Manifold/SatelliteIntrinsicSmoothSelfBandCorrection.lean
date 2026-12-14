import ExoticS4.Paper.Manifold.SatelliteSelfBandHeightHomeomorph
import ExoticS4.Paper.Manifold.SatelliteSmoothSelfHeight

/-!
# Smooth comparison through the actual satellite self cuffs

Given independent support widths `0 < δ i < 1` for the two self bands,
precomposition replaces the standard height by a smooth height with the
same angular coordinate. The construction uses the marked annuli and the
strand annuli of the knot bar (X, lines 649–656, 857–861, 868–875).
-/

open TauCeti Set Filter Topology TopologicalSpace Manifold
open scoped unitInterval ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants

open BarAtlas StandardMarking DrilledTube CornerRounding
open private cuffInclusion_local circleInversion from
  ExoticS4.Paper.Manifold.SatelliteIntrinsicRadialRescaledSelfBandsLocal

attribute [local instance] finrank_real_complex_fact'

private theorem nativeHeight_strictAnti {R : ℝ} (hR : 0 < R) :
    StrictAnti (standardSelfHeightReal R) := by
  apply strictAnti_of_deriv_neg
  intro t
  rw [(standardSelfHeightReal_hasDerivAt hR t).deriv]
  exact div_neg_of_neg_of_pos (by linarith) (by positivity)

private abbrev HeightRange (δ R : ℝ) :=
  Icc (SmoothSelfHeight.height δ R 1) (SmoothSelfHeight.height δ R (-1))

private theorem height_eq_old {δ R t : ℝ} (hδ : 0 ≤ δ) (ht : δ ≤ |t|) :
    SmoothSelfHeight.height δ R t = standardSelfHeightReal R t :=
  SmoothSelfHeight.height_eq_native hδ ht

private theorem height_at_ends {δ R : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) :
    SmoothSelfHeight.height δ R 1 = standardSelfHeightReal R 1 ∧
      SmoothSelfHeight.height δ R (-1) = standardSelfHeightReal R (-1) := by
  exact ⟨height_eq_old hδ.1.le (by simpa using hδ.2.le),
    height_eq_old hδ.1.le (by simpa using hδ.2.le)⟩

private def nativeHeightHomeomorph {δ R : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) (hR : 0 < R) :
    UnitBandHeight ≃ₜ HeightRange δ R := by
  have he := height_at_ends (R := R) hδ
  let f (t : UnitBandHeight) : HeightRange δ R :=
    ⟨standardSelfHeightReal R t, he.1 ▸ (nativeHeight_strictAnti hR).antitone t.property.2,
      he.2 ▸ (nativeHeight_strictAnti hR).antitone t.property.1⟩
  have hi : Function.Injective f := fun _ _ h ↦
    Subtype.ext ((nativeHeight_strictAnti hR).injective (congrArg Subtype.val h))
  have hc : Continuous (standardSelfHeightReal R) :=
    continuous_iff_continuousAt.mpr fun t ↦ (standardSelfHeightReal_hasDerivAt hR t).continuousAt
  have hs : Function.Surjective f := by
    intro y
    have hy : y.val ∈ Icc (standardSelfHeightReal R 1) (standardSelfHeightReal R (-1)) := by
      rw [← he.1, ← he.2]
      exact y.property
    obtain ⟨t, ht, ht'⟩ := intermediate_value_Icc' (a := (-1 : ℝ)) (b := 1)
      (by norm_num) hc.continuousOn hy
    exact ⟨⟨t, ht⟩, Subtype.ext ht'⟩
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hi, hs⟩)
    ((hc.comp continuous_subtypeVal).subtype_mk _)

private def heightRangeInclusion {δ R : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1)
    (hR : R ∈ Ioo (0 : ℝ) (1 / 15)) (h : HeightRange δ R) : selfHeights := by
  have he := height_at_ends (R := R) hδ
  let lo := standardSelfHeight hR ⟨1, by norm_num⟩
  let hi := standardSelfHeight hR ⟨-1, by norm_num⟩
  have hl : lo.val ≤ h.val := by rw [standardSelfHeight_coe, ← he.1]; exact h.property.1
  have hu : h.val ≤ hi.val := by rw [standardSelfHeight_coe, ← he.2]; exact h.property.2
  exact ⟨h.val, lo.property.1.trans_le hl, hu.trans_lt hi.property.2⟩

/-- Given `0 < δ < 1` and `0 < R < 1 / 15`, the smooth height of a point in
the closed self band belongs to the original puncture wall interval
(X, lines 649–656, 857–861, 868–875). -/
def smoothSelfBandHeight {δ R : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1)
    (hR : R ∈ Ioo (0 : ℝ) (1 / 15)) (v : UnitBandHeight) : selfHeights :=
  heightRangeInclusion hδ hR (SmoothSelfHeight.heightHomeomorph hδ.1 hR.1 v)

/-- Given `0 < δ < 1` and `0 < R < 1 / 15`, the underlying real coordinate
of the new puncture wall height is the smooth scalar profile
(X, lines 649–656, 857–861, 868–875). -/
theorem smoothSelfBandHeight_coe {δ R : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1)
    (hR : R ∈ Ioo (0 : ℝ) (1 / 15)) (v : UnitBandHeight) :
    (smoothSelfBandHeight hδ hR v).val = SmoothSelfHeight.height δ R v.val := rfl

section Correction

variable {δ : Fin 2 → ℝ} (hδ : ∀ i, δ i ∈ Ioo (0 : ℝ) 1)
variable {R : Bool → ℝ} (hR : ∀ b, R b ∈ Ioo (0 : ℝ) (1 / 15))

private def oldHeight (i : Fin 2) : UnitBandHeight ≃ₜ HeightRange (δ i) (R (decide (i = 1))) :=
  nativeHeightHomeomorph (hδ i) (hR (decide (i = 1))).1

private def newHeight (i : Fin 2) : UnitBandHeight ≃ₜ HeightRange (δ i) (R (decide (i = 1))) :=
  SmoothSelfHeight.heightHomeomorph (hδ i).1 (hR (decide (i = 1))).1

private theorem newHeight_eq_oldHeight (i : Fin 2) (v : UnitBandHeight) (hv : δ i ≤ |v.val|) :
    newHeight hδ hR i v = oldHeight hδ hR i v :=
  Subtype.ext (height_eq_old (hδ i).1.le hv)

private theorem height_endpoints (i : Fin 2) (v : UnitBandHeight)
    (hv : v.val = -1 ∨ v.val = 1) : newHeight hδ hR i v = oldHeight hδ hR i v := by
  apply newHeight_eq_oldHeight hδ hR
  rcases hv with hv | hv <;> rw [hv] <;> simpa using (hδ i).2.le

private abbrev signedHeightChange (i : Fin 2) : UnitBandHeight ≃ₜ UnitBandHeight :=
  selfBandHeightChange (oldHeight hδ hR) (newHeight hδ hR) i

/-- Given widths `0 < δ i < 1` and radii `0 < R b < 1 / 15`, construct the
relative correction of both signed self-band heights (X, lines 649–656, 857–861, 868–875). -/
def intrinsicSmoothSelfBandCorrection : MarkedSurface ≃ₜ MarkedSurface :=
  selfBandHeightHomeomorph (signedHeightChange hδ hR) (fun i v hv ↦
    selfBandHeightChange_fix (oldHeight hδ hR) (newHeight hδ hR) (height_endpoints hδ hR i v hv))

/-- Given two widths `δ i`, the region in which the height may change
consists of the points of the self cuff cylinders with `|v| < δ i`
(X, lines 649–656, 857–861, 868–875). -/
def selfBandHeightSupport (δ : Fin 2 → ℝ) : Set MarkedSurface :=
  ⋃ i, cuffInclusion i.castSucc '' (Prod.snd ⁻¹' {v : ℝ | |v| < δ i})

/-- Given widths `0 < δ i < 1` and radii `0 < R b < 1 / 15`, the relative
correction fixes the standard marked cuffs pointwise
(X, lines 649–656, 857–861, 868–875). -/
theorem intrinsicSmoothSelfBandCorrection_markedCuff (j : Fin 3) (w : Circle) :
    intrinsicSmoothSelfBandCorrection hδ hR (markedCuff j w) = markedCuff j w := by
  apply selfBandHeightHomeomorph_markedCuff
  intro i
  have he : newHeight hδ hR i ⟨0, by norm_num⟩ = oldHeight hδ hR i ⟨0, by norm_num⟩ := by
    apply Subtype.ext
    change SmoothSelfHeight.height (δ i) (R _) 0 = standardSelfHeightReal (R _) 0
    simp [standardSelfHeightReal]
  exact congrArg Subtype.val (selfBandHeightChange_fix (oldHeight hδ hR) (newHeight hδ hR) he)

/-- Given widths `0 < δ i < 1` and radii `0 < R b < 1 / 15`, the correction
fixes the whole external cuff cylinder
(X, lines 649–656, 857–861, 868–875). -/
theorem intrinsicSmoothSelfBandCorrection_external (q : Circle × ℝ) :
    intrinsicSmoothSelfBandCorrection hδ hR (cuffInclusion 2 q) = cuffInclusion 2 q :=
  selfBandHeightHomeomorph_external _ _ q

/-- Given widths `0 < δ i < 1` and radii `0 < R b < 1 / 15`, the correction
is the identity outside the chosen middle regions
(X, lines 649–656, 857–861, 868–875). -/
theorem intrinsicSmoothSelfBandCorrection_of_not_mem {x : MarkedSurface}
    (hx : x ∉ selfBandHeightSupport δ) : intrinsicSmoothSelfBandCorrection hδ hR x = x := by
  by_cases hb : ∃ i, x ∈ closedSelfBand i
  · obtain ⟨i, ⟨⟨w, v⟩, rfl⟩⟩ := hb
    have hv : δ i ≤ |v.val| :=
      le_of_not_gt fun h ↦ hx (mem_iUnion.mpr ⟨i, ⟨(w, v.val), h, rfl⟩⟩)
    change intrinsicSmoothSelfBandCorrection hδ hR (cuffInclusion i.castSucc (w, v.val)) =
      cuffInclusion i.castSucc (w, v.val)
    rw [intrinsicSmoothSelfBandCorrection, selfBandHeightHomeomorph_apply,
      show signedHeightChange hδ hR i v = v from
        selfBandHeightChange_fix _ _ (newHeight_eq_oldHeight hδ hR i v hv)]
  · exact selfBandHeightHomeomorph_of_not_mem _ _ (fun i hi ↦ hb ⟨i, hi⟩)

/-- Given widths `0 < δ i < 1`, radii `0 < R b < 1 / 15`, and a band height
with `δ i < |v|`, the correction is the identity on a neighborhood of
each point at that height. This includes both band ends
(X, lines 649–656, 857–861, 868–875). -/
theorem intrinsicSmoothSelfBandCorrection_eventuallyEq_id
    (i : Fin 2) (w : Circle) (v : UnitBandHeight) (hv : δ i < |v.val|) :
    (intrinsicSmoothSelfBandCorrection hδ hR : MarkedSurface → MarkedSurface)
      =ᶠ[𝓝 (cuffInclusion i.castSucc (w, v.val))] id := by
  apply selfBandHeightHomeomorph_eventuallyEq_id
  have hc : Continuous (fun t : UnitBandHeight ↦ |t.val|) :=
    continuous_abs.comp continuous_subtypeVal
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hv)] with t ht
  exact selfBandHeightChange_fix _ _ (newHeight_eq_oldHeight hδ hR i t ht.le)

end Correction

variable (p : ℕ) (hp : Odd p) (n : ℤ)
variable {δ : Fin 2 → ℝ} (hδ : ∀ i, δ i ∈ Ioo (0 : ℝ) 1)
variable {R : Bool → ℝ} (hR : ∀ b, R b ∈ Ioo (0 : ℝ) (1 / 15))

private abbrev IntrinsicBoundary := ↥((𝓡∂ 3).boundary (Bar p hp))

/-- The compact bar atlas used by its intrinsic boundary (X, lines 857–867). -/
local instance smoothSelfBandBarChart : ChartedSpace (EuclideanHalfSpace (2 + 1)) (Bar p hp) :=
  barChartedSpace p hp

local instance smoothSelfBandBarManifold : IsManifold (𝓡∂ (2 + 1)) ∞ (Bar p hp) :=
  barIsManifold p hp

local instance smoothSelfBandBoundaryManifold : IsManifold (𝓡 2) ∞ (IntrinsicBoundary p hp) :=
  isManifold_boundary (n := 2) (k := ∞) (Bar p hp)

/-- Given widths `0 < δ i < 1`, radii `0 < R b < 1 / 15`, and a comparison
satisfying `RadialRescaledSelfBandFormula`, the corrected comparison has the
original angular coordinate and the smooth height throughout both closed self bands
(X, lines 649–656, 857–861, 868–875). -/
theorem intrinsicRadialRescaledSmoothSelfBand_eq
    (H : MarkedSurface ≃ₜ IntrinsicBoundary p hp) (hH : RadialRescaledSelfBandFormula p hp n R hR H)
    (i : Fin 2) (w : Circle) (v : UnitBandHeight) :
    let b := decide (i = 1)
    ((intrinsicSmoothSelfBandCorrection hδ hR).trans H) (cuffInclusion i.castSucc (w, v.val)) =
      (selfBandDiffeomorph p hp n b (w⁻¹, smoothSelfBandHeight (hδ i) (hR b) v)).val :=
  intrinsicRadialRescaledSelfBand_heightChange p hp n hR H hH
    (oldHeight hδ hR) (newHeight hδ hR)
    (fun i ↦ heightRangeInclusion (hδ i) (hR (decide (i = 1)))) (fun _ _ ↦ rfl)
    (height_endpoints hδ hR) i w v

private def openSignedBand : Opens (Circle × ℝ) :=
  ⟨Prod.snd ⁻¹' Ioo (-1) 1, isOpen_Ioo.preimage continuous_snd⟩

private def smoothWallParam {δ R : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1)
    (hR : R ∈ Ioo (0 : ℝ) (1 / 15)) (q : openSignedBand) : Circle × selfHeights :=
  (q.val.1⁻¹, smoothSelfBandHeight hδ hR ⟨q.val.2, Ioo_subset_Icc_self q.property⟩)

private theorem smoothWallParam_local {δ R : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1)
    (hR : R ∈ Ioo (0 : ℝ) (1 / 15)) (q : openSignedBand) :
    IsLocalDiffeomorphAt cuffModel cuffModel ∞ (smoothWallParam hδ hR) q := by
  let incl (y : Circle × selfHeights) : Circle × ℝ := (y.1, y.2.val)
  have hIncl : IsLocalDiffeomorph cuffModel cuffModel ∞ incl :=
    (Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph.prodMap
      (isLocalDiffeomorph_subtype_val (U := selfHeights))
  have h := (isLocalDiffeomorph_subtype_val («I» := cuffModel) q).comp
    (hg := (circleInversion.isLocalDiffeomorph q.val.1).prodMap
      (SmoothSelfHeight.height_localDiffeomorph hδ.1 hR.1 q.val.2))
  have hc : ContinuousAt (smoothWallParam hδ hR) q :=
    (circleInversion.continuous.comp
      (continuous_fst.comp continuous_subtypeVal)).continuousAt.prodMk
      (((SmoothSelfHeight.height_contDiff hδ.1 hR.1).continuous.comp
        (continuous_snd.comp continuous_subtypeVal)).subtype_mk _).continuousAt
  have hcomp : IsLocalDiffeomorphAt cuffModel cuffModel ∞ (incl ∘ smoothWallParam hδ hR) q := h
  exact IsLocalDiffeomorphAt.of_comp_left (f := incl) hcomp (hIncl _) hc

/-- Given widths `0 < δ i < 1`, radii `0 < R b < 1 / 15`, and a comparison
satisfying `RadialRescaledSelfBandFormula`, the corrected comparison is a smooth
local diffeomorphism on both open self bands, including the marked self cuffs
(X, lines 649–656, 857–861, 868–875). -/
theorem intrinsicRadialRescaledSmoothSelfBand_local
    (H : MarkedSurface ≃ₜ IntrinsicBoundary p hp) (hH : RadialRescaledSelfBandFormula p hp n R hR H)
    (i : Fin 2) (w : Circle) (v : ℝ) (hv : v ∈ Ioo (-1) 1) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ ((intrinsicSmoothSelfBandCorrection hδ hR).trans H)
      (cuffInclusion i.castSucc (w, v)) := by
  let b := decide (i = 1)
  let q : openSignedBand := ⟨(w, v), hv⟩
  let source := cuffInclusion i.castSucc ∘ (Subtype.val : openSignedBand → Circle × ℝ)
  let T := (intrinsicSmoothSelfBandCorrection hδ hR).trans H
  let D := selfBandDiffeomorph p hp n b
  let target := (Subtype.val : intrinsicBand p hp n b → IntrinsicBoundary p hp) ∘ D
  let P := smoothWallParam (hδ i) (hR b)
  have hsource : IsLocalDiffeomorphAt cuffModel 𝓘(ℝ, ℂ) ∞ source q :=
    (isLocalDiffeomorph_subtype_val q).comp (hg := cuffInclusion_local i.castSucc q.val)
  have ht := (D.isLocalDiffeomorph (P q)).comp (hg := isLocalDiffeomorph_subtype_val (D (P q)))
  have he : T ∘ source = target ∘ P :=
    funext fun x ↦ intrinsicRadialRescaledSmoothSelfBand_eq p hp n hδ hR H hH i x.val.1
      ⟨x.val.2, Ioo_subset_Icc_self x.property⟩
  have hcomp : IsLocalDiffeomorphAt cuffModel (𝓡 2) ∞ (T ∘ source) q :=
    he.symm ▸ (smoothWallParam_local (hδ i) (hR b) q).comp (hg := ht)
  exact IsLocalDiffeomorphAt.of_comp_right (e := source) (f := T) hcomp hsource

set_option maxRecDepth 4096 in
/-- Given widths `0 < δ i < 1`, there is a rescaled comparison whose
correction is smooth through both self cuffs. It retains all three cuff
equations and the exterior collar equation. The original normalized pants
formula applies wherever the correction is the identity (X, lines 649–656, 857–861, 868–875). -/
theorem exists_intrinsicRadialRescaledStandardBoundary_smooth_selfBands :
    ∃ (R : Bool → ℝ) (hR : ∀ b, R b ∈ Ioo (0 : ℝ) (1 / 15))
      (E : Bool → (ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ)),
        (∀ b, E b 0 = 0 ∧ E b 1 = 1) ∧
        ∀ s : I, ∃ H : MarkedSurface ≃ₜ IntrinsicBoundary p hp,
          let T := (intrinsicSmoothSelfBandCorrection hδ hR).trans H
          (∀ (i : Fin 2) (z : planarPants), physicalBar p hp (H (pantsInclusion i z)).val =
            (radialRescaledPhysicalBoundary p hp n s
              ((normalizedChart p hp n s (decide (i = 1)) (E (decide (i = 1)))).symm z.val)).val) ∧
          (∀ x, x ∉ selfBandHeightSupport δ → T x = H x) ∧
          (∀ (r : Fin 3) (w : Circle), physicalBar p hp (T (markedCuff r w)).val =
            (threeCuffs p hp n s r (modelCuffPhase p hp n r w)).val) ∧
          (∀ x : Circle × ℝ, physicalBar p hp (T (cuffInclusion 2 x)).val =
            (radialRescaledPhysicalBoundary p hp n s (polarCollar p hp n s x)).val) ∧
          (∀ (i : Fin 2) (w : Circle) (v : UnitBandHeight),
            let b := decide (i = 1)
            T (cuffInclusion i.castSucc (w, v.val)) =
              (selfBandDiffeomorph p hp n b (w⁻¹, smoothSelfBandHeight (hδ i) (hR b) v)).val) ∧
          ∀ (i : Fin 2) (w : Circle) (v : ℝ), v ∈ Ioo (-1) 1 →
            IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ T (cuffInclusion i.castSucc (w, v)) := by
  obtain ⟨R, hR, E, hE, h⟩ := exists_intrinsicRadialRescaledStandardBoundary_selfBands p hp n
  refine ⟨R, hR, E, hE, fun s ↦ ?_⟩
  obtain ⟨H, hpants, hcuff, houter, hH⟩ := h s
  refine ⟨H, hpants, ?_, ?_, ?_, intrinsicRadialRescaledSmoothSelfBand_eq p hp n hδ hR H hH,
    intrinsicRadialRescaledSmoothSelfBand_local p hp n hδ hR H hH⟩
  · intro x hx
    rw [Homeomorph.trans_apply, intrinsicSmoothSelfBandCorrection_of_not_mem hδ hR hx]
  · intro r w
    rw [Homeomorph.trans_apply, intrinsicSmoothSelfBandCorrection_markedCuff, hcuff]
  · intro x
    rw [Homeomorph.trans_apply, intrinsicSmoothSelfBandCorrection_external, houter]

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
