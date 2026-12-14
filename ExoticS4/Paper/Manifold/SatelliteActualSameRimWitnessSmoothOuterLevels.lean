import ExoticS4.Paper.Manifold.SatelliteActualCorrectedOuterLevelContainment
import ExoticS4.Paper.Manifold.SatelliteActualOuterRimCoreCover
import ExoticS4.Paper.Manifold.SatelliteActualRescaledStandardData

/-! # Smooth outer levels and control of the compact exterior cuff image -/

open TauCeti Set Topology Manifold
open scoped unitInterval ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants

open BarAtlas CornerRounding DrilledTube StandardMarking

/-- The compact bar atlas used by its intrinsic boundary (Paper X, §2.4, lines 861–867). -/
local instance sameRimBarChart (p : ℕ) (hp : Odd p) :
    ChartedSpace (EuclideanHalfSpace (2 + 1)) (Bar p hp) := barChartedSpace p hp

private abbrev Boundary (p : ℕ) (hp : Odd p) := ↥((𝓡∂ 3).boundary (Bar p hp))

open private StandardPantsFormula
  from ExoticS4.Paper.Manifold.SatelliteIntrinsicRadialRescaledInnerLocal
open private exists_regularRimAngularIntervals_zeroDepthOutsideCores_subset_with_cutoff
  from ExoticS4.Paper.Manifold.SatelliteActualOuterRimCoreCover

set_option maxRecDepth 4096 in
/-- Given the rescaled pants and cuff formulas, a self-height correction, regular angular
cutoffs, a positive depth bound, and a compact exterior cylinder subset whose reference
image lies in an open set, choose one four-rim comparison. Both directions of the induced
target homeomorphism carry the compact reference image into that open set, and their
graphs lie in the prescribed open neighborhood of the diagonal
(Paper X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem exists_actual_four_rounded_rim_comparison_with_compact_cuff_image_and_small_displacement
    (p : ℕ) (hp : Odd p) (n : ℤ)
    (E : Bool → ℂ ≃ₘ[ℝ] ℂ) (hE : ∀ b, E b 0 = 0 ∧ E b 1 = 1)
    (M : MarkedSurface ≃ₜ Boundary p hp) (hM : StandardPantsFormula p hp n 1 E M)
    (hC : ∀ (j : Fin 3) (w : Circle), physicalBar p hp (M (markedCuff j w)).val =
      (threeCuffs p hp n 1 j (modelCuffPhase p hp n j w)).val)
    {ρ : Bool → ℝ} (hρ : ∀ b, ρ b ∈ Ioo (0 : ℝ) (1 / 15))
    {δ : Fin 2 → ℝ} (hδ : ∀ i, δ i ∈ Ioo (0 : ℝ) 1)
    {ε r : ℝ} (P : ∀ b, RegularRimAngularIntervals b ε)
    (hcutoff : ∀ b, ∃ η : ℝ → ℝ, IsRegularRimAngularCutoff (P b) η) (hr : 0 < r)
    {C : Set (Circle × ℝ)} (hCcompact : IsCompact C)
    {W : Set (Boundary p hp)} (hW : IsOpen W)
    {V : Set (Boundary p hp × Boundary p hp)} (hV : IsOpen V) (hdiag : ∀ y, (y, y) ∈ V) :
    let S := intrinsicSmoothSelfBandCorrection hδ hρ
    let T := S.trans M
    let K := (T ∘ cuffInclusion 2) '' C
    K ⊆ W →
    ∃ A : ActualFourRoundedRimComparison p hp n 1 M P,
      A.AgreesOffOpenRectangles ∧
      A.coreDepth < r ∧ 2 * A.width < 1 / 8 ∧
      (∀ e b q, (A.rectangle e b).target q ∈
        regularOuterRimSupport p hp (e, b) A.margin A.width) ∧
      (∀ e b, (A.rectangle e b).depth < r) ∧
      let T' := S.trans A.homeomorph
      let J := T.symm.trans T'
      (T' ∘ cuffInclusion 2) '' C ⊆ W ∧ MapsTo J.symm K W ∧
      ∀ y, (y, J y) ∈ V ∧ (y, J.symm y) ∈ V := by
  intro S T K hKW
  have hK : IsCompact K :=
    hCcompact.image (T.continuous.comp (isOpenEmbedding_cuffInclusion 2).continuous)
  -- Exclude pairs whose first coordinate lies in the reference image and whose second
  -- coordinate lies outside the prescribed open set.
  let V' := V ∩ (K ×ˢ Wᶜ)ᶜ
  have hV' : IsOpen V' := hV.inter (hK.isClosed.prod hW.isClosed_compl).isOpen_compl
  have hdiag' (y : Boundary p hp) : (y, y) ∈ V' :=
    ⟨hdiag y, fun hy ↦ hy.2 (hKW hy.1)⟩
  have hcontain {x y : Boundary p hp} (hxy : (x, y) ∈ V') (hx : x ∈ K) : y ∈ W := by
    by_contra hy
    exact hxy.2 ⟨hx, hy⟩
  obtain ⟨A, hA, hcoreDepth, hwidth, htarget, hdepth, hsmall⟩ :=
    exists_actual_four_rounded_rim_corrections_small_displacement_in_target
      p hp n 1 E hE M hM hC P hcutoff hr hV' hdiag'
  let T' := S.trans A.homeomorph
  let J := T.symm.trans T'
  have hJ : J = M.symm.trans A.homeomorph :=
    A.selfBandCorrection_target_eq (hR := hρ) hδ
  have hgraphs (y : Boundary p hp) : (y, J y) ∈ V' ∧ (y, J.symm y) ∈ V' := by
    rw [hJ]
    exact hsmall y
  have himage : (T' ∘ cuffInclusion 2) '' C ⊆ W := by
    rintro _ ⟨q, hq, rfl⟩
    have h := hcontain (hgraphs (T (cuffInclusion 2 q))).1 ⟨q, hq, rfl⟩
    change T' (cuffInclusion 2 q) ∈ W
    simpa only [J, Homeomorph.trans_apply, T.symm_apply_apply, Function.comp_apply] using h
  exact ⟨A, hA, hcoreDepth, hwidth, htarget, hdepth, himage, fun y hy ↦ hcontain (hgraphs y).2 hy,
    fun y ↦ ⟨(hgraphs y).1.1, (hgraphs y).2.1⟩⟩

set_option maxRecDepth 4096 in
/-- Given the self-height-corrected reference with the rescaled pants, exterior collar, and
self-band formulas, positive bounds on the exterior collar half-width and rectangle depths,
a compact exterior cylinder subset whose reference image lies in an open set, and an open
neighborhood of the diagonal, choose angular cores and one four-rim correction. It gives
smooth local inverses at both signed outer levels, preserves the exact cuff and smooth
self-band formulas, and keeps the image of the compact subset in the given open set. The induced
boundary homeomorphism fixes the potential failure locus and both native zero-depth
rims. Its graph and inverse graph lie in the prescribed open neighborhood of the
diagonal (Paper X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem exists_actual_four_rounded_rim_comparison_at_fixed_outer_levels_with_small_displacement
    (p : ℕ) (hp : Odd p) (n : ℤ)
    (E : Bool → ℂ ≃ₘ[ℝ] ℂ) (hE : ∀ b, E b 0 = 0 ∧ E b 1 = 1)
    (M : MarkedSurface ≃ₜ Boundary p hp) (hM : StandardPantsFormula p hp n 1 E M)
    (hC : ∀ (j : Fin 3) (w : Circle), physicalBar p hp (M (markedCuff j w)).val =
      (threeCuffs p hp n 1 j (modelCuffPhase p hp n j w)).val)
    (houter : ∀ q : Circle × ℝ, physicalBar p hp (M (cuffInclusion 2 q)).val =
      (radialRescaledPhysicalBoundary p hp n 1 (polarCollar p hp n 1 q)).val)
    {ρ : Bool → ℝ} {hρ : ∀ b, ρ b ∈ Ioo (0 : ℝ) (1 / 15)}
    (hband : RadialRescaledSelfBandFormula p hp n ρ hρ M)
    {δ : Fin 2 → ℝ} (hδ : ∀ i, δ i ∈ Ioo (0 : ℝ) 1)
    {R r : ℝ} (hR : 0 < R) (hr : 0 < r)
    {C : Set (Circle × ℝ)} (hCcompact : IsCompact C)
    {W : Set (Boundary p hp)} (hW : IsOpen W)
    {V : Set (Boundary p hp × Boundary p hp)} (hV : IsOpen V) (hdiag : ∀ y, (y, y) ∈ V) :
    let S := intrinsicSmoothSelfBandCorrection hδ hρ
    let T := S.trans M
    (T ∘ cuffInclusion 2) '' C ⊆ W →
    ∃ (ε : ℝ) (P : ∀ b, RegularRimAngularIntervals b ε)
      (A : ActualFourRoundedRimComparison p hp n 1 M P),
      0 < ε ∧ ε < 1 / 8 ∧ A.AgreesOffOpenRectangles ∧
      A.coreDepth < r ∧ 2 * A.width < 1 / 8 ∧
      (∀ e b q, (A.rectangle e b).target q ∈
        regularOuterRimSupport p hp (e, b) A.margin A.width) ∧
      (∀ e b, (A.rectangle e b).depth < r) ∧
      let T' := S.trans A.homeomorph
      let U := smoothCuffSet p hp n ∪ zeroDepthOuterRimsOutsideCores p hp P
      let B := T' '' preferredBicollarSupport R
      let J := T.symm.trans T'
      (∀ (i : Fin 2) (z : planarPants), pantsInclusion i z ∉ selfBandHeightSupport δ →
        physicalBar p hp (T (pantsInclusion i z)).val =
          (radialRescaledPhysicalBoundary p hp n 1
            ((normalizedChart p hp n 1 (decide (i = 1)) (E (decide (i = 1)))).symm z.val)).val) ∧
      (∀ (j : Fin 3) (w : Circle), physicalBar p hp (T (markedCuff j w)).val =
        (threeCuffs p hp n 1 j (modelCuffPhase p hp n j w)).val) ∧
      (∀ (j : Fin 3) (w : Circle), physicalBar p hp (T' (markedCuff j w)).val =
        (threeCuffs p hp n 1 j (modelCuffPhase p hp n j w)).val) ∧
      (∀ q : Circle × ℝ, physicalBar p hp (T (cuffInclusion 2 q)).val =
        (radialRescaledPhysicalBoundary p hp n 1 (polarCollar p hp n 1 q)).val) ∧
      (∀ (i : Fin 2) (w : Circle) (v : UnitBandHeight),
        let b := decide (i = 1)
        T' (cuffInclusion i.castSucc (w, v.val)) = T (cuffInclusion i.castSucc (w, v.val)) ∧
        T (cuffInclusion i.castSucc (w, v.val)) =
          (selfBandDiffeomorph p hp n b (w⁻¹, smoothSelfBandHeight (hδ i) (hρ b) v)).val) ∧
      U ⊆ T '' preferredBicollarSupport R ∧ U ⊆ B ∧
      {y | ¬ IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ T' (T'.symm y)} ⊆ U ∧
      {y | ¬ IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ T' (T'.symm y)} ⊆ B ∧
      (∀ e w, J (fullOuterSeamRim p hp e w) = fullOuterSeamRim p hp e w) ∧
      EqOn J id U ∧
      (T' ∘ cuffInclusion 2) '' C ⊆ W ∧ MapsTo J.symm ((T ∘ cuffInclusion 2) '' C) W ∧
      (∀ y, (y, J y) ∈ V ∧ (y, J.symm y) ∈ V) ∧
      (∀ w : Circle,
        (T' (cuffInclusion 2 (w, -R)) ∉ B ∧
          IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ T' (cuffInclusion 2 (w, -R))) ∧
        (T' (cuffInclusion 2 (w, R)) ∉ B ∧
          IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ T' (cuffInclusion 2 (w, R)))) := by
  intro S T hTW
  have hT (w : Circle) : physicalBar p hp (T (markedCuff 2 w)).val =
      (threeCuffs p hp n 1 2 (modelCuffPhase p hp n 2 w)).val := by
    change physicalBar p hp (M (S (markedCuff 2 w))).val = _
    rw [intrinsicSmoothSelfBandCorrection_markedCuff, hC]
  obtain ⟨ε, P, hε, hε', hcover, hcutoff⟩ :=
    exists_regularRimAngularIntervals_zeroDepthOutsideCores_subset_with_cutoff T hT hR
  obtain ⟨A, hA, hcoreDepth, hwidth, htarget, hdepth, himage, hinv, hgraphs⟩ :=
    exists_actual_four_rounded_rim_comparison_with_compact_cuff_image_and_small_displacement
      p hp n E hE M hM hC hρ hδ P hcutoff hr hCcompact hW hV hdiag hTW
  obtain ⟨hpants, hcuff, hcuff', hexterior, hself⟩ :=
    A.selfBandCorrection_standard_formulas hδ hM hC houter hband
  obtain ⟨hresidual, hfailure, hlevel⟩ :=
    A.selfBandCorrection_open_band_and_signed_levels hA htarget E hE hM hδ hband hcover
  have hfailureResidual := A.selfBandCorrection_failure_locus_subset hA htarget E hE hM hδ hband
  obtain ⟨hrim, hfix⟩ := A.selfBandCorrection_fixes_zeroDepth hA (hR := hρ) hδ
  refine ⟨ε, P, A, hε, hε', hA, hcoreDepth, hwidth, htarget, hdepth, hpants, hcuff,
    hcuff', hexterior, hself, hcover, hresidual, hfailureResidual, hfailure, hrim, hfix, himage,
    hinv, hgraphs, fun w ↦ ⟨?_, ?_⟩⟩
  · exact hlevel (w, -R) (by simp [abs_of_pos hR])
  · exact hlevel (w, R) (by simp [abs_of_pos hR])

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
