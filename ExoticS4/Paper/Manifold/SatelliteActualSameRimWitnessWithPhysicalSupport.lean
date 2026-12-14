import ExoticS4.Paper.Manifold.SatelliteActualSameRimWitnessSmoothOuterLevels
import ExoticS4.Paper.Manifold.SatelliteActualFourRimPhysicalSupport

/-! # The same rounded rim comparison with smooth outer levels and physical support -/

open TauCeti Set Topology Manifold
open scoped unitInterval ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants

open BarAtlas CornerRounding DrilledTube StandardMarking

/-- The compact bar atlas used by its intrinsic boundary (Paper X, §2.4, lines 861–867). -/
local instance sameRimPhysicalSupportBarChart (p : ℕ) (hp : Odd p) :
    ChartedSpace (EuclideanHalfSpace (2 + 1)) (Bar p hp) := barChartedSpace p hp

private abbrev Boundary (p : ℕ) (hp : Odd p) := ↥((𝓡∂ 3).boundary (Bar p hp))

open private StandardPantsFormula
  from ExoticS4.Paper.Manifold.SatelliteIntrinsicRadialRescaledInnerLocal

set_option maxRecDepth 4096 in
/-- Given an odd bar parameter `p`, winding `n`, and source self-band half-widths in `(0, 1)`,
choose the self-height-corrected reference `T` at the final rounding time. Given positive
exterior half-width `R` and rectangle depth bound `r`, a compact subset `C` of the marked
exterior cylinder, an open neighborhood `W` of its reference image, and an open diagonal
neighborhood `V`, choose one simultaneous four-rim comparison.
The comparison `T'` has the same literal cuff maps and smooth self-band formulas as `T`.
Its failure locus is contained in its image of the open exterior band, and it has smooth
local inverses at both signed outer levels. The target homeomorphism and its inverse satisfy
the prescribed diagonal and compact image conditions. The compact union `F` of the physical
images of the four closed native rectangles is disjoint from the exterior cuff, and `T'`
agrees exactly with `T` off the reference preimage of `F`
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem exists_actual_four_rounded_rim_comparison_with_smooth_outer_levels_and_physical_support
    (p : ℕ) (hp : Odd p) (n : ℤ)
    {δ : Fin 2 → ℝ} (hδ : ∀ i, δ i ∈ Ioo (0 : ℝ) 1) :
    ∃ (ρ : Bool → ℝ) (hρ : ∀ b, ρ b ∈ Ioo (0 : ℝ) (1 / 15))
      (E : Bool → ℂ ≃ₘ[ℝ] ℂ) (M : MarkedSurface ≃ₜ Boundary p hp),
      (∀ b, E b 0 = 0 ∧ E b 1 = 1) ∧ StandardPantsFormula p hp n 1 E M ∧
      RadialRescaledSelfBandFormula p hp n ρ hρ M ∧
      let S := intrinsicSmoothSelfBandCorrection hδ hρ
      let T := S.trans M
      ∀ {R r : ℝ}, 0 < R → 0 < r →
        ∀ {C : Set (Circle × ℝ)}, IsCompact C →
        ∀ {W : Set (Boundary p hp)}, IsOpen W → (T ∘ cuffInclusion 2) '' C ⊆ W →
        ∀ {V : Set (Boundary p hp × Boundary p hp)}, IsOpen V → (∀ y, (y, y) ∈ V) →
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
          let F := A.physicalRimSupport
          (∀ (i : Fin 2) (z : planarPants), pantsInclusion i z ∉ selfBandHeightSupport δ →
            physicalBar p hp (T (pantsInclusion i z)).val =
              (radialRescaledPhysicalBoundary p hp n 1
                ((normalizedChart p hp n 1 (decide (i = 1))
                  (E (decide (i = 1)))).symm z.val)).val) ∧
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
              IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ T' (cuffInclusion 2 (w, R)))) ∧
          IsCompact F ∧ Disjoint F (range (roundedCuff p hp n 1)) ∧
          EqOn T' T (((fun y : Boundary p hp ↦ physicalBar p hp y.val) ∘ T) ⁻¹' F)ᶜ := by
  obtain ⟨ρ, hρ, E, hE, hstandard⟩ :=
    exists_intrinsicRadialRescaledStandardBoundary_selfBands p hp n
  obtain ⟨M, hM, hC, houter, hband⟩ := hstandard 1
  refine ⟨ρ, hρ, E, M, hE, hM, hband, ?_⟩
  intro S T R r hR hr C hCcompact W hW hCW V hV hdiag
  obtain ⟨ε, P, A, hε, hε', hA, hcoreDepth, hwidth, htarget, hdepth, hpants, hcuff, hcuff',
    hexterior, hself, hcover, hresidual, hfailureInResidual, hfailureInBand, hrimFix, hresidualFix,
    hbuffer, hbufferInv, hgraphs, hlevels⟩ :=
    exists_actual_four_rounded_rim_comparison_at_fixed_outer_levels_with_small_displacement
      p hp n E hE M hM hC houter hband hδ hR hr hCcompact hW hV hdiag hCW
  exact ⟨ε, P, A, hε, hε', hA, hcoreDepth, hwidth, htarget, hdepth, hpants, hcuff, hcuff',
    hexterior, hself, hcover, hresidual, hfailureInResidual, hfailureInBand, hrimFix, hresidualFix,
    hbuffer, hbufferInv, hgraphs, hlevels,
    A.physicalRimSupport_compact_disjoint_eqOn hA (hR := hρ) hδ⟩

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
