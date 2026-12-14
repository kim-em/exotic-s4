import ExoticS4.Paper.Manifold.SatelliteActualFourRimSelfBandGlobalResidual

/-!
# Zero-depth outer rim cores for a fixed exterior collar band

One pair of closed angular cores suffices at both ends once the physical image
of a positive open exterior collar band has been fixed (Paper X, §2.2, lines 652–656
and §2.4, lines 864–883).
-/

open TauCeti Set Topology Manifold
open scoped unitInterval ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants

open BarAtlas CornerRounding DrilledTube StandardMarking

/-- The compact bar atlas used by its intrinsic boundary (Paper X, §2.4, lines 861–867). -/
local instance fixedBandBarChart (p : ℕ) (hp : Odd p) :
    ChartedSpace (EuclideanHalfSpace (2 + 1)) (Bar p hp) := barChartedSpace p hp

/-- The smooth structure on the compact bar (Paper X, §2.4, lines 861–867). -/
local instance fixedBandBarManifold (p : ℕ) (hp : Odd p) :
    IsManifold (𝓡∂ (2 + 1)) ∞ (Bar p hp) := barIsManifold p hp

/-- The induced smooth structure on the boundary (Paper X, §2.4, lines 861–867). -/
local instance fixedBandBoundaryManifold (p : ℕ) (hp : Odd p) :
    IsManifold (𝓡 2) ∞ ↥((𝓡∂ 3).boundary (Bar p hp)) :=
  isManifold_boundary (n := 2) (k := ∞) (Bar p hp)

private abbrev Boundary (p : ℕ) (hp : Odd p) := ↥((𝓡∂ 3).boundary (Bar p hp))

open private preferredBicollarSupport_isOpen
  from ExoticS4.Paper.Manifold.SatelliteActualPreferredBicollarComparison
open private angular_band_subset_of_isOpen
  from ExoticS4.Paper.Manifold.SatellitePreferredCollarRimMargin
open private fullOuterSeamRim_continuous
  from ExoticS4.Paper.Manifold.SatelliteDisjointRegularOuterRimSupports
open private rimAngleSign
  from ExoticS4.Paper.Manifold.SatelliteNestedRimAngularCutoffs

/-- Choose the angular cores together with cutoffs for the four rim corrections
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
private theorem exists_regularRimAngularIntervals_zeroDepthOutsideCores_subset_with_cutoff
    {p : ℕ} {hp : Odd p} {n : ℤ} (T : MarkedSurface ≃ₜ Boundary p hp)
    (hT : ∀ w, physicalBar p hp (T (markedCuff 2 w)).val =
      (threeCuffs p hp n 1 2 (modelCuffPhase p hp n 2 w)).val)
    {L : ℝ} (hL : 0 < L) :
    ∃ (ε : ℝ) (P : ∀ b : Bool, RegularRimAngularIntervals b ε),
      0 < ε ∧ ε < 1 / 8 ∧
      (smoothCuffSet p hp n ∪ zeroDepthOuterRimsOutsideCores p hp P ⊆
        T '' preferredBicollarSupport L) ∧
      (∀ b : Bool, ∃ η : ℝ → ℝ, IsRegularRimAngularCutoff (P b) η) := by
  let U := T '' preferredBicollarSupport L
  have hU : IsOpen U := T.isOpenMap _ (preferredBicollarSupport_isOpen L)
  have hcuff : smoothCuffSet p hp n ⊆ U := by
    rintro y ⟨k, hk⟩
    obtain ⟨w, hw⟩ := (modelCuffPhase p hp n 2).surjective k
    refine ⟨markedCuff 2 w, ⟨(w, 0), by simpa using hL, rfl⟩, ?_⟩
    apply Subtype.ext
    apply (physicalBar p hp).injective
    rw [hT w, hw]
    exact hk
  let V := fullOuterSeamRim p hp false ⁻¹' U ∩ fullOuterSeamRim p hp true ⁻¹' U
  have hV : IsOpen V := (hU.preimage (fullOuterSeamRim_continuous p hp false)).inter
    (hU.preimage (fullOuterSeamRim_continuous p hp true))
  have hcenter (w : Circle) (hw : (w : ℂ).re = 1 / 4) (e : Bool) :
      fullOuterSeamRim p hp e w ∈ U :=
    hcuff ((fullOuterSeamRim_on_externalCuff_iff p hp e n 1 w).mpr hw)
  obtain ⟨ε, hε, hε', hclose⟩ := angular_band_subset_of_isOpen hV
    (fun w hw ↦ ⟨hcenter w hw false, hcenter w hw true⟩) (show (0 : ℝ) < 1 / 8 by norm_num)
  choose P hcutoff using fun b : Bool ↦ exists_regularRimAngularCutoff b hε hε'
  refine ⟨ε, P, hε, hε', union_subset hcuff ?_, hcutoff⟩
  intro y hy
  obtain ⟨e, w, hw, rfl⟩ := mem_iUnion.mp hy
  have hnear : |(w : ℂ).re - 1 / 4| ≤ ε := by
    by_contra! hfar
    by_cases h : 1 / 4 ≤ (w : ℂ).re
    · apply hw true ((P true).core_cover w _)
      rw [abs_of_nonneg (sub_nonneg.mpr h)] at hfar
      simpa [rimAngleSide, rimAngleSign] using hfar.le
    · apply hw false ((P false).core_cover w _)
      rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge h))] at hfar
      simpa [rimAngleSide, rimAngleSign] using hfar.le
  obtain ⟨hfalse, htrue⟩ := hclose w hnear
  cases e
  · exact hfalse
  · exact htrue

/-- Given a reference homeomorphism satisfying the literal exterior cuff formula at the
final rounding time and a positive exterior collar half-width `L`, one angular margin
and one pair of closed cores work at both ends. The image of the open exterior band
of half-width `L` contains the rounded exterior cuff and every zero-depth outer rim
point outside both cores (Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem exists_regularRimAngularIntervals_zeroDepthOutsideCores_subset
    {p : ℕ} {hp : Odd p} {n : ℤ} (T : MarkedSurface ≃ₜ Boundary p hp)
    (hT : ∀ w, physicalBar p hp (T (markedCuff 2 w)).val =
      (threeCuffs p hp n 1 2 (modelCuffPhase p hp n 2 w)).val)
    {L : ℝ} (hL : 0 < L) :
    ∃ (ε : ℝ) (P : ∀ b : Bool, RegularRimAngularIntervals b ε),
      0 < ε ∧ ε < 1 / 8 ∧
      smoothCuffSet p hp n ∪ zeroDepthOuterRimsOutsideCores p hp P ⊆
        T '' preferredBicollarSupport L := by
  obtain ⟨ε, P, hε, hε', hcover, _⟩ :=
    exists_regularRimAngularIntervals_zeroDepthOutsideCores_subset_with_cutoff T hT hL
  exact ⟨ε, P, hε, hε', hcover⟩

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
