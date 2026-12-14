import ExoticS4.Paper.Manifold.SatellitePreferredTransitionGerms
import ExoticS4.Paper.Manifold.SatelliteOuterRimProtectedSlabCoordinates

/-!
# A uniform regular-rim margin for the actual preferred collar

Given a preferred exterior bicollar comparison, its strict smooth bicollar
contains the entire actual external cuff. Its intersection with the two signed
native rim charts contains common closed phase and depth bands about the cuff
points. Thus any remaining rim
points lie on two compact regular phase arcs (X, lines 652–656 and 864–883).
-/

open TauCeti Set Topology Manifold
open scoped unitInterval ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite

open MarkedSatellite StandardMarking BarAtlas CornerRounding CutPants DrilledTube

/-- The compact bar atlas used in the preferred-collar margin argument (X, lines 861–867). -/
local instance preferredMarginBarChart (p : ℕ) (hp : Odd p) :
    ChartedSpace (EuclideanHalfSpace (2 + 1)) (Bar p hp) := barChartedSpace p hp

local instance preferredMarginBarManifold (p : ℕ) (hp : Odd p) :
    IsManifold (𝓡∂ (2 + 1)) ∞ (Bar p hp) := barIsManifold p hp

local instance preferredMarginBoundaryManifold (p : ℕ) (hp : Odd p) :
    IsManifold (𝓡 2) ∞ ↥((𝓡∂ 3).boundary (Bar p hp)) :=
  isManifold_boundary (n := 2) (k := ∞) (Bar p hp)

private abbrev MarginBoundary (p : ℕ) (hp : Odd p) := ↥((𝓡∂ 3).boundary (Bar p hp))

variable {p : ℕ} {hp : Odd p} {T : MarkedSurface ≃ₜ MarginBoundary p hp} {R : ℝ}

private def centralRimPhases : Set Circle := {w | (w : ℂ).re = 1 / 4}

private theorem continuous_rimPhaseDeviation :
    Continuous (fun w : Circle ↦ |(w : ℂ).re - 1 / 4|) :=
  ((Complex.continuous_re.comp continuous_subtypeVal).sub continuous_const).abs

private theorem angular_band_subset_of_isOpen {V : Set Circle} (hV : IsOpen V)
    (hCV : centralRimPhases ⊆ V) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ ε : ℝ, 0 < ε ∧ ε < ε₀ ∧ ∀ w : Circle, |(w : ℂ).re - 1 / 4| ≤ ε → w ∈ V := by
  by_cases h : (Vᶜ : Set Circle).Nonempty
  · obtain ⟨w, hw, hmin⟩ := hV.isClosed_compl.isCompact.exists_isMinOn h
      continuous_rimPhaseDeviation.continuousOn
    have hpos : 0 < |(w : ℂ).re - 1 / 4| :=
      abs_pos.mpr (sub_ne_zero.mpr (fun he ↦ hw (hCV he)))
    let ε := min (ε₀ / 2) (|(w : ℂ).re - 1 / 4| / 2)
    refine ⟨ε, lt_min (half_pos hε₀) (half_pos hpos),
      (min_le_left _ _).trans_lt (half_lt_self hε₀), ?_⟩
    intro w' hw'
    by_contra hm
    have hlow : |(w : ℂ).re - 1 / 4| ≤ |(w' : ℂ).re - 1 / 4| := hmin hm
    exact (not_lt_of_ge (hlow.trans hw'))
      ((min_le_right _ _).trans_lt (half_lt_self hpos))
  · exact ⟨ε₀ / 2, half_pos hε₀, half_lt_self hε₀, fun w _ ↦
      Classical.byContradiction fun hw ↦ h ⟨w, hw⟩⟩

/-- Given a preferred exterior bicollar comparison `K` relative to `T` and
positive upper bounds `ε₀` and `r₀`, one uniform angular band and one uniform
signed depth band lie inside its strict smooth bicollar at both outer rims.
The widths lie below the given bounds. Rim points outside that bicollar lie
on one of the two compact regular phase arcs
(X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem ActualPreferredBicollarComparison.exists_uniform_rim_margin
    (K : ActualPreferredBicollarComparison p hp T R)
    {ε₀ r₀ : ℝ} (hε₀ : 0 < ε₀) (hr₀ : 0 < r₀) :
    ∃ ε r : ℝ, 0 < ε ∧ ε < ε₀ ∧ 0 < r ∧ r < min r₀ (1 / 8) ∧
      (∀ (e : Bool) (q : fullOuterSeamDomain), |(q.val.1 : ℂ).re - 1 / 4| ≤ ε →
        |q.val.2| ≤ r → fullOuterSeamMap p hp e q ∈ K.smoothCollarImage) ∧
      ∀ (e : Bool) (w : Circle), fullOuterSeamRim p hp e w ∉ K.smoothCollarImage →
        ∃ b : Bool, w ∈ separatedOuterRimPhases b ε := by
  let V := fullOuterSeamMap p hp false ⁻¹' K.smoothCollarImage ∩
    fullOuterSeamMap p hp true ⁻¹' K.smoothCollarImage
  have hmap (e : Bool) : Continuous (fullOuterSeamMap p hp e) :=
    continuous_iff_continuousAt.mpr fun q ↦
      (fullOuterSeamMap_local p hp e q).contMDiffAt.continuousAt
  have hV : IsOpen V := (K.isOpen_smoothCollarImage.preimage (hmap false)).inter
    (K.isOpen_smoothCollarImage.preimage (hmap true))
  obtain ⟨W, hW, hWV⟩ := isOpen_induced_iff.mp hV
  have hCclosed : IsClosed centralRimPhases :=
    isClosed_singleton.preimage (Complex.continuous_re.comp continuous_subtypeVal)
  have hC : IsCompact centralRimPhases := hCclosed.isCompact
  have hCW : centralRimPhases ×ˢ ({0} : Set ℝ) ⊆ W := by
    rintro ⟨w, t⟩ ⟨hw, ht⟩
    obtain rfl : t = 0 := Set.mem_singleton_iff.mp ht
    let q : fullOuterSeamDomain := ⟨(w, 0), by norm_num [fullOuterSeamDomain]⟩
    change q ∈ Subtype.val ⁻¹' W
    rw [hWV]
    have hc (e : Bool) : fullOuterSeamMap p hp e q ∈ K.smoothCollarImage := by
      rw [show fullOuterSeamMap p hp e q = fullOuterSeamRim p hp e w from
        fullOuterSeamMap_zero p hp e w]
      apply K.smoothCuffSet_subset_smoothCollarImage
      exact (fullOuterSeamRim_on_externalCuff_iff p hp e longitudeWinding 1 w).mpr hw
    exact ⟨hc false, hc true⟩
  obtain ⟨A, B, hA, hB, hCA, h₀B, hAB⟩ :=
    generalized_tube_lemma hC isCompact_singleton hW hCW
  obtain ⟨ε, hε, hε₀', hband⟩ := angular_band_subset_of_isOpen hA hCA hε₀
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hB 0 (h₀B (by simp))
  let r := min (δ / 2) (min r₀ (1 / 8) / 2)
  have hr : 0 < r := lt_min (half_pos hδ) (half_pos (lt_min hr₀ (by norm_num)))
  have hr' : r < min r₀ (1 / 8) :=
    (min_le_right _ _).trans_lt (half_lt_self (lt_min hr₀ (by norm_num)))
  have hstrip (e : Bool) (q : fullOuterSeamDomain) (hphase : |(q.val.1 : ℂ).re - 1 / 4| ≤ ε)
      (hdepth : |q.val.2| ≤ r) : fullOuterSeamMap p hp e q ∈ K.smoothCollarImage := by
    have hq : q.val ∈ W := hAB ⟨hband _ hphase, hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      exact hdepth.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ)))⟩
    change q ∈ Subtype.val ⁻¹' W at hq
    rw [hWV] at hq
    cases e
    · exact hq.1
    · exact hq.2
  refine ⟨ε, r, hε, hε₀', hr, hr', hstrip, fun e w hw ↦ ?_⟩
  let q : fullOuterSeamDomain := ⟨(w, 0), by norm_num [fullOuterSeamDomain]⟩
  have hgap : ε < |(w : ℂ).re - 1 / 4| := by
    refine lt_of_not_ge fun h ↦ hw ?_
    rw [← fullOuterSeamMap_zero]
    exact hstrip e q h (by simpa [q] using hr.le)
  by_cases h : (w : ℂ).re ≤ 1 / 4
  · refine ⟨false, ?_⟩
    change (2 * (w : ℂ)).re ≤ 1 / 2 - ε
    rw [abs_of_nonpos (sub_nonpos.mpr h)] at hgap
    norm_num [Complex.mul_re]
    linarith
  · refine ⟨true, ?_⟩
    change 1 / 2 + ε ≤ (2 * (w : ℂ)).re
    rw [abs_of_nonneg (sub_nonneg.mpr (le_of_lt (lt_of_not_ge h)))] at hgap
    norm_num [Complex.mul_re]
    linarith

end ExoticS4.KnotBar.Satellite
