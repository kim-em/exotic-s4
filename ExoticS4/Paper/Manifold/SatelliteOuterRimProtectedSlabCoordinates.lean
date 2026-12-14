import ExoticS4.Paper.Manifold.SatelliteExteriorSlabProtectsWalls
import ExoticS4.Paper.Manifold.SatelliteOuterSeamCompactSupport

/-!
# Outer seam strips separated from the exterior cuff

The rounding fixes both native outer rims. In the unrounded pants model,
the protected slab coordinate at meridian phase `w` is `Re (2 * w)`.
Compact phase sets a positive coordinate distance from the exterior cuff
admit a common closed strip in the corresponding pants replacement domains.
The native outer seam maps send these strips outside a closed coordinate
band about the cuff. The marking annuli and outer cuff gluing are described
in Paper X, §2.2, lines 652–656, and §2.4, lines 864–883.
-/

open TauCeti Set Topology Manifold
open scoped unitInterval ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite

open AnnulusEndpoint BarAtlas CornerRounding CutPants DrilledTube SeparatingSlit

/-- The compact bar atlas used in the outer rim support calculation (X, lines 861–867). -/
local instance outerRimSlabBarCharts (p : ℕ) (hp : Odd p) :
    ChartedSpace (EuclideanHalfSpace (2 + 1)) (Bar p hp) := barChartedSpace p hp

/-- Smoothness for the compact bar with this atlas (X, lines 861–867). -/
local instance outerRimSlabBarManifold (p : ℕ) (hp : Odd p) :
    IsManifold (𝓡∂ (2 + 1)) ∞ (Bar p hp) := barIsManifold p hp

/-- The induced intrinsic boundary manifold (X, lines 861–867). -/
local instance outerRimSlabBoundaryManifold (p : ℕ) (hp : Odd p) :
    IsManifold (𝓡 2) ∞ ↥((𝓡∂ 3).boundary (Bar p hp)) :=
  isManifold_boundary (n := 2) (k := ∞) (Bar p hp)

private abbrev IntrinsicBoundary (p : ℕ) (hp : Odd p) := ↥((𝓡∂ 3).boundary (Bar p hp))
private abbrev PlaneDiff := ℂ ≃ₘ[ℝ] ℂ

namespace CornerRounding

open private endpoint_zero_or_one from ExoticS4.Paper.Manifold.SatelliteIntrinsicFullOuterSeam
open private placed_end from ExoticS4.Paper.Manifold.SatelliteRoundedCuff

/-- Given odd `p`, a meridional winding `n`, an end `e`, and a meridian phase
`w`, the protected slab coordinate at the native outer rim point is the real
part of its unrounded pants position `2 * w` (X, lines 652–656 and 864–883). -/
theorem protectedSlabCoordinate_fullOuterSeamRim (p : ℕ) (hp : Odd p) (n : ℤ)
    (e : Bool) (w : Circle) :
    protectedSlabCoordinate p hp n (fullOuterSeamRim p hp e w) = (2 * (w : ℂ)).re := by
  let t := endpointHeight e
  let z := (pantsAnnulus (w, t)).1
  have ht := endpoint_zero_or_one e
  have hz : z.val = 2 * (w : ℂ) := rfl
  have hn : ‖z.val‖ = 2 := by rw [hz, norm_mul, Circle.norm_coe]; norm_num
  let P := endPantsOnBoundary p hp t ht z
  let a : pantsProductBoundary := ⟨(z, t), Or.inl (ht.imp_right Or.inl)⟩
  have ha : placementHomeomorph p hp n a = P := placed_end p hp n z t ht
  have hP : physicalBoundary p hp (fullOuterSeamRim p hp e w) = P := Subtype.ext rfl
  have hfix : (physicalAmbient p hp n 1).symm P = P :=
    (physicalAmbient p hp n 1).symm_apply_eq.mpr
      (physicalAmbient_outer_end p hp n 1 z hn t ht).symm
  change realCoordinate ((placementHomeomorph p hp n).symm
    ((physicalAmbient p hp n 1).symm (physicalBoundary p hp (fullOuterSeamRim p hp e w)))) = _
  rw [hP, hfix, ← ha, Homeomorph.symm_apply_apply]
  exact congrArg Complex.re hz

/-- The inverse image of the closed interval `[1 / 2 - r, 1 / 2 + r]` under
the protected slab coordinate, whose value on the preferred exterior cuff is
`1 / 2` (X, lines 652–656 and 864–883). -/
def closedProtectedCuffBand (p : ℕ) (hp : Odd p) (n : ℤ) (r : ℝ) :
    Set (IntrinsicBoundary p hp) :=
  protectedSlabCoordinate p hp n ⁻¹' Icc (1 / 2 - r) (1 / 2 + r)

/-- Given `r < 1 / 8`, the closed cuff band of radius `r` is contained in
the protected open exterior slab (X, lines 652–656 and 864–883). -/
theorem closedProtectedCuffBand_subset_protectedExteriorSlab (p : ℕ) (hp : Odd p) (n : ℤ)
    {r : ℝ} (hr : r < 1 / 8) :
    closedProtectedCuffBand p hp n r ⊆ protectedExteriorSlab p hp n := by
  intro x hx
  change protectedSlabCoordinate p hp n x ∈ Icc (1 / 2 - r) (1 / 2 + r) at hx
  change protectedSlabCoordinate p hp n x ∈ Ioo (3 / 8) (5 / 8)
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

end CornerRounding

namespace CutPants

/-- The closed set of meridian phases whose outer rim coordinate is at least
`1 / 2 + ε` for `b = true` and at most `1 / 2 - ε` for `b = false`
(X, lines 652–656 and 864–883). -/
def separatedOuterRimPhases (b : Bool) (ε : ℝ) : Set Circle :=
  {w | if b then 1 / 2 + ε ≤ (2 * (w : ℂ)).re else (2 * (w : ℂ)).re ≤ 1 / 2 - ε}

private theorem outerRimPhaseRe (w : Circle) : (2 * (w : ℂ)).re = 2 * (w : ℂ).re := by
  norm_num [Complex.mul_re]

private theorem isCompact_separatedOuterRimPhases (b : Bool) (ε : ℝ) :
    IsCompact (separatedOuterRimPhases b ε) := by
  have hc : Continuous (fun w : Circle ↦ (2 * (w : ℂ)).re) :=
    Complex.continuous_re.comp (continuous_const.mul continuous_subtypeVal)
  cases b
  · exact (isClosed_le hc continuous_const).isCompact
  · exact (isClosed_le continuous_const hc).isCompact

private theorem radialRescaledSourceToTarget (p : ℕ) (hp : Odd p) (e : Bool)
    (n : ℤ) (s : I) (q : fullOuterSeamDomain) :
    ((radialRescaledPhysicalBoundary p hp n s).trans (physicalBoundary p hp).symm)
      (fullOuterSeamSourcePoint p hp e n s q) = fullOuterSeamMap p hp e q := by
  rw [Homeomorph.trans_apply, fullOuterSeamSourcePoint, Homeomorph.apply_symm_apply,
    Homeomorph.symm_apply_apply]

private theorem exists_fullOuterSeam_separated_phase_strip_one
    (p : ℕ) (hp : Odd p) (e b : Bool) (n : ℤ) (s : I)
    (E : PlaneDiff) (h₀ : E 0 = 0) (h₁ : E 1 = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < 1 / 8 ∧
      ∀ q : fullOuterSeamDomain, q.val.1 ∈ separatedOuterRimPhases b ε → |q.val.2| ≤ r →
        q ∈ (fullOuterSeamPantsReplacement p hp e b n s E).source ∧
          fullOuterSeamMap p hp e q ∉ closedProtectedCuffBand p hp n (min (ε / 2) (1 / 16)) := by
  let F := (radialRescaledPhysicalBoundary p hp n s).trans (physicalBoundary p hp).symm
  let V : Set ℝ := if b then Ioi (1 / 2 + ε / 2) else Iio (1 / 2 - ε / 2)
  have hV : IsOpen V := by
    cases b
    · exact isOpen_Iio
    · exact isOpen_Ioi
  let O := F ⁻¹' (protectedSlabCoordinate p hp n ⁻¹' V)
  have hO : IsOpen O :=
    (hV.preimage (protectedSlabCoordinate p hp n).continuous).preimage F.continuous
  have hF (q : fullOuterSeamDomain) : fullOuterSeamSourcePoint p hp e n s q ∈ O ↔
      protectedSlabCoordinate p hp n (fullOuterSeamMap p hp e q) ∈ V := by
    simp only [O, mem_preimage, F, radialRescaledSourceToTarget]
  have hside (w : Circle) (hw : w ∈ separatedOuterRimPhases b ε) :
      if b then 1 / 4 < (w : ℂ).re else (w : ℂ).re < 1 / 4 := by
    cases b
    · change (2 * (w : ℂ)).re ≤ 1 / 2 - ε at hw
      change (w : ℂ).re < 1 / 4
      rw [outerRimPhaseRe] at hw
      linarith only [hw, hε]
    · change 1 / 2 + ε ≤ (2 * (w : ℂ)).re at hw
      change 1 / 4 < (w : ℂ).re
      rw [outerRimPhaseRe] at hw
      linarith only [hw, hε]
  have hzero (w : Circle) (hw : w ∈ separatedOuterRimPhases b ε) :
      fullOuterSeamSourcePoint p hp e n s ⟨(w, 0), by norm_num [fullOuterSeamDomain]⟩ ∈ O := by
    rw [hF, fullOuterSeamMap_zero, protectedSlabCoordinate_fullOuterSeamRim]
    cases b
    · change (2 * (w : ℂ)).re ≤ 1 / 2 - ε at hw
      change (2 * (w : ℂ)).re < 1 / 2 - ε / 2
      linarith only [hw, hε]
    · change 1 / 2 + ε ≤ (2 * (w : ℂ)).re at hw
      change 1 / 2 + ε / 2 < (2 * (w : ℂ)).re
      linarith only [hw, hε]
  obtain ⟨r, hr, hrt, h⟩ := exists_fullOuterSeam_compact_source_strip p hp e b n s E h₀ h₁
    (isCompact_separatedOuterRimPhases b ε) hside hO hzero
  refine ⟨r, hr, hrt, fun q hq hdepth ↦ ?_⟩
  obtain ⟨hsource, htarget⟩ := h q hq hdepth
  refine ⟨hsource, fun hbad ↦ ?_⟩
  rw [hF] at htarget
  change protectedSlabCoordinate p hp n (fullOuterSeamMap p hp e q) ∈
    Icc (1 / 2 - min (ε / 2) (1 / 16)) (1 / 2 + min (ε / 2) (1 / 16)) at hbad
  have hm : min (ε / 2) (1 / 16) ≤ ε / 2 := min_le_left _ _
  cases b
  · change protectedSlabCoordinate p hp n (fullOuterSeamMap p hp e q) < 1 / 2 - ε / 2 at htarget
    linarith only [hbad.1, hm, htarget]
  · change 1 / 2 + ε / 2 < protectedSlabCoordinate p hp n (fullOuterSeamMap p hp e q) at htarget
    linarith only [hbad.2, hm, htarget]

/-- Given odd `p`, a meridional winding `n`, a rounding parameter `s`, a planar
diffeomorphism `E b` fixing `0` and `1` for each pants choice `b`, and a positive
margin `ε`, there is a single `0 < r < 1 / 8` for both ends and both pants
choices. The closed strip of signed depths `|d| ≤ r` over each compact set
`separatedOuterRimPhases b ε` lies in the corresponding pants replacement
domain. Its image under the native outer seam map is disjoint from the
closed cuff band of radius `min (ε / 2) (1 / 16)`
(X, lines 652–656 and 864–883). -/
theorem exists_fullOuterSeam_separated_phase_strip
    (p : ℕ) (hp : Odd p) (n : ℤ) (s : I)
    (E : Bool → PlaneDiff) (hE : ∀ b, E b 0 = 0 ∧ E b 1 = 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < 1 / 8 ∧
      ∀ (e b : Bool) (q : fullOuterSeamDomain),
        q.val.1 ∈ separatedOuterRimPhases b ε → |q.val.2| ≤ r →
        q ∈ (fullOuterSeamPantsReplacement p hp e b n s (E b)).source ∧
          fullOuterSeamMap p hp e q ∉ closedProtectedCuffBand p hp n (min (ε / 2) (1 / 16)) := by
  have h (e b : Bool) := exists_fullOuterSeam_separated_phase_strip_one p hp e b n s
    (E b) (hE b).1 (hE b).2 hε
  choose r hr hrt hstrip using h
  let w (e : Bool) := min (r e false) (r e true)
  let ρ := min (w false) (w true)
  have hw (e : Bool) : 0 < w e := lt_min (hr e false) (hr e true)
  have hle (e b : Bool) : ρ ≤ r e b := by
    have he : ρ ≤ w e := by
      cases e
      · exact min_le_left _ _
      · exact min_le_right _ _
    have hb : w e ≤ r e b := by
      cases b
      · exact min_le_left _ _
      · exact min_le_right _ _
    exact he.trans hb
  exact ⟨ρ, lt_min (hw false) (hw true), (hle false false).trans_lt (hrt false false),
    fun e b q hq hd ↦ hstrip e b q hq (hd.trans (hle e b))⟩

end CutPants

end ExoticS4.KnotBar.Satellite.MarkedSatellite
