import ExoticS4.Paper.Manifold.SatelliteActualFourRimSelfBandGerms

/-!
# Local inverses on the four closed rim rectangles after self-band smoothing

Equality of comparison germs preserves the existence of a smooth local inverse
under self-height correction, including at the endpoints of the zero-depth angular core
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883).
-/

open TauCeti Set Topology Manifold
open scoped unitInterval ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants

open BarAtlas CornerRounding DrilledTube SignedDepth StandardMarking

/-- The atlas of the compact bar (Paper X, §2.4, lines 861–867). -/
local instance selfBandLocalBarChart (p : ℕ) (hp : Odd p) :
    ChartedSpace (EuclideanHalfSpace (2 + 1)) (Bar p hp) := barChartedSpace p hp

/-- The smooth structure on the compact bar (Paper X, §2.4, lines 861–867). -/
local instance selfBandLocalBarManifold (p : ℕ) (hp : Odd p) :
    IsManifold (𝓡∂ (2 + 1)) ∞ (Bar p hp) := barIsManifold p hp

/-- The induced smooth structure on the boundary (Paper X, §2.4, lines 861–867). -/
local instance selfBandLocalBoundaryManifold (p : ℕ) (hp : Odd p) :
    IsManifold (𝓡 2) ∞ ↥((𝓡∂ 3).boundary (Bar p hp)) :=
  isManifold_boundary (n := 2) (k := ∞) (Bar p hp)

private abbrev Comparison (p : ℕ) (hp : Odd p) :=
  MarkedSurface ≃ₜ ↥((𝓡∂ 3).boundary (Bar p hp))

/-- Given an actual four-rim comparison `W` over a reference `M` satisfying the radial rescaled
self-band formula, self-band height parameters `δ`, and containment `htarget` of the four
closed rectangle images in the corresponding regular outer rim supports, on each closed rim
rectangle the comparison after self-height correction has a smooth local inverse at nonzero
signed depth and over the closed zero-depth angular core. Its failure locus is the image of
the zero-depth points outside that core where the individual correction fails to be a local
diffeomorphism (Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem ActualFourRoundedRimComparison.selfBandCorrection_rectangle_local
    {p : ℕ} {hp : Odd p} {n : ℤ} {s : I} {M : Comparison p hp} {ε : ℝ}
    {P : ∀ b, RegularRimAngularIntervals b ε}
    (W : ActualFourRoundedRimComparison p hp n s M P)
    {R : Bool → ℝ} {hR : ∀ b, R b ∈ Ioo (0 : ℝ) (1 / 15)}
    {δ : Fin 2 → ℝ} (hδ : ∀ i, δ i ∈ Ioo (0 : ℝ) 1)
    (hband : RadialRescaledSelfBandFormula p hp n R hR M)
    (htarget : ∀ e b q, (W.rectangle e b).target q ∈
      regularOuterRimSupport p hp (e, b) W.margin W.width)
    (e b : Bool) :
    let Q := W.rectangle e b
    let J := (intrinsicSmoothSelfBandCorrection hδ hR).trans W.homeomorph
    (∀ q, q.val.2 ≠ 0 → IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ J
      (J.symm (Q.target q))) ∧
    (∀ q : fullOuterSeamDomain, q.val.2 = 0 →
      q.val.1 ∈ Circle.exp '' Icc (P b).coreLower (P b).coreUpper →
      ∃ v, Q.native v = q ∧ v.val.2 = 0 ∧ IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ J
        (J.symm (fullOuterSeamMap p hp e q))) ∧
    range Q.target ∩ {y | ¬ IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ J (J.symm y)} =
      Q.target '' {q | q.val.2 = 0 ∧
        (Q.native q).val.1 ∉ Circle.exp '' Icc (P b).coreLower (P b).coreUpper ∧
        ¬ IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ Q.correction.homeomorph
          (Q.correction.homeomorph.symm (Q.target q))} := by
  intro Q J
  have hlocal (q : ClosedRimRectangle Q.left Q.right (-Q.depth) Q.depth) :
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ J (J.symm (Q.target q)) ↔
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ W.homeomorph (W.homeomorph.symm (Q.target q)) :=
    (W.selfBandCorrection_germ_on_rectangle hδ hband htarget e b q).isLocalDiffeomorphAt_iff
  refine ⟨fun q hq ↦ (hlocal q).mpr (Q.nonzero_local q hq), ?_, ?_⟩
  · intro q hq hangle
    obtain ⟨v, hv, hdepth, hl⟩ := Q.zero_core W.coreDepth_pos q hq hangle
    have he : Q.target v = fullOuterSeamMap p hp e q := congrArg (fullOuterSeamMap p hp e) hv
    refine ⟨v, hv, hdepth, ?_⟩
    rw [← he]
    exact (hlocal v).mpr (he.symm ▸ hl)
  · calc
      _ = range Q.target ∩ {y | ¬ IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ W.homeomorph
          (W.homeomorph.symm y)} := by
        ext y
        constructor
        · rintro ⟨⟨q, rfl⟩, h⟩
          exact ⟨mem_range_self q, fun hl ↦ h ((hlocal q).mpr hl)⟩
        · rintro ⟨⟨q, rfl⟩, h⟩
          exact ⟨mem_range_self q, fun hl ↦ h ((hlocal q).mp hl)⟩
      _ = _ := Q.failure_locus_eq W.coreDepth_pos

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
