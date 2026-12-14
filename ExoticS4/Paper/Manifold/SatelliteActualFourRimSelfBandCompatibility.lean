import ExoticS4.Paper.Manifold.SatelliteActualFourRimSelfBandLocalInverse

/-!
# Self-height correction on the four closed rim rectangles

The corrected comparison has the prescribed smooth height on both self bands.
Its germs on the closed rim rectangles determine where it has a smooth local
inverse (Paper X, §2.2, lines 652–656 and §2.4, lines 864–883).
-/

open TauCeti Set Filter Topology Manifold
open scoped unitInterval ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants

open BarAtlas CornerRounding DrilledTube SignedDepth StandardMarking

/-- The atlas of the compact bar (Paper X, §2.4, lines 861–867). -/
local instance selfBandCompatibilityBarChart (p : ℕ) (hp : Odd p) :
    ChartedSpace (EuclideanHalfSpace (2 + 1)) (Bar p hp) := barChartedSpace p hp

/-- The smooth structure on the compact bar (Paper X, §2.4, lines 861–867). -/
local instance selfBandCompatibilityBarManifold (p : ℕ) (hp : Odd p) :
    IsManifold (𝓡∂ (2 + 1)) ∞ (Bar p hp) := barIsManifold p hp

/-- The induced smooth structure on the boundary (Paper X, §2.4, lines 861–867). -/
local instance selfBandCompatibilityBoundaryManifold (p : ℕ) (hp : Odd p) :
    IsManifold (𝓡 2) ∞ ↥((𝓡∂ 3).boundary (Bar p hp)) :=
  isManifold_boundary (n := 2) (k := ∞) (Bar p hp)

/-- Given an actual four-rim comparison `W` over a reference `M` satisfying the radial rescaled
self-band formula, self-band height parameters `δ`, and containment `htarget` of the four
closed rectangle images in the corresponding regular outer rim supports, the self-height
correction gives the prescribed smooth height on the two self bands and preserves the three
cuff maps. On each closed rim rectangle the comparison has the germ of the individual
correction and, on its edges, the germ of the original comparison. It has a smooth local
inverse at nonzero signed depth and on the closed zero-depth angular core. Its failure locus
on that rectangle equals the failure locus of the individual correction. Off the four supports
its germs agree with those of the self-height-corrected reference comparison
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem ActualFourRoundedRimComparison.selfBandCorrection_preserves_closed_smoothness
    {p : ℕ} {hp : Odd p} {n : ℤ} {s : I}
    {M : MarkedSurface ≃ₜ ↥((𝓡∂ 3).boundary (Bar p hp))}
    {ε : ℝ} {P : ∀ b, RegularRimAngularIntervals b ε}
    (W : ActualFourRoundedRimComparison p hp n s M P)
    {R : Bool → ℝ} {hR : ∀ b, R b ∈ Ioo (0 : ℝ) (1 / 15)}
    {δ : Fin 2 → ℝ} (hδ : ∀ i, δ i ∈ Ioo (0 : ℝ) 1)
    (hband : RadialRescaledSelfBandFormula p hp n R hR M)
    (htarget : ∀ e b q, (W.rectangle e b).target q ∈
      regularOuterRimSupport p hp (e, b) W.margin W.width) :
    let S := intrinsicSmoothSelfBandCorrection hδ hR
    let T := S.trans M
    let J := S.trans W.homeomorph
    let K := ⋃ i, regularOuterRimSupport p hp i W.margin W.width
    RadialRescaledSelfBandFormula p hp n R hR W.homeomorph ∧
    (∀ (i : Fin 2) (w : Circle) (v : UnitBandHeight),
      let b := decide (i = 1)
      J (cuffInclusion i.castSucc (w, v.val)) =
        (selfBandDiffeomorph p hp n b (w⁻¹, smoothSelfBandHeight (hδ i) (hR b) v)).val) ∧
    (∀ j w, J (markedCuff j w) = M (markedCuff j w)) ∧
    (∀ j w, physicalBar p hp (J (markedCuff j w)).val =
      (threeCuffs p hp n s j (modelCuffPhase p hp n j w)).val) ∧
    EqOn J T (T ⁻¹' K)ᶜ ∧
    (∀ y ∉ K, BoundaryComparisonGermEq J T y) ∧
    (∀ b z, BoundaryComparisonGermEq J T (closedPunctureWall p hp n b z)) ∧
    ∀ e b, let A := W.rectangle e b
      (∀ q, BoundaryComparisonGermEq J A.correction.homeomorph (A.target q)) ∧
      (∀ q, q.val ∉ OpenRimRectangle A.left A.right (-A.depth) A.depth →
        BoundaryComparisonGermEq J M (A.target q) ∧ J.symm =ᶠ[𝓝 (A.target q)] M.symm) ∧
      (∀ q, q.val.2 ≠ 0 → IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ J (J.symm (A.target q))) ∧
      (∀ q : fullOuterSeamDomain, q.val.2 = 0 →
        q.val.1 ∈ Circle.exp '' Icc (P b).coreLower (P b).coreUpper →
        ∃ v, A.native v = q ∧ v.val.2 = 0 ∧ IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ J
          (J.symm (fullOuterSeamMap p hp e q))) ∧
      range A.target ∩ {y | ¬ IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ J (J.symm y)} =
        A.target '' {q | q.val.2 = 0 ∧
          (A.native q).val.1 ∉ Circle.exp '' Icc (P b).coreLower (P b).coreUpper ∧
          ¬ IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ A.correction.homeomorph
            (A.correction.homeomorph.symm (A.target q))} := by
  have hband' := W.radialRescaledSelfBandFormula hband
  obtain ⟨hcuff, hphysical, hrect, hedge, heq, hoff, hwall⟩ :=
    W.selfBandCorrection_germs hδ hband htarget
  refine ⟨hband', intrinsicRadialRescaledSmoothSelfBand_eq p hp n hδ hR W.homeomorph hband',
    hcuff, hphysical, heq, hoff, hwall, ?_⟩
  intro e b
  exact ⟨hrect e b, hedge e b, W.selfBandCorrection_rectangle_local hδ hband htarget e b⟩

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
