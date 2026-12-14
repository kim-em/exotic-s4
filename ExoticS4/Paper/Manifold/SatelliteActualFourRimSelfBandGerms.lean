import ExoticS4.Paper.Manifold.SatelliteActualFourRoundedRimWitness
import ExoticS4.Paper.Manifold.SatelliteFourRimCorrectionsWithSmoothSelfBands

/-! # Relative germs under self-height correction of the actual four-rim comparison -/

open TauCeti Set Filter Topology Manifold
open scoped unitInterval ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants

open BarAtlas CornerRounding DrilledTube SignedDepth StandardMarking

private abbrev Boundary (p : ℕ) (hp : Odd p) := ↥((𝓡∂ 3).boundary (Bar p hp))
private abbrev Comparison (p : ℕ) (hp : Odd p) := MarkedSurface ≃ₜ Boundary p hp

open private regularOuterRimSupport_subset_patch from
  ExoticS4.Paper.Manifold.SatelliteDisjointRegularOuterRimSupports
open private BoundaryComparisonGermEq.precompose BoundaryComparisonGermEq.trans from
  ExoticS4.Paper.Manifold.SatelliteFourRimCorrectionsWithSmoothSelfBands

namespace ActualFourRoundedRimComparison

variable {p : ℕ} {hp : Odd p} {n : ℤ} {s : I} {M : Comparison p hp} {ε : ℝ}
variable {P : ∀ b, RegularRimAngularIntervals b ε}
variable (W : ActualFourRoundedRimComparison p hp n s M P)
variable {R : Bool → ℝ} {hR : ∀ b, R b ∈ Ioo (0 : ℝ) (1 / 15)}
variable {δ : Fin 2 → ℝ}

/-- Given the exact radial rescaled self-band formula for the reference, the actual
four-rim comparison retains that formula
(Paper X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem radialRescaledSelfBandFormula (hband : RadialRescaledSelfBandFormula p hp n R hR M) :
    RadialRescaledSelfBandFormula p hp n R hR W.homeomorph := by
  intro i w v
  let b := decide (i = 1)
  let x := cuffInclusion i.castSucc (w, v.val)
  obtain ⟨z, hz⟩ : M x ∈ range (closedPunctureWall p hp n b) := by
    change M (cuffInclusion i.castSucc (w, v.val)) ∈ _
    rw [hband]
    exact selfBandDiffeomorph_mem_closedPunctureWall n b w⁻¹ (standardSelfHeight (hR b) v)
  have hg := (W.punctureWall b z).1
  rw [hz, M.symm_apply_apply] at hg
  exact (W.homeomorph.symm_apply_eq.mp hg).symm.trans (hband i w v)

/-- Given the exact radial rescaled self-band formula for the reference and containment
`htarget` of the four closed rectangle images in the corresponding regular outer rim supports,
the self-height correction preserves the comparison germ at every target of the four closed
rectangles, since the supports avoid both closed puncture walls
(Paper X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem selfBandCorrection_germ_on_rectangle
    (hδ : ∀ i, δ i ∈ Ioo (0 : ℝ) 1) (hband : RadialRescaledSelfBandFormula p hp n R hR M)
    (htarget : ∀ e b q, (W.rectangle e b).target q ∈
      regularOuterRimSupport p hp (e, b) W.margin W.width)
    (e b : Bool) (q : ClosedRimRectangle (W.rectangle e b).left (W.rectangle e b).right
      (-(W.rectangle e b).depth) (W.rectangle e b).depth) :
    BoundaryComparisonGermEq ((intrinsicSmoothSelfBandCorrection hδ hR).trans W.homeomorph)
      W.homeomorph ((W.rectangle e b).target q) := by
  apply intrinsicSmoothSelfBandCorrection_germ_of_off_walls hδ W.homeomorph
    (W.radialRescaledSelfBandFormula hband)
  intro a ha
  exact disjoint_left.mp (W.patch_disjoint_punctureWall (e, b) a)
    (subset_closure (regularOuterRimSupport_subset_patch p hp (e, b) W.margin_pos
      (W.coreDepth_pos.trans W.coreDepth_lt_width) (htarget e b q))) ha

/-- Given the exact radial rescaled self-band formula for the reference and containment
`htarget` of the four closed rectangle images in the corresponding regular outer rim supports,
the self-height correction of the actual four-rim comparison retains the literal cuffs, the
individual correction germs on the closed rectangles, and the reference forward and inverse
germs at the edges. It agrees with the corrected reference off the support union, and their
germs agree there and on both closed puncture walls
(Paper X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem selfBandCorrection_germs
    (hδ : ∀ i, δ i ∈ Ioo (0 : ℝ) 1) (hband : RadialRescaledSelfBandFormula p hp n R hR M)
    (htarget : ∀ e b q, (W.rectangle e b).target q ∈
      regularOuterRimSupport p hp (e, b) W.margin W.width) :
    let S := intrinsicSmoothSelfBandCorrection hδ hR
    let T := S.trans M
    let T' := S.trans W.homeomorph
    let K := ⋃ i, regularOuterRimSupport p hp i W.margin W.width
    (∀ j w, T' (markedCuff j w) = M (markedCuff j w)) ∧
    (∀ j w, physicalBar p hp (T' (markedCuff j w)).val =
      (threeCuffs p hp n s j (modelCuffPhase p hp n j w)).val) ∧
    (∀ e b, let A := W.rectangle e b
      ∀ q, BoundaryComparisonGermEq T' A.correction.homeomorph (A.target q)) ∧
    (∀ e b, let A := W.rectangle e b
      ∀ q, q.val ∉ OpenRimRectangle A.left A.right (-A.depth) A.depth →
        BoundaryComparisonGermEq T' M (A.target q) ∧ T'.symm =ᶠ[𝓝 (A.target q)] M.symm) ∧
    EqOn T' T (T ⁻¹' K)ᶜ ∧
    (∀ y ∉ K, BoundaryComparisonGermEq T' T y) ∧
    ∀ b z, BoundaryComparisonGermEq T' T (closedPunctureWall p hp n b z) := by
  let S := intrinsicSmoothSelfBandCorrection hδ hR
  let T := S.trans M
  let T' := S.trans W.homeomorph
  let K := ⋃ i, regularOuterRimSupport p hp i W.margin W.width
  have hoff (y : Boundary p hp) (hy : y ∉ K) : BoundaryComparisonGermEq T' T y :=
    BoundaryComparisonGermEq.precompose (W.outside y hy) S
  refine ⟨?_, ?_, ?_, ?_, ?_, hoff, ?_⟩
  · intro j w
    change W.homeomorph (S (markedCuff j w)) = M (markedCuff j w)
    rw [intrinsicSmoothSelfBandCorrection_markedCuff, W.cuff]
  · intro j w
    change physicalBar p hp (W.homeomorph (S (markedCuff j w))).val = _
    rw [intrinsicSmoothSelfBandCorrection_markedCuff, W.physical_cuff]
  · intro e b
    dsimp only
    intro q
    exact BoundaryComparisonGermEq.trans
      (W.selfBandCorrection_germ_on_rectangle hδ hband htarget e b q) ((W.rectangle e b).germ q)
  · intro e b
    dsimp only
    intro q hq
    have hg := BoundaryComparisonGermEq.trans
      (W.selfBandCorrection_germ_on_rectangle hδ hband htarget e b q)
      ((W.rectangle e b).edge_germ q hq).1
    exact ⟨hg, hg.symm_eventuallyEq⟩
  · intro x hx
    have he := (hoff (T x) hx).1
    rw [T.symm_apply_apply] at he
    exact (T'.symm_apply_eq.mp he).symm
  · intro b z
    exact BoundaryComparisonGermEq.precompose (W.punctureWall b z) S

end ActualFourRoundedRimComparison

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
