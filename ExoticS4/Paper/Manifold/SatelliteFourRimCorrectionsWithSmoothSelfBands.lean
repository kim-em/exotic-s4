import ExoticS4.Paper.Manifold.SatelliteFourRegularRimCorrections
import ExoticS4.Paper.Manifold.SatelliteReferenceBoundaryLocalOffCuff
import ExoticS4.Paper.Manifold.SatelliteRegularRimPatchesProtectPunctureWalls

/-!
# Compatibility of regular rim replacements with self-height smoothing

Given a reference with the rescaled pants, physical cuff and radial self-band
formulas and four replacements on disjoint rim patches, suppose the patches
avoid the closed puncture walls and the compact supports avoid the literal
cuffs. The assembled comparison preserves the self-band formula and the
literal cuffs. After the self-height correction it has the replacement germs
on the rim patches and the germ of the corrected reference off the support
union (Paper X, §2.2, lines 652–656, and §2.4, lines 864–883).
-/

open TauCeti Set Filter Topology Manifold
open scoped unitInterval ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants

open BarAtlas CornerRounding DrilledTube StandardMarking

variable {p : ℕ} {hp : Odd p}

/-- The compact bar atlas used in the comparison with the marked surface
(X, §2.4, lines 861–867). -/
local instance selfHeightRimBarCharts :
    ChartedSpace (EuclideanHalfSpace (2 + 1)) (Bar p hp) := barChartedSpace p hp

local instance selfHeightRimBarManifold : IsManifold (𝓡∂ (2 + 1)) ∞ (Bar p hp) :=
  barIsManifold p hp

local instance selfHeightRimBoundaryManifold :
    IsManifold (𝓡 2) ∞ ↥((𝓡∂ 3).boundary (Bar p hp)) :=
  isManifold_boundary (n := 2) (k := ∞) (Bar p hp)

private abbrev IntrinsicBoundary := ↥((𝓡∂ 3).boundary (Bar p hp))
private abbrev BoundaryComparison := MarkedSurface ≃ₜ IntrinsicBoundary (p := p) (hp := hp)

open private selfBandHeightSupport_subset_closedBands
  from ExoticS4.Paper.Manifold.SatelliteIntrinsicOpenPunctureWallLocal
open private preimage_germ_of_eq_off_closed
  from ExoticS4.Paper.Manifold.SatelliteSelfCorrectionProtectsInnerSeams
open private StandardPantsFormula
  from ExoticS4.Paper.Manifold.SatelliteIntrinsicRadialRescaledInnerLocal

/-- Given a meridional phase and a self-band height, the intrinsic middle-band
diffeomorphism takes values in the corresponding closed puncture wall
(Paper X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem selfBandDiffeomorph_mem_closedPunctureWall (n : ℤ) (b : Bool)
    (w : Circle) (t : selfHeights) :
    (selfBandDiffeomorph p hp n b (w, t)).val ∈ range (closedPunctureWall p hp n b) := by
  let u : I := ⟨t.val, by constructor <;> linarith [t.property.1, t.property.2]⟩
  refine ⟨(w, u), Subtype.ext ?_⟩
  rw [closedPunctureWall_val, ← punctureWallDiffeomorph_middle p hp n b w t,
    punctureWallDiffeomorph_native]

variable {n : ℤ} {R : Bool → ℝ} {hR : ∀ b, R b ∈ Ioo (0 : ℝ) (1 / 15)}
variable {δ : Fin 2 → ℝ} (hδ : ∀ i, δ i ∈ Ioo (0 : ℝ) 1)

private theorem eq_of_off_closed_preimage {B C : BoundaryComparison (p := p) (hp := hp)}
    {F : Set (IntrinsicBoundary (p := p) (hp := hp))} {y : IntrinsicBoundary}
    (hF : IsClosed F) (hBC : EqOn C B (B ⁻¹' F)ᶜ) (hy : y ∉ F) :
    BoundaryComparisonGermEq C B y := by
  have hx : B.symm y ∉ B ⁻¹' F := by
    change B (B.symm y) ∉ F
    rwa [B.apply_symm_apply]
  obtain ⟨he, heq⟩ := preimage_germ_of_eq_off_closed p hp B C (hF.preimage B.continuous)
    (fun x hx ↦ hBC (show x ∈ (B ⁻¹' F)ᶜ from hx)) y hx
  refine ⟨he, ?_⟩
  rwa [he]

/-- Given a boundary comparison with the radial rescaled self-band formula,
the self-height correction preserves its germ at each target outside both closed
puncture walls (Paper X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem intrinsicSmoothSelfBandCorrection_germ_of_off_walls
    (B : BoundaryComparison (p := p) (hp := hp))
    (hband : RadialRescaledSelfBandFormula p hp n R hR B)
    (y : IntrinsicBoundary) (hy : ∀ b, y ∉ range (closedPunctureWall p hp n b)) :
    BoundaryComparisonGermEq ((intrinsicSmoothSelfBandCorrection hδ hR).trans B) B y := by
  let W := range (closedPunctureWall p hp n false) ∪ range (closedPunctureWall p hp n true)
  have hW : IsClosed W := (isCompact_range_closedPunctureWall p hp n false).isClosed.union
    (isCompact_range_closedPunctureWall p hp n true).isClosed
  have hsupport : selfBandHeightSupport δ ⊆ B ⁻¹' W := by
    intro x hx
    obtain ⟨i, ⟨⟨w, v⟩, rfl⟩⟩ :=
      mem_iUnion.mp (selfBandHeightSupport_subset_closedBands hδ hx)
    change B (cuffInclusion i.castSucc (w, v.val)) ∈ W
    rw [hband]
    have hsub (b : Bool) : range (closedPunctureWall p hp n b) ⊆ W := by
      cases b
      · exact subset_union_left
      · exact subset_union_right
    let b := decide (i = 1)
    exact hsub b (selfBandDiffeomorph_mem_closedPunctureWall n b w⁻¹
      (standardSelfHeight (hR b) v))
  refine eq_of_off_closed_preimage hW (fun x hx ↦ ?_) (fun h ↦ h.elim (hy false) (hy true))
  rw [Homeomorph.trans_apply,
    intrinsicSmoothSelfBandCorrection_of_not_mem hδ hR (fun h ↦ hx (hsupport h))]

private theorem BoundaryComparisonGermEq.precompose
    {B C : BoundaryComparison (p := p) (hp := hp)} {y : IntrinsicBoundary}
    (h : BoundaryComparisonGermEq B C y) (S : MarkedSurface ≃ₜ MarkedSurface) :
    BoundaryComparisonGermEq (S.trans B) (S.trans C) y := by
  refine ⟨congrArg S.symm h.1, ?_⟩
  have ht : Tendsto S (𝓝 ((S.trans B).symm y)) (𝓝 (B.symm y)) := by
    have hc := S.continuous.continuousAt (x := (S.trans B).symm y)
    change Tendsto S _ (𝓝 (S (S.symm (B.symm y)))) at hc
    rwa [S.apply_symm_apply] at hc
  exact h.2.comp_tendsto ht

private theorem BoundaryComparisonGermEq.trans
    {B C D : BoundaryComparison (p := p) (hp := hp)} {y : IntrinsicBoundary}
    (hBC : BoundaryComparisonGermEq B C y) (hCD : BoundaryComparisonGermEq C D y) :
    BoundaryComparisonGermEq B D y := by
  refine ⟨hBC.1.trans hCD.1, hBC.2.trans ?_⟩
  rw [hBC.1]
  exact hCD.2

set_option maxRecDepth 4096 in
/-- Given a reference at full rounding satisfying the standard pants, physical
cuff and radial rescaled self-band formulas and four supplied
replacements on disjoint regular rim patches avoiding the closed puncture walls,
the assembled comparison preserves the self-band formula and the literal cuffs
when the compact supports avoid those cuffs. After the same self-height correction,
the comparison has the replacement germs on the patches and the self-smoothed
reference germ off the support union. Off this union it is a local diffeomorphism
away from the rounded exterior cuff and the outer rims
(Paper X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem exists_fourRegularRimCorrections_with_smoothSelfBands (ε r : ℝ)
    (E : Bool → ℂ ≃ₘ[ℝ] ℂ) (hE : ∀ b, E b 0 = 0 ∧ E b 1 = 1)
    (B : BoundaryComparison (p := p) (hp := hp))
    (hB : StandardPantsFormula p hp n 1 E B)
    (hc : ∀ (j : Fin 3) (w : Circle), physicalBar p hp (B (markedCuff j w)).val =
      (threeCuffs p hp n 1 j (modelCuffPhase p hp n j w)).val)
    (hband : RadialRescaledSelfBandFormula p hp n R hR B)
    (Bᵢ : Bool × Bool → BoundaryComparison (p := p) (hp := hp))
    (K : Bool × Bool → Set (IntrinsicBoundary (p := p) (hp := hp)))
    (hdisj : Pairwise fun i j ↦ Disjoint
      (regularOuterRimPatch p hp i ε r) (regularOuterRimPatch p hp j ε r))
    (hK : ∀ i, IsCompact (K i)) (hsub : ∀ i, K i ⊆ regularOuterRimPatch p hp i ε r)
    (hfix : ∀ i, EqOn (Bᵢ i) B (B ⁻¹' K i)ᶜ)
    (hcuff : ∀ i j w, B (markedCuff j w) ∉ K i)
    (hwalls : ∀ i b, Disjoint (regularOuterRimPatch p hp i ε r)
      (range (closedPunctureWall p hp n b))) :
    ∃ B' : BoundaryComparison (p := p) (hp := hp),
      RadialRescaledSelfBandFormula p hp n R hR B' ∧
      (∀ j w, B' (markedCuff j w) = B (markedCuff j w)) ∧
      let S := intrinsicSmoothSelfBandCorrection hδ hR
      let T := S.trans B
      let T' := S.trans B'
      (∀ j w, T' (markedCuff j w) = B (markedCuff j w)) ∧
      (∀ i y, y ∈ regularOuterRimPatch p hp i ε r → BoundaryComparisonGermEq T' (Bᵢ i) y) ∧
      EqOn T' T (T ⁻¹' ⋃ i, K i)ᶜ ∧
      (∀ y ∉ ⋃ i, K i, BoundaryComparisonGermEq T' T y) ∧
      ∀ y, y ∉ ⋃ i, K i → y ∉ smoothCuffSet p hp n →
        (∀ (e : Bool) (w : Circle), fullOuterSeamRim p hp e w ≠ y) →
        IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ T' (T'.symm y) := by
  obtain ⟨B', hc', _, hoff, hpatch, hgerm⟩ :=
    exists_fourRegularRimCorrections n 1 ε r B hc Bᵢ K hdisj hK hsub hfix hcuff
  have hband' : RadialRescaledSelfBandFormula p hp n R hR B' := by
    intro i w v
    have hw : B (cuffInclusion i.castSucc (w, v.val)) ∈
        range (closedPunctureWall p hp n (decide (i = 1))) := by
      rw [hband]
      exact selfBandDiffeomorph_mem_closedPunctureWall n _ _ _
    have hx : cuffInclusion i.castSucc (w, v.val) ∈ (B ⁻¹' ⋃ j, K j)ᶜ := by
      intro hx
      obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      exact disjoint_left.mp (hwalls j _) (hsub j hj) hw
    rw [hoff hx]
    exact hband i w v
  have hcuff' (j : Fin 3) (w : Circle) : B' (markedCuff j w) = B (markedCuff j w) := by
    apply Subtype.ext
    apply (physicalBar p hp).injective
    exact (hc' j w).trans (hc j w).symm
  let S := intrinsicSmoothSelfBandCorrection hδ hR
  let T := S.trans B
  let T' := S.trans B'
  have hg (y : IntrinsicBoundary) (hy : y ∉ ⋃ i, K i) :
      BoundaryComparisonGermEq T' T y := (hgerm y hy).precompose S
  refine ⟨B', hband', hcuff', ?_, ?_, ?_, hg, ?_⟩
  · intro j w
    change B' (S (markedCuff j w)) = _
    rw [show S (markedCuff j w) = _ from intrinsicSmoothSelfBandCorrection_markedCuff hδ hR j w,
      hcuff']
  · intro i y hy
    exact (intrinsicSmoothSelfBandCorrection_germ_of_off_walls hδ B' hband' y
      (fun b h ↦ disjoint_left.mp (hwalls i b) hy h)).trans (hpatch i y hy)
  · intro x hx
    exact hoff (x := S x) hx
  · intro y hy hcuffY hrim
    exact (hg y hy).isLocalDiffeomorphAt_iff.mpr
      (intrinsicRadialRescaledReference_local_of_off_cuff_and_outerRims p hp n hδ hR E hE
        B hB hband y hcuffY hrim)

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
