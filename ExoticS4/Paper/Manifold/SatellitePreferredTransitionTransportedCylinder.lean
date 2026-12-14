import ExoticS4.Paper.Manifold.SatellitePreferredTransitionCuffBuffer
import ExoticS4.Paper.Manifold.SatellitePreferredTransitionTransportedBands
import ExoticS4.Paper.Manifold.SatellitePreferredTransitionReferenceCylinder

/-!
# A common smooth cylinder for the transported exterior cuff band

The positive preferred comparison followed by the induced rim correction has
the required three marked cuffs. Its restriction to the open source band has
coordinates in the preselected smooth target cylinder whenever the transported
closed band is contained there (X, §2.2, lines 652–656, and §2.4, lines 864–883).
-/

open TauCeti Set Topology TopologicalSpace Manifold
open scoped ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite

open MarkedSatellite StandardMarking BarAtlas CornerRounding CutPants DrilledTube

variable {p : ℕ} {hp : Odd p}

/-- The compact bar atlas used in the preferred transition comparison
(Paper X, §2.4, lines 861–867). -/
local instance transportedCylinderBarCharts :
    ChartedSpace (EuclideanHalfSpace (2 + 1)) (Bar p hp) := barChartedSpace p hp

/-- Smoothness for the compact bar with its strand exterior atlas
(Paper X, §2.4, lines 861–867). -/
local instance transportedCylinderBarManifold : IsManifold (𝓡∂ (2 + 1)) ∞ (Bar p hp) :=
  barIsManifold p hp

/-- The induced smooth structure on the boundary of the compact bar
(Paper X, §2.4, lines 861–867). -/
local instance transportedCylinderBoundaryManifold :
    IsManifold (𝓡 2) ∞ ↥((𝓡∂ 3).boundary (Bar p hp)) :=
  isManifold_boundary (n := 2) (k := ∞) (Bar p hp)

private abbrev Boundary := ↥((𝓡∂ 3).boundary (Bar p hp))
private abbrev Comparison := MarkedSurface ≃ₜ Boundary (p := p) (hp := hp)

variable {T T' : Comparison (p := p) (hp := hp)}

set_option maxRecDepth 4096 in
/-- Given an actual preferred bicollar comparison `K`, the physical exterior cuff equation
`hTc` for `T`, and pointwise agreement `hcuff` of `T'` and `T` on all three marked cuffs,
postcomposing `K.comparison.homeomorph` with `T.symm.trans T'` preserves the positive
satellite boundary marking (Paper X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
def ActualPreferredBicollarComparison.postcomposeRimCorrection {R : ℝ}
    (K : ActualPreferredBicollarComparison p hp T R)
    (hTc : ∀ w : Circle, physicalBar p hp (T (markedCuff 2 w)).val =
      (threeCuffs p hp longitudeWinding 1 2 (modelCuffPhase p hp longitudeWinding 2 w)).val)
    (hcuff : ∀ (j : Fin 3) (w : Circle), T' (markedCuff j w) = T (markedCuff j w)) :
    PositiveSatelliteBoundaryComparison p hp (preferredSmoothCuff p hp) := by
  let D := preferredSmoothCuff p hp
  let A := T.symm.trans T'
  have hA (j : Fin 3) (w : Circle) : A (T (markedCuff j w)) = T (markedCuff j w) := by
    change T' (T.symm (T (markedCuff j w))) = _
    rw [T.symm_apply_apply, hcuff]
  have hself (i : Fin 2) (w : Circle) :
      A (K.comparison.homeomorph (positiveSatelliteBoundaryMarking.cuff i.castSucc w)) =
        K.comparison.homeomorph (positiveSatelliteBoundaryMarking.cuff i.castSucc w) := by
    have he := K.self_collar i w 0
    rw [positiveSatelliteBoundaryMarking.cuffCollar_zero, mul_zero, Circle.exp_zero,
      one_mul, neg_zero] at he
    change K.comparison.homeomorph (positiveSatelliteBoundaryMarking.cuff i.castSucc w) =
      T (markedCuff (1-i).castSucc w⁻¹) at he
    rw [he]
    exact hA _ _
  refine ⟨K.comparison.homeomorph.trans A, ?_, ?_, ?_⟩
  · intro w
    change physicalBar p hp (A (K.comparison.homeomorph
      (positiveSatelliteBoundaryMarking.cuff 0 w))).val = _
    exact (congrArg (fun y : Boundary ↦ physicalBar p hp y.val) (hself 0 w)).trans
      (K.comparison.selfZero w)
  · intro w
    change physicalBar p hp (A (K.comparison.homeomorph
      (positiveSatelliteBoundaryMarking.cuff 1 w))).val = _
    exact (congrArg (fun y : Boundary ↦ physicalBar p hp y.val) (hself 1 w)).trans
      (K.comparison.selfOne w)
  · intro w
    change A (K.comparison.homeomorph (positiveSatelliteBoundaryMarking.cuff 2 w)) = _
    rw [K.comparison.external w, ← D.reversedStandardPhase_apply T hTc w]
    exact hA 2 _

set_option maxRecDepth 4096 in
/-- Given a reference cylinder `C`, a smooth diffeomorphism `c : Circle × ℝ ≃ₘ C.W` with zero
section `preferredSmoothCuff p hp`, an actual preferred bicollar comparison `K` with
`R ≤ C.L`, the physical exterior cuff equation `hTc` for `T`, pointwise agreement `hcuff` of
`T'` and `T` on all three marked cuffs, and containment `hW` of the transported closed
reference band in `C.W`, the postcomposed comparison `Q = K.postcomposeRimCorrection hTc hcuff`
induces an open embedding `E` of the open cuff buffer into `Circle × ℝ` with `E (w, 0) = (w, 0)`,
whose composite with `c` has range equal to the open band of `T'`, and whose closed band image
equals both the transported reference band and the closed band of `T'`
(Paper X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem exists_preferredTransition_commonSmoothCylinder_of_transportedBand
    (C : PreferredTransitionReferenceCylinder p hp T)
    (c : (Circle × ℝ) ≃ₘ⟮(𝓡 1).prod 𝓘(ℝ), 𝓡 2⟯ C.W)
    {R : ℝ} (K : ActualPreferredBicollarComparison p hp T R) (hRL : R ≤ C.L)
    (hc : ∀ w, (c (w, 0)).val = (preferredSmoothCuff p hp).toContinuousMap w)
    (hTc : ∀ w : Circle, physicalBar p hp (T (markedCuff 2 w)).val =
      (threeCuffs p hp longitudeWinding 1 2 (modelCuffPhase p hp longitudeWinding 2 w)).val)
    (hcuff : ∀ (j : Fin 3) (w : Circle), T' (markedCuff j w) = T (markedCuff j w))
    (hW : (T.symm.trans T') '' preferredTransitionAnnularBand T (-C.L) C.L ⊆ C.W) :
    let Q := K.postcomposeRimCorrection hTc hcuff
    ∃ E : preferredTransitionCuffBuffer C.L → Circle × ℝ,
      IsOpenEmbedding E ∧
      (∀ q : preferredTransitionCuffBuffer C.L,
        (c (E q)).val = Q.homeomorph (cuffInclusion 2 q.val)) ∧
      range (fun q ↦ (c (E q)).val) = T' '' preferredBicollarSupport C.L ∧
      (∀ (w : Circle) (h₀ : |(0 : ℝ)| < C.L), E ⟨(w, 0), h₀⟩ = (w, 0)) ∧
      preferredTransitionAnnularBand Q.homeomorph (-C.L) C.L =
        (T.symm.trans T') '' preferredTransitionAnnularBand T (-C.L) C.L ∧
      preferredTransitionAnnularBand Q.homeomorph (-C.L) C.L =
        preferredTransitionAnnularBand T' (-C.L) C.L := by
  let Q := K.postcomposeRimCorrection hTc hcuff
  have hQ : Q.homeomorph = K.comparison.homeomorph.trans (T.symm.trans T') := rfl
  obtain ⟨hQo, hAo⟩ :=
    combinedPreferredTransition_transportedOpenBand_of_le hRL K Q hQ
  obtain ⟨hQc, hAc⟩ :=
    combinedPreferredTransition_transportedClosedBand_of_le hRL K Q hQ
  let U := preferredTransitionCuffBuffer C.L
  let f : U → Boundary := fun q ↦ Q.homeomorph (cuffInclusion 2 q.val)
  have hf (q : U) : f q ∈ C.W := by
    apply hW
    rw [← hQc]
    exact ⟨q.val, ⟨mem_univ _, abs_le.mp (show |q.val.2| < C.L from q.property).le⟩, rfl⟩
  let g : U → C.W := (C.W : Set Boundary).codRestrict f hf
  let E : U → Circle × ℝ := c.symm ∘ g
  have hfOpen : IsOpenEmbedding f :=
    (Q.homeomorph.isOpenEmbedding.comp (isOpenEmbedding_cuffInclusion 2)).comp
      U.isOpen.isOpenEmbedding_subtypeVal
  have hgOpen : IsOpenEmbedding g := by
    refine ⟨hfOpen.isEmbedding.codRestrict _ _, ?_⟩
    change IsOpen (range ((C.W : Set Boundary).codRestrict f hf))
    rw [range_codRestrict]
    exact hfOpen.isOpen_range.preimage continuous_subtypeVal
  have hEeq (q : U) : (c (E q)).val = f q :=
    congrArg Subtype.val (c.apply_symm_apply (g q))
  have hRange : range f = Q.homeomorph '' preferredBicollarSupport C.L := by
    ext y
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨cuffInclusion 2 q.val, ⟨q.val, q.property, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      exact ⟨⟨q, hq⟩, rfl⟩
  refine ⟨E, c.symm.toHomeomorph.isOpenEmbedding.comp hgOpen, hEeq, ?_, ?_, hQc,
    hQc.trans hAc⟩
  · rw [show (fun q ↦ (c (E q)).val) = f from funext hEeq, hRange, hQo, hAo]
  · intro w h₀
    have he := Q.external w⁻¹
    change Q.homeomorph (markedCuff 2 (w⁻¹)⁻¹) = _ at he
    rw [inv_inv] at he
    exact c.injective (Subtype.ext ((hEeq ⟨(w, 0), h₀⟩).trans (he.trans (hc w).symm)))

end ExoticS4.KnotBar.Satellite
