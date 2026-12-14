import ExoticS4.Paper.Manifold.SatelliteActualFourRimPhysicalSupport
import ExoticS4.Paper.Manifold.SatelliteActualSameRimWitnessSmoothOuterLevels
import ExoticS4.Paper.Manifold.SatellitePreferredTransitionAnnularSide
import ExoticS4.Paper.Manifold.SatellitePreferredTransitionNarrowCenterGerms

/-!
# The actual preferred transition in the rim-corrected boundary

The self-smoothed reference comparison determines a common smooth cylinder
before the four rounded rim corrections are chosen. The resulting comparison
has a narrow exact preferred collar and smooth local inverses at the two
actual outer levels (X, §2.2, lines 652–656, and §2.4, lines 864–883).
-/

open TauCeti Set Topology TopologicalSpace Manifold
open scoped unitInterval ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite

open MarkedSatellite StandardMarking BarAtlas CornerRounding CutPants DrilledTube

/-- The compact bar atlas used by its intrinsic boundary (X, §2.4, lines 861–867). -/
local instance actualPreferredTransitionBarCharts (p : ℕ) (hp : Odd p) :
    ChartedSpace (EuclideanHalfSpace (2 + 1)) (Bar p hp) := barChartedSpace p hp

/-- The smooth structure of the compact bar (X, §2.4, lines 864–883). -/
local instance actualPreferredTransitionBarManifold (p : ℕ) (hp : Odd p) :
    IsManifold (𝓡∂ (2 + 1)) ∞ (Bar p hp) := barIsManifold p hp

/-- The induced smooth boundary of the compact bar (X, §2.4, lines 864–883). -/
local instance actualPreferredTransitionBoundaryManifold (p : ℕ) (hp : Odd p) :
    IsManifold (𝓡 2) ∞ ↥((𝓡∂ 3).boundary (Bar p hp)) :=
  isManifold_boundary (n := 2) (k := ∞) (Bar p hp)

private abbrev Boundary (p : ℕ) (hp : Odd p) := ↥((𝓡∂ 3).boundary (Bar p hp))
private abbrev Comparison (p : ℕ) (hp : Odd p) := MarkedSurface ≃ₜ Boundary p hp

/-- A reference cylinder with its chosen diffeomorphism and preferred bicollar
(X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
structure ActualPreferredTransitionReferenceCylinder (p : ℕ) (hp : Odd p)
    (T : Comparison p hp) extends PreferredTransitionReferenceCylinder p hp T where
  /-- The smooth cylinder parametrization. -/
  c : (Circle × ℝ) ≃ₘ⟮(𝓡 1).prod 𝓘(ℝ), 𝓡 2⟯ W
  /-- The half-width of the exterior band used for the preferred replacement. -/
  R : ℝ
  /-- The preferred replacement of the original comparison. -/
  K : ActualPreferredBicollarComparison p hp T R
  /-- The replacement band lies strictly within the closed reference band. -/
  radius_lt : R < L

/-- The replacement band has positive half-width
(X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem ActualPreferredTransitionReferenceCylinder.radius_pos {p : ℕ} {hp : Odd p}
    {T : Comparison p hp} (C : ActualPreferredTransitionReferenceCylinder p hp T) : 0 < C.R := by
  linarith [C.K.radius_pos, C.K.radius_lt]

/-- The actual preferred transition, with the rim-corrected reference and
the exact preferred collar in the common smooth cylinder
(X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
structure ActualPreferredTransitionWitness (p : ℕ) (hp : Odd p) where
  /-- The rescaled boundary comparison with the smooth self bands. -/
  T : Comparison p hp
  /-- The same comparison after the four rounded rim corrections. -/
  T' : Comparison p hp
  /-- The compact union of the four closed rim rectangles in the intrinsic boundary. -/
  F : Set (Boundary p hp)
  /-- The common smooth cylinder and the preferred replacement of the reference. -/
  reference : ActualPreferredTransitionReferenceCylinder p hp T
  /-- The rim correction and preferred replacement composed with the exact positive marking. -/
  Q : PositiveSatelliteBoundaryComparison p hp (preferredSmoothCuff p hp)
  /-- Coordinates of the actual open buffer in the common smooth cylinder. -/
  E : preferredTransitionCuffBuffer reference.L → Circle × ℝ
  /-- Half-width of the closed strip with the exact preferred collar formula. -/
  η : ℝ
  /-- The induced boundary homeomorphism of the rim correction acts on the preferred comparison. -/
  hQ : Q.homeomorph = reference.K.comparison.homeomorph.trans (T.symm.trans T')
  /-- The rim support is compact. -/
  hF : IsCompact F
  /-- The correction fixes the reference wherever its image misses the rim support. -/
  hfix : EqOn T' T (T ⁻¹' F)ᶜ
  /-- The buffer coordinates form an open embedding. -/
  hE : IsOpenEmbedding E
  /-- The buffer coordinates give the exact combined comparison in the common cylinder. -/
  hEeq : ∀ q : preferredTransitionCuffBuffer reference.L,
    (reference.c (E q)).val = Q.homeomorph (cuffInclusion 2 q.val)
  /-- The buffer coordinates fix the preferred zero section pointwise. -/
  hE₀ : ∀ (w : Circle) (h₀ : |(0 : ℝ)| < reference.L), E ⟨(w, 0), h₀⟩ = (w, 0)
  /-- The exact closed strip has positive width below the preferred collar radius. -/
  hη : η ∈ Ioo (0 : ℝ) reference.K.radius
  /-- The closed strip in the preferred collar avoids the rim support. -/
  hmiss : ∀ (w : Circle) (t : ℝ), |t| ≤ η → (reference.K.collar (w, t)).val ∉ F
  /-- The combined comparison has the exact signed collar formula on the closed strip. -/
  hext : ∀ (w : Circle) (t : ℝ), |t| ≤ η →
    Q.homeomorph (positiveSatelliteBoundaryMarking.cuffCollar 2 (w, t)) =
      (reference.K.collar (w, -t)).val
  /-- The rim-corrected comparison has smooth local inverses at both signed outer levels. -/
  hLocal : ∀ q : Circle × ℝ, |q.2| = reference.R →
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ T' (cuffInclusion 2 q)
  /-- The rim-corrected failure locus lies in its closed exterior band. -/
  hRes : positiveBoundaryNonsmoothLocus p hp T' ⊆
    preferredTransitionAnnularBand T' (-reference.R) reference.R

/-- Both signed outer levels have an open neighborhood on which the combined
comparison has the rim-corrected germ (X, §2.2, lines 652–656, and §2.4,
lines 864–883). -/
theorem ActualPreferredTransitionWitness.outerGerms {p : ℕ} {hp : Odd p}
    (A : ActualPreferredTransitionWitness p hp) :
    ∃ Uo : Opens (Boundary p hp),
      (∀ q : Circle × ℝ, |q.2| = A.reference.R → A.T' (cuffInclusion 2 q) ∈ Uo) ∧
      ∀ y ∈ Uo, BoundaryComparisonGermEq A.Q.homeomorph A.T' y :=
  combinedPreferredTransition_exists_correctedOuterGerms
    A.reference.K A.Q A.hQ

/-- The combined comparison retains the preferred germ off the rim support,
the rim-corrected germ off the transported preferred support, and the original
reference germ off both supports (X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem ActualPreferredTransitionWitness.germs {p : ℕ} {hp : Odd p}
    (A : ActualPreferredTransitionWitness p hp) :
    (∀ y ∉ A.F, BoundaryComparisonGermEq A.Q.homeomorph A.reference.K.comparison.homeomorph y) ∧
    (∀ y, (A.T.symm.trans A.T').symm y ∉ A.reference.K.transitionSupport →
      BoundaryComparisonGermEq A.Q.homeomorph A.T' y) ∧
    ∀ y ∉ A.F ∪ A.reference.K.transitionSupport, BoundaryComparisonGermEq A.Q.homeomorph A.T y := by
  let J := A.T.symm.trans A.T'
  let B : Comparison p hp := A.reference.K.comparison.homeomorph
  have hpreferred (y : Boundary p hp) (hy : y ∉ A.F) :
      BoundaryComparisonGermEq A.Q.homeomorph B y := by
    apply comparisonGermEq_of_agreement_on_open A.Q.homeomorph B
      (A.hF.isClosed.isOpen_compl.preimage B.continuous)
    · intro x hx
      change A.Q.homeomorph x = B x
      rw [A.hQ]
      change A.T' (A.T.symm (B x)) = B x
      change B x ∉ A.F at hx
      have hx' : A.T.symm (B x) ∈ (A.T ⁻¹' A.F)ᶜ := by
        simpa only [mem_compl_iff, mem_preimage, A.T.apply_symm_apply] using hx
      rw [A.hfix hx', A.T.apply_symm_apply]
    · change B (B.symm y) ∉ A.F
      rwa [B.apply_symm_apply]
  refine ⟨hpreferred, ?_, ?_⟩
  · intro y hy
    have hT : A.T.trans J = A.T' := by
      apply Homeomorph.ext
      intro x
      exact congrArg A.T' (A.T.symm_apply_apply x)
    obtain ⟨hpre, hEq⟩ := A.reference.K.germ_of_not_mem_transitionSupport hy
    have hgerm : BoundaryComparisonGermEq (B.trans J) (A.T.trans J) y := by
      refine ⟨hpre, ?_⟩
      filter_upwards [hEq] with x hx
      exact congrArg J hx
    rw [hT] at hgerm
    exact A.hQ.symm ▸ hgerm
  · intro y hy
    have hQB := hpreferred y (fun h ↦ hy (Or.inl h))
    have hBT := A.reference.K.germ_of_not_mem_transitionSupport (fun h ↦ hy (Or.inr h))
    refine ⟨hQB.1.trans hBT.1, hQB.2.trans ?_⟩
    rw [hQB.1]
    exact hBT.2

set_option maxRecDepth 4096 in
/-- Choose one smooth cylinder and one four-rim correction with the prescribed
depth bound. The same witness gives the exact open and closed bands in the
cylinder and smooth local inverses for its coordinates on the exact central
strip (X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem exists_actualPreferredTransitionWitness_with_buffer
    (p : ℕ) (hp : Odd p) {δ : Fin 2 → ℝ} (hδ : ∀ i, δ i ∈ Ioo (0 : ℝ) 1)
    {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    ∃ A : ActualPreferredTransitionWitness p hp, A.reference.L < ε ∧
      (∀ w, (A.reference.c (w, 0)).val = (preferredSmoothCuff p hp).toContinuousMap w) ∧
      range (fun q ↦ (A.reference.c (A.E q)).val) = A.T' '' preferredBicollarSupport A.reference.L ∧
      preferredTransitionAnnularBand A.Q.homeomorph (-A.reference.L) A.reference.L =
        (A.T.symm.trans A.T') '' preferredTransitionAnnularBand A.T (-A.reference.L) A.reference.L ∧
      preferredTransitionAnnularBand A.Q.homeomorph (-A.reference.L) A.reference.L =
        preferredTransitionAnnularBand A.T' (-A.reference.L) A.reference.L ∧
      preferredTransitionAnnularBand A.T' (-A.reference.L) A.reference.L ⊆ A.reference.W ∧
      A.η < A.reference.L ∧
      ∀ q : preferredTransitionCuffBuffer A.reference.L, |q.val.2| ≤ A.η →
        (A.reference.c (A.E q)).val = (A.reference.K.collar (q.val.1⁻¹, q.val.2)).val ∧
        IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ)) ((𝓡 1).prod 𝓘(ℝ)) ∞ A.E q := by
  obtain ⟨ρ, hρ, P, hP, hstandard⟩ :=
    exists_intrinsicRadialRescaledStandardBoundary_selfBands p hp longitudeWinding
  obtain ⟨M, hM, hM_cuff, hM_outer, hband⟩ := hstandard 1
  let S := intrinsicSmoothSelfBandCorrection hδ hρ
  let T := S.trans M
  have hTc (j : Fin 3) (w : Circle) :
      physicalBar p hp (T (markedCuff j w)).val =
        (threeCuffs p hp longitudeWinding 1 j (modelCuffPhase p hp longitudeWinding j w)).val := by
    change physicalBar p hp (M (S (markedCuff j w))).val = _
    rw [intrinsicSmoothSelfBandCorrection_markedCuff, hM_cuff]
  have hTe (q : Circle × ℝ) :
      physicalBar p hp (T (cuffInclusion 2 q)).val =
        (radialRescaledPhysicalBoundary p hp longitudeWinding 1
          (polarCollar p hp longitudeWinding 1 q)).val := by
    change physicalBar p hp (M (S (cuffInclusion 2 q))).val = _
    rw [intrinsicSmoothSelfBandCorrection_external, hM_outer]
  obtain ⟨C, c, R, hR, hRL, hL, hc, ⟨K⟩⟩ :=
    exists_preferredTransitionReferenceCylinder T hTc hTe hε
  let reference : ActualPreferredTransitionReferenceCylinder p hp T := ⟨C, c, R, K, hRL⟩
  let B : Set (Circle × ℝ) := univ ×ˢ Icc (-C.L) C.L
  have hB : IsCompact B := isCompact_univ.prod isCompact_Icc
  obtain ⟨_, _, A, _, _, hA, _, _, _, _, _, _, hcuff', _, _, _, _, _, hfailure, _, _,
      hbuffer, _, _, hlevels⟩ :=
    exists_actual_four_rounded_rim_comparison_at_fixed_outer_levels_with_small_displacement
      p hp longitudeWinding P hP M hM hM_cuff hM_outer hband hδ reference.radius_pos hr
      hB C.W.isOpen (V := univ) isOpen_univ (fun _ ↦ mem_univ _) C.closedBand_subset
  let T' := S.trans A.homeomorph
  let f : Boundary p hp → physicalExterior p hp := fun y ↦ physicalBar p hp y.val
  let F := f ⁻¹' A.physicalRimSupport
  obtain ⟨hFphysical, hdisjoint, hfix⟩ :=
    A.physicalRimSupport_compact_disjoint_eqOn hA (hR := hρ) hδ
  have hf : IsEmbedding f := (physicalBar p hp).isEmbedding.comp IsEmbedding.subtypeVal
  have hF : IsCompact F := hf.isInducing.isCompact_preimage' hFphysical (by
    intro y hy
    obtain ⟨i, hi⟩ := mem_iUnion.mp hy
    exact image_subset_range _ _ hi)
  have hcuff (j : Fin 3) (w : Circle) : T' (markedCuff j w) = T (markedCuff j w) :=
    hf.injective ((hcuff' j w).trans (hTc j w).symm)
  let Q := K.postcomposeRimCorrection (hTc 2) hcuff
  have hQ : Q.homeomorph = K.comparison.homeomorph.trans (T.symm.trans T') := rfl
  have hW : (T.symm.trans T') '' preferredTransitionAnnularBand T (-C.L) C.L ⊆ C.W := by
    rw [(combinedPreferredTransition_transportedClosedBand_of_le reference.radius_lt.le K Q hQ).2]
    exact hbuffer
  obtain ⟨E, hE, hEeq, hRange, hE₀, hClosed, hClosed'⟩ :=
    exists_preferredTransition_commonSmoothCylinder_of_transportedBand C c K hRL.le hc
      (hTc 2) hcuff hW
  obtain ⟨η, hη, hηK, hηL, hmiss, hext, hCenter⟩ :=
    combinedPreferredTransition_exists_exactCenter_of_compact_rimSupport C c K hRL.le Q hQ
      hFphysical hdisjoint hfix E hE hEeq
  have hLocal (q : Circle × ℝ) (hq : |q.2| = R) :
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ T' (cuffInclusion 2 q) := by
    rcases q with ⟨w, t⟩
    change |t| = R at hq
    rcases (abs_eq hR.le).mp hq with rfl | rfl
    · exact (hlevels w).2.2
    · exact (hlevels w).1.2
  have hRes : positiveBoundaryNonsmoothLocus p hp T' ⊆
      preferredTransitionAnnularBand T' (-R) R := by
    intro y hy
    obtain ⟨_, ⟨q, hq, rfl⟩, rfl⟩ := hfailure hy
    exact ⟨q, ⟨mem_univ _, abs_le.mp (show |q.2| < R from hq).le⟩, rfl⟩
  let A : ActualPreferredTransitionWitness p hp :=
    ⟨T, T', F, reference, Q, E, η, hQ, hF, hfix, hE, hEeq, hE₀, ⟨hη, hηK⟩,
      hmiss, hext, hLocal, hRes⟩
  exact ⟨A, hL, hc, hRange, hClosed, hClosed', hbuffer, hηL, hCenter⟩

/-- Choose the preferred collar and common cylinder from the self-smoothed
reference, then choose the four rounded rim corrections within the prescribed
depth bound so that the closed buffer stays inside that cylinder. The same
correction yields the exact preferred strip and smooth actual outer levels
(X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem exists_actualPreferredTransitionWitness
    (p : ℕ) (hp : Odd p) {δ : Fin 2 → ℝ} (hδ : ∀ i, δ i ∈ Ioo (0 : ℝ) 1)
    {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    ∃ A : ActualPreferredTransitionWitness p hp, A.reference.L < ε := by
  obtain ⟨A, hL, _⟩ := exists_actualPreferredTransitionWitness_with_buffer p hp hδ hr hε
  exact ⟨A, hL⟩

end ExoticS4.KnotBar.Satellite
