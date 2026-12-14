import ExoticS4.Paper.Manifold.SatelliteActualPreferredBicollarComparison
import ExoticS4.Paper.Manifold.SatelliteExteriorSlabProtectsWalls
import ExoticS4.Paper.Manifold.SatellitePreferredTransitionBand
import ExoticS4.Paper.Manifold.SatelliteSmoothExternalCollar

/-!
# A smooth cylinder containing the closed reference band

The exact outer cuff of the rescaled comparison determines a smooth cylinder and
a closed reference band inside it before the rim correction is chosen. A rim
correction whose graph lies in a sufficiently small neighborhood of the diagonal
takes that same band into the cylinder (X, §2.2, lines 652–656, and §2.4,
lines 864–883).
-/

open TauCeti Set Topology TopologicalSpace Manifold
open scoped ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite

open MarkedSatellite StandardMarking BarAtlas CornerRounding CutPants DrilledTube

/-- The compact bar atlas for the strand exterior (X, §2.4, lines 864–883). -/
local instance referenceCylinderBarCharts (p : ℕ) (hp : Odd p) :
    ChartedSpace (EuclideanHalfSpace (2 + 1)) (Bar p hp) := barChartedSpace p hp

/-- The smooth structure of the compact bar (X, §2.4, lines 864–883). -/
local instance referenceCylinderBarManifold (p : ℕ) (hp : Odd p) :
    IsManifold (𝓡∂ (2 + 1)) ∞ (Bar p hp) := barIsManifold p hp

/-- The induced smooth boundary of the compact bar (X, §2.4, lines 864–883). -/
local instance referenceCylinderBoundaryManifold (p : ℕ) (hp : Odd p) :
    IsManifold (𝓡 2) ∞ ↥((𝓡∂ 3).boundary (Bar p hp)) :=
  isManifold_boundary (n := 2) (k := ∞) (Bar p hp)

private abbrev Boundary (p : ℕ) (hp : Odd p) := ↥((𝓡∂ 3).boundary (Bar p hp))
private abbrev Comparison (p : ℕ) (hp : Odd p) := MarkedSurface ≃ₜ Boundary p hp

/-- Given an open set containing the image of the marked outer cuff, a sufficiently narrow
open bicollar has image contained in that set (X, §2.2, lines 649–656, and §2.4,
lines 868–875). -/
private theorem exists_preferredBicollarSupport_image_subset {p : ℕ} {hp : Odd p}
    (T : Comparison p hp) {U : Set (Boundary p hp)} (hU : IsOpen U)
    (hzero : ∀ w : Circle, T (markedCuff 2 w) ∈ U) {r : ℝ} (hr : 0 < r) :
    ∃ R : ℝ, 0 < R ∧ R < r ∧ T '' preferredBicollarSupport R ⊆ U := by
  let f : Circle × ℝ → Boundary p hp := T ∘ cuffInclusion 2
  have hf : Continuous f := T.continuous.comp (isOpenEmbedding_cuffInclusion 2).continuous
  have hsub : (univ : Set Circle) ×ˢ ({0} : Set ℝ) ⊆ f ⁻¹' U := by
    rintro ⟨w, t⟩ ⟨_, ht⟩
    obtain rfl : t = 0 := mem_singleton_iff.mp ht
    exact hzero w
  obtain ⟨V, J, _, hJ, hV, h0, hVJ⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton (hU.preimage hf) hsub
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hJ 0 (h0 (by simp))
  let R := min (δ / 2) (r / 2)
  refine ⟨R, lt_min (half_pos hδ) (half_pos hr),
    (min_le_right _ _).trans_lt (half_lt_self hr), ?_⟩
  rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
  apply hVJ
  refine ⟨hV (mem_univ _), hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero]
  exact (show |q.2| < R from hq).trans ((min_le_left _ _).trans_lt (half_lt_self hδ))

/-- An open set containing the closed reference band for the comparison `T`. The existence
theorem chooses this open set as the image of a smooth cylinder
(X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
structure PreferredTransitionReferenceCylinder (p : ℕ) (hp : Odd p)
    (T : Comparison p hp) where
  /-- The open set containing the closed reference band. -/
  W : Opens (Boundary p hp)
  /-- The half-width of the closed reference band. -/
  L : ℝ
  /-- The closed reference band lies in the open set. -/
  closedBand_subset : preferredTransitionAnnularBand T (-L) L ⊆ W

set_option maxRecDepth 4096 in
/-- Given the exact marked cuff and outer collar formulas, choose a smooth cylinder with
the preferred cuff parametrization as its zero section. Its image contains the closed
reference band of half-width `L`, and the actual preferred bicollar comparison exists
for a smaller positive half-width `R` (X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem exists_preferredTransitionReferenceCylinder {p : ℕ} {hp : Odd p}
    (T : Comparison p hp)
    (hTc : ∀ (j : Fin 3) (w : Circle), physicalBar p hp (T (markedCuff j w)).val =
      (threeCuffs p hp longitudeWinding 1 j (modelCuffPhase p hp longitudeWinding j w)).val)
    (hTe : ∀ q : Circle × ℝ, physicalBar p hp (T (cuffInclusion 2 q)).val =
      (radialRescaledPhysicalBoundary p hp longitudeWinding 1
        (polarCollar p hp longitudeWinding 1 q)).val)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (C : PreferredTransitionReferenceCylinder p hp T)
      (c : (Circle × ℝ) ≃ₘ⟮(𝓡 1).prod 𝓘(ℝ), 𝓡 2⟯ C.W) (R : ℝ),
      0 < R ∧ R < C.L ∧ C.L < ε ∧
      (∀ w, (c (w, 0)).val = (preferredSmoothCuff p hp).toContinuousMap w) ∧
      Nonempty (ActualPreferredBicollarComparison p hp T R) := by
  let D := preferredSmoothCuff p hp
  obtain ⟨W, _, _, c, hc⟩ := exists_smooth_externalCollar_of_range p hp longitudeWinding
    D.toContinuousMap D.smooth D.range_toContinuousMap
    (protectedExteriorSlab p hp longitudeWinding).isOpen
    (smoothCuffSet_subset_protectedExteriorSlab p hp longitudeWinding)
  have hCW : smoothCuffSet p hp longitudeWinding ⊆ W := by
    rw [← D.range_toContinuousMap]
    rintro _ ⟨w, rfl⟩
    rw [← hc]
    exact (c (w, 0)).property
  have hzero (w : Circle) : T (markedCuff 2 w) ∈ W := by
    apply hCW
    change physicalBar p hp (T (markedCuff 2 w)).val ∈
      range (roundedCuff p hp longitudeWinding 1)
    rw [hTc]
    exact ⟨modelCuffPhase p hp longitudeWinding 2 w, rfl⟩
  obtain ⟨a, ha, haε, hthin⟩ := exists_preferredBicollarSupport_image_subset T W.isOpen hzero hε
  let L := a / 2
  let R := L / 2
  have hL : 0 < L := half_pos ha
  have hR : 0 < R := half_pos hL
  have hSW : preferredTransitionAnnularBand T (-L) L ⊆ W := by
    rintro _ ⟨q, hq, rfl⟩
    exact hthin ⟨_, ⟨q, (abs_le.mpr hq.2).trans_lt (half_lt_self ha), rfl⟩, rfl⟩
  exact ⟨⟨W, L, hSW⟩, c, R, hR, half_lt_self hL, (half_lt_self ha).trans haε, hc,
    nonempty_actualPreferredBicollarComparison_of_rescaled p hp T hTc hTe R hR⟩

/-- Given rim corrections satisfying `P` with graphs in arbitrarily small open neighborhoods
of the diagonal, one such correction takes the same compact closed reference band into
the open cylinder (X, §2.2, lines 652–656, and §2.4, lines 864–883). The predicate `P`
can retain the support condition of the correction. -/
theorem PreferredTransitionReferenceCylinder.exists_rimCorrection_image_closedBand_subset
    {p : ℕ} {hp : Odd p} {T : Comparison p hp} (C : PreferredTransitionReferenceCylinder p hp T)
    (P : Comparison p hp → Prop)
    (hsmall : ∀ U : Set (Boundary p hp × Boundary p hp), IsOpen U → diagonal (Boundary p hp) ⊆ U →
      ∃ T' : Comparison p hp, P T' ∧ ∀ y, (y, (T.symm.trans T') y) ∈ U) :
    ∃ T' : Comparison p hp, P T' ∧
      (T.symm.trans T') '' preferredTransitionAnnularBand T (-C.L) C.L ⊆ C.W := by
  let S := preferredTransitionAnnularBand T (-C.L) C.L
  let U := (Sᶜ ×ˢ (univ : Set (Boundary p hp))) ∪ (univ ×ˢ (C.W : Set (Boundary p hp)))
  have hS : IsClosed S := (isCompact_preferredTransitionAnnularBand T _ _).isClosed
  have hU : IsOpen U := (hS.isOpen_compl.prod isOpen_univ).union
    (isOpen_univ.prod C.W.isOpen)
  have hdiag : diagonal (Boundary p hp) ⊆ U := by
    rintro ⟨x, y⟩ (rfl : x = y)
    by_cases hx : x ∈ S
    · exact Or.inr ⟨mem_univ _, C.closedBand_subset hx⟩
    · exact Or.inl ⟨hx, mem_univ _⟩
  obtain ⟨T', hP, hgraph⟩ := hsmall U hU hdiag
  refine ⟨T', hP, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact (hgraph y).elim (fun h ↦ False.elim (h.1 hy)) And.right

end ExoticS4.KnotBar.Satellite
