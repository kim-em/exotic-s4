import ExoticS4.Paper.Manifold.PlanarHandlebodyWallLevelWords
import TauCeti.Geometry.Manifold.ContMDiff.Curve

/-! # The boundary after cutting only the inner wall circles

For the opposite-side construction at X 1489–1496, the outer wall is retained.
It joins the upper and lower planar regions after all inner wall cores have
been removed. Thus this cut has one component, unlike the cut along every
wall core. This does not yet parametrize its complementary pants.
-/

open TauCeti Set Topology Function
open scoped Manifold ContDiff

noncomputable section
namespace ExoticS4.KnotBar.PlanarHandlebody

/-- Remove the inner wall cores, retaining the outer wall (X 1489–1496). -/
def innerWallComplement (g : ℕ) : Set (Boundary g) :=
  (⋃ i : Fin g, range (wallCoreCircle (some i)))ᶜ

/-- The retained outer wall is a closed annulus (X 1489–1496). -/
def outerWall (g : ℕ) : Set (Boundary g) :=
  range (closedWall (none : WallLabel g))

/-- The outer wall is disjoint from every removed inner core
(X 1489–1496). -/
theorem outerWall_disjoint_innerCore {g : ℕ} (i : Fin g) :
    Disjoint (outerWall g) (range (wallCoreCircle (some i))) :=
  disjoint_left.mpr fun _ ⟨q, hq⟩ ⟨u, hu⟩ =>
    wallPoint_ne (by simp) q.1 u
      (congrArg (fun x : Boundary g => x.val.val.1) (hq.trans hu.symm))

/-- The cut complement consists of the two open planar regions and the
retained outer wall, with their actual coordinates (X 1489–1496). -/
theorem innerWallComplement_eq (g : ℕ) :
    innerWallComplement g =
      (upperBoundaryPiece g ∪ outerWall g) ∪ lowerBoundaryPiece g := by
  ext x
  simp only [innerWallComplement, mem_compl_iff, mem_iUnion, mem_union,
    upperBoundaryPiece, lowerBoundaryPiece, mem_ofPred_eq]
  constructor
  · intro h
    by_cases ht : x.val.val.2 = 0
    · obtain ⟨i, hi⟩ := mem_iUnion.mp ((Set.ext_iff.mp (wallCores_exhaust g) x).mpr ht)
      cases i with
      | none => exact hi.elim fun u hu => Or.inl (Or.inr ⟨(u, ⟨0, by norm_num⟩), hu⟩)
      | some i => exact (h ⟨i, hi⟩).elim
    · exact (lt_or_gt_of_ne ht).elim Or.inr (fun ht => Or.inl (Or.inl ht))
  · rintro ((hp | ho) | hn) ⟨i, hi⟩
    · exact hp.ne' ((mem_range_wallCoreCircle_iff _ x).mp hi).2
    · exact disjoint_left.mp (outerWall_disjoint_innerCore i) ho hi
    · exact hn.ne ((mem_range_wallCoreCircle_iff _ x).mp hi).2

/-- Cutting only the inner cores leaves one component: both planar faces
remain joined through the outer wall (X 1489–1496). -/
theorem isPathConnected_innerWallComplement (g : ℕ) :
    IsPathConnected (innerWallComplement g) := by
  rw [innerWallComplement_eq]
  let : PathConnectedSpace WallInterval :=
    isPathConnected_iff_pathConnectedSpace.mp
      ((convex_Icc (-1 : ℝ) 1).isPathConnected ⟨0, by norm_num⟩)
  have ho : IsPathConnected (outerWall g) :=
    isPathConnected_range (closedWall_continuous (none : WallLabel g))
  refine ((isPathConnected_iff_pathConnectedSpace.mpr inferInstance).union ho ?_).union
    (isPathConnected_iff_pathConnectedSpace.mpr inferInstance) ?_
  · exact ⟨closedWall (none : WallLabel g) (1, ⟨1, by norm_num⟩),
      (show (0 : ℝ) < 1 from zero_lt_one), ⟨(1, ⟨1, by norm_num⟩), rfl⟩⟩
  · exact ⟨closedWall (none : WallLabel g) (1, ⟨-1, by norm_num⟩),
      Or.inr ⟨(1, ⟨-1, by norm_num⟩), rfl⟩, (show (-1 : ℝ) < 0 from neg_one_lt_zero)⟩

/-- The inner-core complement is open in the actual smooth boundary
(X 1489–1496). -/
theorem isOpen_innerWallComplement (g : ℕ) : IsOpen (innerWallComplement g) :=
  isOpen_compl_iff.mpr (isClosed_iUnion_of_finite fun i =>
    (wallCoreCircle_isClosedEmbedding (some i)).isClosed_range)

/-- Every nonzero wall parallel avoids all the removed cores
(X 1489–1496). -/
theorem wallLevelCircle_mem_innerWallComplement {g : ℕ} (i : WallLabel g)
    {s : ℝ} (hs : s ≠ 0) (u : Circle) :
    wallLevelCircle i s u ∈ innerWallComplement g := by
  simp only [innerWallComplement, mem_compl_iff, mem_iUnion]
  rintro ⟨j, v, hv⟩
  exact disjoint_left.mp (wallLevelCircles_disjoint
    (show (i, s) ≠ (some j, 0) from fun h => hs (congrArg Prod.snd h)))
      ⟨u, rfl⟩ ⟨v, (wallCollar_zero (some j) v).trans hv⟩

attribute [local instance] isManifold_boundary

/-- Points in the cut complement can be joined by smooth curves avoiding
all inner cores, constant beyond both endpoints (X 1489–1496). This does
not assert that the curve is embedded or has a prescribed relative class. -/
theorem exists_smooth_curve_innerWallComplement {g : ℕ} {x y : Boundary g}
    (hx : x ∈ innerWallComplement g) (hy : y ∈ innerWallComplement g) :
    ∃ γ : ℝ → Boundary g, ContMDiff 𝓘(ℝ) (𝓡 2) ∞ γ ∧
      (∀ t ≤ 0, γ t = x) ∧ (∀ t, 1 ≤ t → γ t = y) ∧
      ∀ t, γ t ∈ innerWallComplement g := by
  let U : TopologicalSpace.Opens (Boundary g) :=
    ⟨innerWallComplement g, isOpen_innerWallComplement g⟩
  let : PathConnectedSpace U :=
    isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_innerWallComplement g)
  obtain ⟨γ, hγ, h₀, h₁⟩ :=
    TauCeti.exists_contMDiff_curve (I := (𝓡 2)) (n := (⊤ : ℕ∞)) (⟨x, hx⟩ : U) ⟨y, hy⟩
  exact ⟨fun t => (γ t).val, contMDiff_subtypeVal.comp hγ,
    fun t ht => congrArg Subtype.val (h₀ t ht),
    fun t ht => congrArg Subtype.val (h₁ t ht), fun t => (γ t).property⟩

/-- A smooth connecting curve from the positive side of one wall to the
negative side of another stays in the cut complement (X 1489–1496).
The endpoints have actual heights `1/2` and `-1/2` by
`wallHeightParam_sign`. Embedded bands and their relative classes remain
separate requirements. -/
theorem exists_smooth_curve_oppositeWallLevels {g : ℕ} (i j : WallLabel g)
    (u v : Circle) :
    ∃ γ : ℝ → Boundary g, ContMDiff 𝓘(ℝ) (𝓡 2) ∞ γ ∧
      (∀ t ≤ 0, γ t = wallLevelCircle i 1 u) ∧
      (∀ t, 1 ≤ t → γ t = wallLevelCircle j (-1) v) ∧
      ∀ t, γ t ∈ innerWallComplement g :=
  exists_smooth_curve_innerWallComplement
    (wallLevelCircle_mem_innerWallComplement i (by norm_num) u)
    (wallLevelCircle_mem_innerWallComplement j (by norm_num) v)

end ExoticS4.KnotBar.PlanarHandlebody
