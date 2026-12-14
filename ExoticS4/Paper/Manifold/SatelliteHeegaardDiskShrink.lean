import ExoticS4.Paper.Manifold.SatelliteTorusDiskMatching

/-! # Supported shrinking of the selected C7 lower disks

The two selected negative products have disjoint open disk neighborhoods
on the actual boundary torus. Shrinking their complete lower faces is a
preliminary boundary motion for X l.1445–1451. The upper faces remain the
original smooth disks on `Sigma_K` (X l.3421–3425).
-/

open Set Topology TauCeti Metric
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.BandDisk.CollarAbsorption

private def diskBall : C(ℂ, ball (0 : ℂ) 2) where
  toFun x := ⟨OpenPartialHomeomorph.univBall (0 : ℂ) 2 x,
    (OpenPartialHomeomorph.univBall_target (0 : ℂ) (by norm_num : (0 : ℝ) < 2)) ▸
      (OpenPartialHomeomorph.univBall (0 : ℂ) 2).map_source (by simp)⟩
  continuous_toFun := (OpenPartialHomeomorph.continuous_univBall _ _).subtype_mk _

private theorem diskBall_embedding : IsEmbedding diskBall :=
  ((OpenPartialHomeomorph.univBall (0 : ℂ) 2).isOpenEmbedding (by simp)).isEmbedding.codRestrict _ _

private theorem diskBall_surjective : Function.Surjective diskBall :=
  fun z ↦ ⟨(OpenPartialHomeomorph.univBall (0 : ℂ) 2).symm z,
    Subtype.ext ((OpenPartialHomeomorph.univBall (0 : ℂ) 2).right_inv
      (OpenPartialHomeomorph.ball_subset_univBall_target _ _ z.property))⟩

variable (p : ℕ) (hp : Odd p) {g : ℕ}
  (S : RelativeHeegaardSplitting (Exterior p hp) 1 g)

/-- The selected lower disk in the original meridian and longitude torus
coordinates (X l.1445–1451). -/
def selectedLowerDisk (i : Fin 2) : C(closedBall (0 : ℂ) 1, Circle × Circle) :=
  (ExteriorAtlas.boundaryTorus p hp).symm.toContinuousMap.comp (S.surfaceDiskBoundary i)

/-- Euclidean coordinates on an enlarged neighborhood of the entire
selected lower disk. These coordinates need only be topological
(X l.1445–1451). -/
def selectedLowerDiskCoordinates (i : Fin 2) : C(ℂ, Circle × Circle) :=
  (ExteriorAtlas.boundaryTorus p hp).symm.toContinuousMap.comp
    (S.uncutSurfaceBoundary.comp ((S.surfaceDiskExtension i).comp diskBall))

/-- The enlarged coordinates are open embeddings of the plane into the
explicit torus, by invariance of domain (X l.1445–1451). -/
theorem selectedLowerDiskCoordinates_open (i : Fin 2) :
    IsOpenEmbedding (selectedLowerDiskCoordinates p hp S i) :=
  letI := torusChartedSpace
  (selectedLowerDiskCoordinates p hp S i).continuous.isOpenEmbedding_of_injective
    ((ExteriorAtlas.boundaryTorus p hp).symm.injective.comp
      (S.uncutSurfaceBoundary_embedding.injective.comp
        ((S.surfaceDiskExtension_embedding i).injective.comp diskBall_embedding.injective)))
    (E := ℂ) (F := EuclideanSpace ℝ (Fin 2)) (by simp)

/-- The two enlarged lower-disk neighborhoods are disjoint on the
original boundary torus (X l.1445–1451). -/
theorem selectedLowerDiskCoordinates_disjoint : Pairwise fun i j ↦
    Disjoint (range (selectedLowerDiskCoordinates p hp S i))
      (range (selectedLowerDiskCoordinates p hp S j)) :=
  fun _i _j hij ↦ disjoint_range_iff.mpr fun x y h ↦
    disjoint_range_iff.mp (S.surfaceDiskExtension_disjoint hij) (diskBall x) (diskBall y)
      (S.uncutSurfaceBoundary_embedding.injective
        ((ExteriorAtlas.boundaryTorus p hp).symm.injective h))

/-- Each complete selected lower disk lies in its enlarged Euclidean
open neighborhood, including its boundary circle (X l.1445–1451). -/
theorem selectedLowerDisk_subset_coordinates (i : Fin 2) :
    range (selectedLowerDisk p hp S i) ⊆ range (selectedLowerDiskCoordinates p hp S i) :=
  fun _ ⟨z, hz⟩ ↦
    let z' : ball (0 : ℂ) 2 := ⟨z.val, (closedBall_subset_ball (by norm_num)) z.property⟩
    let ⟨x, hx⟩ := diskBall_surjective z'
    ⟨x, (congrArg (fun y ↦ (ExteriorAtlas.boundaryTorus p hp).symm
      (S.uncutSurfaceBoundary (S.surfaceDiskExtension i y))) hx).trans hz⟩

/-- The coordinate origin is the selected disk center, with its
parametrization unchanged (X l.1445–1451). -/
@[simp] theorem selectedLowerDiskCoordinates_zero (i : Fin 2) :
    selectedLowerDiskCoordinates p hp S i 0 =
      selectedLowerDisk p hp S i ⟨0, by simp⟩ := by
  simp [selectedLowerDiskCoordinates, selectedLowerDisk, diskBall,
    RelativeHeegaardSplitting.surfaceDiskBoundary,
    RelativeHeegaardSplitting.surfaceDiskExtension, RelativeHeegaardSplitting.surfaceDisk]

/-- Shrink both complete selected lower disks into independently
prescribed open neighborhoods of their centers. The motion is supported
in two disjoint enlarged lower-disk neighborhoods (X l.1445–1451). -/
theorem exists_selectedLowerDisksShrink {U₀ U₁ : Set (Circle × Circle)}
    (hU₀ : IsOpen U₀) (hU₁ : IsOpen U₁)
    (h₀ : selectedLowerDisk p hp S 0 ⟨0, by simp⟩ ∈ U₀)
    (h₁ : selectedLowerDisk p hp S 1 ⟨0, by simp⟩ ∈ U₁) :
    ∃ Φ : AmbientIsotopy (Circle × Circle),
      Φ.final '' range (selectedLowerDisk p hp S 0) ⊆ U₀ ∧
      Φ.final '' range (selectedLowerDisk p hp S 1) ⊆ U₁ ∧
      ∀ t x, x ∉ range (selectedLowerDiskCoordinates p hp S 0) ∪
          range (selectedLowerDiskCoordinates p hp S 1) → Φ.toContinuousMap (t, x) = x :=
  exists_torusTwoDiskShrink (selectedLowerDiskCoordinates_open p hp S 0)
    (selectedLowerDiskCoordinates_open p hp S 1)
    (selectedLowerDiskCoordinates_disjoint p hp S (by decide : (0 : Fin 2) ≠ 1))
    (isCompact_range (selectedLowerDisk p hp S 0).continuous)
    (isCompact_range (selectedLowerDisk p hp S 1).continuous)
    (selectedLowerDisk_subset_coordinates p hp S 0)
    (selectedLowerDisk_subset_coordinates p hp S 1) hU₀ hU₁
    (by simpa only [selectedLowerDiskCoordinates_zero] using h₀)
    (by simpa only [selectedLowerDiskCoordinates_zero] using h₁)

/-- Using the inverse boundary motion in the complement comparison
moves a lower product face by the forward shrinking map, pointwise on
the whole closed disk (X l.1445–1451). -/
theorem surfaceDiskProductAfterShrink_lower (Φ : AmbientIsotopy (Circle × Circle))
    (i : Fin 2) (z : closedBall (0 : ℂ) 1) :
    relativeCutComplementHomeomorph p hp S
      (surfaceDiskProductAfterBoundaryIsotopy p hp S Φ.symm i (z, 0)) =
      knotBoundary p hp (Φ.final (selectedLowerDisk p hp S i z)) := by
  apply (relativeBoundaryIsotopyHomeomorph p hp S Φ.symm).injective
  change cutComplementHomeomorphAfterBoundaryIsotopy p hp S Φ.symm
    (surfaceDiskProductAfterBoundaryIsotopy p hp S Φ.symm i (z, 0)) = _
  rw [surfaceDiskProductAfterBoundaryIsotopy_zero, Homeomorph.apply_symm_apply,
    relativeBoundaryIsotopyHomeomorph_boundary, Φ.symm_final_final]
  exact (congrArg Subtype.val ((ExteriorAtlas.boundaryTorus p hp).apply_symm_apply
    (S.surfaceDiskBoundary i z))).symm

end ExoticS4.KnotBar.Satellite.MarkedSatellite.BandDisk.CollarAbsorption
