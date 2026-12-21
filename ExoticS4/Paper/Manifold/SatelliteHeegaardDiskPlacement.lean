import ExoticS4.Paper.Manifold.SatelliteHeegaardDiskShrink
import TauCeti.Topology.Homotopy.Isotopy.Homogeneity

/-! # Placing the selected lower disks inside the C7 handle feet

Move the two selected lower disk centers on the boundary torus, then
shrink the complete disks in disjoint neighborhoods. The result places
each selected lower disk inside its corresponding actual absorbed handle
foot (X l.1445–1451). Equality of the two complete disks is a further step.
-/

open Set Topology TauCeti Metric
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.BandDisk.CollarAbsorption

private def squareInterior : C(ℂ, I × I) :=
  ⟨fun z ↦ (unitInterval.sigmoid z.re, unitInterval.sigmoid z.im), by fun_prop⟩

private theorem squareInterior_injective : Function.Injective squareInterior :=
  fun _ _ h ↦ Complex.ext
    (unitInterval.sigmoid_injective (congrArg Prod.fst h))
    (unitInterval.sigmoid_injective (congrArg Prod.snd h))

/-- Coordinates on an open subset of each actual absorbed foot. Every
point has both square parameters strictly between zero and one
(X l.1445–1451). -/
def absorbedFootInteriorCoordinates (i : Fin 2) : C(ℂ, Circle × Circle) :=
  (absorbedFootBoundary i).comp squareInterior

variable (p : ℕ) (hp : Odd p)

include p hp in
/-- The actual feet contain open disks on the original boundary torus,
proved from their explicit product coordinates and invariance of domain
(X l.1445–1451). -/
theorem absorbedFootInteriorCoordinates_open (i : Fin 2) :
    IsOpenEmbedding (absorbedFootInteriorCoordinates i) :=
  letI := torusChartedSpace
  (absorbedFootInteriorCoordinates i).continuous.isOpenEmbedding_of_injective
    ((absorbedFootBoundary_closed p hp i).injective.comp squareInterior_injective)
    (E := ℂ) (F := EuclideanSpace ℝ (Fin 2)) (by simp)

/-- These open coordinate disks are contained in their corresponding
complete actual handle feet (X l.1445–1451). -/
theorem absorbedFootInteriorCoordinates_subset (i : Fin 2) :
    range (absorbedFootInteriorCoordinates i) ⊆ range (absorbedFootBoundary i) :=
  fun _ ⟨z, hz⟩ ↦ ⟨squareInterior z, hz⟩

include p hp in
/-- The open coordinate disk lies in the torus interior of the complete
actual foot, so placement keeps the entire closed lower disk away
from the foot boundary (X l.1445–1451). -/
theorem absorbedFootInteriorCoordinates_subset_interior (i : Fin 2) :
    range (absorbedFootInteriorCoordinates i) ⊆ interior (range (absorbedFootBoundary i)) :=
  interior_maximal (absorbedFootInteriorCoordinates_subset i)
    (absorbedFootInteriorCoordinates_open p hp i).isOpen_range

include p hp in
/-- The two chosen interior foot points are distinct on the torus
(X l.1445–1451). -/
theorem absorbedFootInteriorCenters_injective :
    Function.Injective (fun i : Fin 2 ↦ absorbedFootInteriorCoordinates i 0) :=
  fun _i _j h ↦ by_contra fun hij ↦
    disjoint_range_iff.mp (absorbedFootBoundary_disjoint p hp hij)
      (squareInterior 0) (squareInterior 0) h

variable {g : ℕ} (S : RelativeHeegaardSplitting (Exterior p hp) 1 g)

/-- The selected lower disk centers are distinct, since their enlarged
open neighborhoods are disjoint (X l.1445–1451). -/
theorem selectedLowerDiskCenters_injective :
    Function.Injective (fun i : Fin 2 ↦ selectedLowerDiskCoordinates p hp S i 0) :=
  fun _i _j h ↦ by_contra fun hij ↦
    disjoint_range_iff.mp (selectedLowerDiskCoordinates_disjoint p hp S hij) 0 0 h

/-- Move the two selected lower disk centers to the interiors of their
corresponding actual feet by a torus ambient isotopy. No condition is
imposed by the old negative co-cores on this boundary (X l.1445–1451). -/
theorem exists_lowerDiskCentersToFeet :
    ∃ Φ : AmbientIsotopy (Circle × Circle),
      ∀ i : Fin 2, Φ.final (selectedLowerDiskCoordinates p hp S i 0) =
        absorbedFootInteriorCoordinates i 0 := by
  let _ := torusChartedSpace
  obtain ⟨Φ, _, _, _, hΦ, _⟩ :=
    AmbientIsotopy.exists_final_comp_eq_of_isPreconnected
      (E := EuclideanSpace ℝ (Fin 2)) (by simp [← Module.finrank_eq_rank])
      isOpen_univ isPreconnected_univ (selectedLowerDiskCenters_injective p hp S)
      (absorbedFootInteriorCenters_injective p hp) (fun _ ↦ mem_univ _) (fun _ ↦ mem_univ _)
  exact ⟨Φ, congrFun hΦ⟩

/-- One boundary torus ambient isotopy places each complete selected
lower disk strictly inside its corresponding actual absorbed handle foot.
The conclusion concerns the whole closed disk, including its boundary (X l.1445–1451). -/
theorem exists_selectedLowerDisksInsideFeet :
    ∃ Φ : AmbientIsotopy (Circle × Circle), ∀ i : Fin 2,
      Φ.final '' range (selectedLowerDisk p hp S i) ⊆ interior (range (absorbedFootBoundary i)) :=
  let ⟨Φ, hΦ⟩ := exists_lowerDiskCentersToFeet p hp S
  let θ (i : Fin 2) : C(ℂ, Circle × Circle) :=
    Φ.finalHomeomorph.toContinuousMap.comp (selectedLowerDiskCoordinates p hp S i)
  have hθ : ∀ i, IsOpenEmbedding (θ i) := fun i ↦
    Φ.finalHomeomorph.isOpenEmbedding.comp (selectedLowerDiskCoordinates_open p hp S i)
  have hdis : Pairwise fun i j ↦ Disjoint (range (θ i)) (range (θ j)) :=
    fun _i _j hij ↦ disjoint_range_iff.mpr fun x y h ↦
      disjoint_range_iff.mp (selectedLowerDiskCoordinates_disjoint p hp S hij) x y
        (Φ.finalHomeomorph.injective h)
  have hC : ∀ i, IsCompact (Φ.final '' range (selectedLowerDisk p hp S i)) :=
    fun i ↦ (isCompact_range (selectedLowerDisk p hp S i).continuous).image Φ.final.continuous
  have hCθ : ∀ i, Φ.final '' range (selectedLowerDisk p hp S i) ⊆ range (θ i) :=
    fun i _ ⟨x, hx, he⟩ ↦
      let ⟨z, hz⟩ := selectedLowerDisk_subset_coordinates p hp S i hx
      ⟨z, (congrArg Φ.final hz).trans he⟩
  have hcenter : ∀ i, θ i 0 ∈ range (absorbedFootInteriorCoordinates i) :=
    fun i ↦ (hΦ i).symm ▸ mem_range_self 0
  let ⟨Ψ, hΨ₀, hΨ₁, _⟩ := exists_torusTwoDiskShrink (hθ 0) (hθ 1)
    (hdis (by decide : (0 : Fin 2) ≠ 1)) (hC 0) (hC 1) (hCθ 0) (hCθ 1)
    (absorbedFootInteriorCoordinates_open p hp 0).isOpen_range
    (absorbedFootInteriorCoordinates_open p hp 1).isOpen_range (hcenter 0) (hcenter 1)
  ⟨Φ.trans Ψ, Fin.forall_fin_two.mpr ⟨
    fun _ ⟨z, hz, he⟩ ↦ he ▸
      absorbedFootInteriorCoordinates_subset_interior p hp 0
        (hΨ₀ ⟨Φ.final z, mem_image_of_mem Φ.final hz, rfl⟩),
    fun _ ⟨z, hz, he⟩ ↦ he ▸
      absorbedFootInteriorCoordinates_subset_interior p hp 1
        (hΨ₁ ⟨Φ.final z, mem_image_of_mem Φ.final hz, rfl⟩)⟩⟩

/-- The original selected products can be transported so that their
whole lower faces lie strictly inside the two actual feet, while their
smooth upper faces remain pointwise on the original `Sigma_K`. An open
neighborhood of all old positive data and negative co-cores stays fixed
(X l.1445–1451, 3421–3425, 3532–3541). -/
theorem exists_selectedProductsLowerFacesInsideFeet :
    ∃ Φ : AmbientIsotopy (Circle × Circle),
      (∀ (i : Fin 2) (z : closedBall (0 : ℂ) 1),
        relativeCutComplementHomeomorph p hp S
          (surfaceDiskProductAfterBoundaryIsotopy p hp S Φ.symm i (z, 0)) ∈
          knotBoundary p hp '' interior (range (absorbedFootBoundary i))) ∧
      (∀ (i : Fin 2) (z : closedBall (0 : ℂ) 1),
        surfaceDiskProductAfterBoundaryIsotopy p hp S Φ.symm i (z, 1) =
          exteriorInComplement p hp (S.surface.incl (S.surfaceDiskCoordinates i z.val))) ∧
      ∃ U : Set (Exterior p hp), IsOpen U ∧
        S.positive ∪ S.negativeDisks.neighborhoods ⊆ U ∧
        EqOn (cutComplementHomeomorphAfterBoundaryIsotopy p hp S Φ.symm ∘
          exteriorInComplement p hp) id U :=
  let ⟨Φ, hΦ⟩ := exists_selectedLowerDisksInsideFeet p hp S
  ⟨Φ, fun i z ↦ ⟨Φ.final (selectedLowerDisk p hp S i z),
      hΦ i (mem_image_of_mem Φ.final (mem_range_self z)),
      (surfaceDiskProductAfterShrink_lower p hp S Φ i z).symm⟩,
    surfaceDiskProductAfterBoundaryIsotopy_one p hp S Φ.symm,
    cutComplementHomeomorphAfterBoundaryIsotopy_fixed_neighborhood p hp S Φ.symm⟩

end ExoticS4.KnotBar.Satellite.MarkedSatellite.BandDisk.CollarAbsorption
