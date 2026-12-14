module

public import ExoticS4.Lib.Movie.FoamSaddleDiskBoundary
public import ExoticS4.Lib.Movie.FoamCupBoundary
public import ExoticS4.Lib.Movie.FoamSaddleReflection
public import TauCeti.Analysis.Normed.Module.Ball.Homeomorph
public import Mathlib.Analysis.Complex.Circle

/-!
# The saddle disk and its elementary prefoam

The global homeomorphism identifies the entire compact saddle with the
closed unit disk. Its complete boundary is identified with the unit
circle. This realizes the one-facet elementary disk prefoam using the
actual geometric surface (BHPW l.458–487, 597–627).
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Movie.FoamSaddleModel

open ExoticS4.Gl2.Blanchet Set Function Topology

attribute [local instance] finrank_real_complex_fact'

/-- The plane with the sum norm, whose unit disk is the planar diamond
(BHPW l.597–620). -/
abbrev SumNormPlane := WithLp 1 (ℝ × ℝ)

/-- The underlying pair of coordinates of the sum-norm plane
(BHPW l.597–620). -/
def sumNormCoordinates : SumNormPlane ≃L[ℝ] ℝ × ℝ :=
  (WithLp.linearEquiv 1 ℝ (ℝ × ℝ)).toContinuousLinearEquiv

/-- Its norm is the boundary function of the planar diamond
(BHPW l.597–620). -/
theorem sumNormPlane_norm (x : SumNormPlane) :
    ‖x‖ = |(sumNormCoordinates x).1| + |(sumNormCoordinates x).2| := by
  simpa [sumNormCoordinates] using
    WithLp.prod_norm_eq_add (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal) x

/-- The planar diamond is exactly the unit ball for the sum norm
(BHPW l.597–620). -/
def diamondSumNormHomeomorph : ↥saddleDiamond ≃ₜ Metric.closedBall (0 : SumNormPlane) 1 :=
  sumNormCoordinates.symm.toHomeomorph.sets (by
    ext q
    simp [saddleDiamond, Metric.mem_closedBall, dist_zero_right, sumNormPlane_norm])

/-- The standard planar coordinates, prior to radial rescaling from the
Euclidean norm to the sum norm (BHPW l.597–620). -/
def diskSumNormLinearEquiv : DiskPlane ≃L[ℝ] SumNormPlane :=
  ((EuclideanSpace.equiv (Fin 2) ℝ).trans
    (ContinuousLinearEquiv.piFinTwo ℝ (fun _ => ℝ))).trans sumNormCoordinates.symm

/-- The standard closed disk is homeomorphic to the planar diamond,
by an ambient radial homeomorphism retaining the boundary
(BHPW l.597–620). -/
def diskDiamondHomeomorph : FoamCupModel.Source ≃ₜ ↥saddleDiamond :=
  ((diskSumNormLinearEquiv.unitBallHomeomorph.image webDisk).trans
    (Homeomorph.setCongr diskSumNormLinearEquiv.image_unitBallHomeomorph_closedBall)).trans
      diamondSumNormHomeomorph.symm

/-- A homeomorphism from the standard closed disk onto the entire
actual saddle (BHPW l.458–487, 597–620). -/
def saddleDiskHomeomorph : FoamCupModel.Source ≃ₜ SaddleSource :=
  diskDiamondHomeomorph.trans saddleDiamondHomeomorph.symm

/-- The actual disk parametrization includes every side and end point
(BHPW l.597–620). -/
def saddleDiskParametrization (x : FoamCupModel.Source) : DiskPlane × ℝ :=
  (saddleDiskHomeomorph x).val

/-- The parametrization is a closed embedding of the entire disk
(BHPW l.458–487, 597–620). -/
theorem isClosedEmbedding_saddleDiskParametrization :
    IsClosedEmbedding saddleDiskParametrization := by
  exact isCompact_saddle.isClosed.isClosedEmbedding_subtypeVal.comp
    saddleDiskHomeomorph.isClosedEmbedding

/-- No portion of the saddle is omitted from the disk parametrization
(BHPW l.458–487, 597–620). -/
theorem range_saddleDiskParametrization : range saddleDiskParametrization = saddle := by
  exact (saddleDiskHomeomorph.surjective.range_comp Subtype.val).trans Subtype.range_coe

/-- The chosen disk-to-diamond homeomorphism preserves exactly the
unit boundary circle (BHPW l.597–620). -/
theorem diskDiamondHomeomorph_boundary (x : FoamCupModel.Source) :
    |(diskDiamondHomeomorph x).val.1| + |(diskDiamondHomeomorph x).val.2| = 1 ↔
      ‖x.val‖ = 1 := by
  change |(sumNormCoordinates (diskSumNormLinearEquiv.unitBallHomeomorph x.val)).1| +
    |(sumNormCoordinates (diskSumNormLinearEquiv.unitBallHomeomorph x.val)).2| = 1 ↔ _
  rw [← sumNormPlane_norm, diskSumNormLinearEquiv.norm_unitBallHomeomorph_eq_one_iff]

/-- The complete geometric boundary consists of the two chronological
ends and the four vertical side intervals (BHPW l.597–620). -/
def saddleBoundary : Set (DiskPlane × ℝ) :=
  {z | z ∈ saddle ∧ (z.2 = 0 ∨ z.2 = 1 ∨ ‖z.1‖ = 1)}

/-- The disk parametrization takes exactly its unit circle to the
complete geometric boundary (BHPW l.458–487, 597–627). -/
theorem saddleDiskParametrization_boundary_iff (x : FoamCupModel.Source) :
    saddleDiskParametrization x ∈ saddleBoundary ↔ ‖x.val‖ = 1 := by
  have h := saddleFlatten_boundary_iff (saddleDiskHomeomorph x)
  have hf : saddleFlatten (saddleDiskHomeomorph x) = (diskDiamondHomeomorph x).val :=
    congrArg Subtype.val (saddleDiamondHomeomorph.apply_symm_apply (diskDiamondHomeomorph x))
  rw [hf] at h
  exact (and_iff_right (saddleDiskHomeomorph x).property).trans
    (h.symm.trans (diskDiamondHomeomorph_boundary x))

/-- The source boundary point with the standard circle parameter
(BHPW l.597–620). -/
def boundaryDiskPoint (z : Circle) : FoamCupModel.Source :=
  ⟨FoamCupModel.complexPlane z, by simp [webDisk, FoamCupModel.complexPlane.norm_map]⟩

/-- One circle parametrizes the whole saddle boundary, including all
chronological arcs and vertical sides (BHPW l.458–487, 597–627). -/
def saddleBoundaryParametrization (z : Circle) : DiskPlane × ℝ :=
  saddleDiskParametrization (boundaryDiskPoint z)

/-- The source circle marking is a closed embedding in the source disk
(BHPW l.597–620). -/
theorem isClosedEmbedding_boundaryDiskPoint : IsClosedEmbedding boundaryDiskPoint := by
  apply Continuous.isClosedEmbedding (f := boundaryDiskPoint)
  · exact (FoamCupModel.complexPlane.continuous.comp
      (show Continuous (fun z : Circle => (z : ℂ)) from continuous_subtypeVal)).subtype_mk _
  · exact fun z w h => Circle.ext (FoamCupModel.complexPlane.injective (congrArg Subtype.val h))

/-- The whole geometric boundary is a single embedded circle
(BHPW l.458–487, 597–627). -/
theorem isClosedEmbedding_saddleBoundaryParametrization :
    IsClosedEmbedding saddleBoundaryParametrization := by
  exact isClosedEmbedding_saddleDiskParametrization.comp isClosedEmbedding_boundaryDiskPoint

/-- The circle covers precisely the entire chronological and vertical
boundary, with no unmarked boundary component (BHPW l.597–627). -/
theorem range_saddleBoundaryParametrization :
    range saddleBoundaryParametrization = saddleBoundary := by
  apply Set.Subset.antisymm
  · rintro _ ⟨z, rfl⟩
    exact (saddleDiskParametrization_boundary_iff (boundaryDiskPoint z)).mpr
      (by simp [boundaryDiskPoint, FoamCupModel.complexPlane.norm_map])
  · intro z hz
    obtain ⟨x, hx⟩ := Set.mem_range.mp (range_saddleDiskParametrization.symm ▸ hz.1)
    have hn : ‖x.val‖ = 1 := (saddleDiskParametrization_boundary_iff x).mp (hx.symm ▸ hz)
    let c : Circle := ⟨FoamCupModel.complexPlane.symm x.val, by
      exact mem_sphere_zero_iff_norm.mpr ((FoamCupModel.complexPlane.symm.norm_map x.val).trans hn)⟩
    exact ⟨c, (congrArg saddleDiskParametrization (show boundaryDiskPoint c = x from
      Subtype.ext (FoamCupModel.complexPlane.apply_symm_apply x.val))).trans hx⟩

/-- The elementary disk prefoam whose single facet is realized by the
constructed saddle disk (BHPW l.458–487, 597–620). -/
def saddlePrefoam : PresentedFoam (FoamElementary.blueWeb (Fin 1)) := PresentedFoam.disk

/-- The single abstract facet has the proved entire closed disk as
its geometric realization (BHPW l.458–487, 597–620). -/
def saddleFacetParametrization :
    (saddlePrefoam.forget.surface false).Component → FoamCupModel.Source → DiskPlane × ℝ
  | () => saddleDiskParametrization

/-- The one abstract boundary circle has the complete geometric
boundary as its marking (BHPW l.458–487, 597–627). -/
def saddleMarkedCircle (_ : Fin 1) : Circle → DiskPlane × ℝ := saddleBoundaryParametrization

/-- Each computed facet covers the actual saddle in its entirety
(BHPW l.458–487, 597–620). -/
theorem range_saddleFacet (K : (saddlePrefoam.forget.surface false).Component) :
    range (saddleFacetParametrization K) = saddle := by
  cases K
  exact range_saddleDiskParametrization

/-- The boundary marking realizes every computed boundary-circle label
by the full geometric cycle (BHPW l.458–487, 597–627). -/
theorem range_saddleMarkedCircle (i : Fin 1) :
    range (saddleMarkedCircle i) = saddleBoundary := range_saddleBoundaryParametrization

/-- The computed disk has its single rounded boundary circle
(BHPW l.458–487, 597–620). -/
theorem saddlePrefoam_boundaryCount (K : (saddlePrefoam.forget.surface false).Component) :
    (saddlePrefoam.forget.surface false).boundaryCount K = 1 :=
  FoamElementary.planar_boundaryCount 1 K

/-- The disk facet is undotted before decoration (BHPW l.458–464). -/
theorem saddlePrefoam_dots (K : (saddlePrefoam.forget.surface false).Component) :
    saddlePrefoam.forget.dots K = 0 := rfl

/-- The realized facet has disk Euler characteristic (BHPW l.608–615). -/
theorem saddlePrefoam_eulerChar (K : (saddlePrefoam.forget.surface false).Component) :
    (saddlePrefoam.forget.surface false).toNilPreFoam.eulerChar K = 1 :=
  FoamCupModel.cupPrefoam_eulerChar K

/-- Four blue endpoints give the boundary shift two, so this undotted
saddle has degree one (BHPW (2.18), l.608–615). -/
theorem saddlePrefoam_degree (K : (saddlePrefoam.forget.surface false).Component) :
    -(saddlePrefoam.forget.surface false).toNilPreFoam.eulerChar K +
      2 * (saddlePrefoam.forget.dots K : ℤ) + 2 = 1 := by
  norm_num only [saddlePrefoam_eulerChar, saddlePrefoam_dots, Nat.cast_zero, mul_zero, add_zero]

/-- Every abstract facet is realized by a closed embedded disk
(BHPW l.458–487, 597–620). -/
theorem isClosedEmbedding_saddleFacet (K : (saddlePrefoam.forget.surface false).Component) :
    IsClosedEmbedding (saddleFacetParametrization K) := by
  cases K
  exact isClosedEmbedding_saddleDiskParametrization

/-- The actual source-circle parametrization realizes the abstract
boundary attachment pointwise (BHPW l.458–487, 597–627). -/
theorem saddleFacet_boundary (K : (saddlePrefoam.forget.surface false).Component)
    (i : Fin 1) (z : Circle) :
    saddleFacetParametrization K (boundaryDiskPoint z) = saddleMarkedCircle i z := by
  cases K
  rfl

/-- The full constructed disk survives every prescribed planar
placement (BHPW l.597–620). -/
def placedSaddleDiskParametrization (p : DiskPlacement) (x : FoamCupModel.Source) :
    DiskPlane × ℝ := p.product (saddleDiskParametrization x)

/-- The placed parametrization covers the whole actual placed saddle
(BHPW l.597–620). -/
theorem range_placedSaddleDiskParametrization (p : DiskPlacement) :
    range (placedSaddleDiskParametrization p) = p.place saddle := by
  exact (range_comp p.product saddleDiskParametrization).trans
    (congrArg (fun S => p.product '' S) range_saddleDiskParametrization)

/-- Placement preserves the closed embedded disk, including its entire
marked boundary (BHPW l.597–620). -/
theorem isClosedEmbedding_placedSaddleDiskParametrization (p : DiskPlacement) :
    IsClosedEmbedding (placedSaddleDiskParametrization p) := by
  exact (p.product.isEmbedding.continuous.comp
    isClosedEmbedding_saddleDiskParametrization.continuous)
    |>.isClosedEmbedding (p.product.isEmbedding.injective.comp
      isClosedEmbedding_saddleDiskParametrization.injective)

/-- Chronological reflection reverses the computed elementary disk
prefoam (BHPW (2.20), l.621–627). -/
def reflectedSaddlePrefoam : PresentedFoam (FoamElementary.blueWeb (Fin 1)).reverse :=
  saddlePrefoam.reflect

/-- The reflected facet is the actual reflected parametrized disk
(BHPW (2.20), l.621–627). -/
def reflectedSaddleFacetParametrization
    (_ : (reflectedSaddlePrefoam.forget.surface false).Component) (x : FoamCupModel.Source) :
    DiskPlane × ℝ := DiskPlacement.reflect (saddleDiskParametrization x)

/-- Abstract reflection is realized by the entire geometrically
reflected disk (BHPW (2.20), l.621–627). -/
theorem range_reflectedSaddleFacet
    (K : (reflectedSaddlePrefoam.forget.surface false).Component) :
    range (reflectedSaddleFacetParametrization K) = DiskPlacement.reflect '' saddle := by
  exact (range_comp DiskPlacement.reflect saddleDiskParametrization).trans
    (congrArg (fun S => DiskPlacement.reflect '' S) range_saddleDiskParametrization)

/-- The reflected abstract forgetful map retains the specified boundary
and facet reversal (BHPW (2.20), l.621–627). -/
theorem reflectedSaddlePrefoam_forget :
    reflectedSaddlePrefoam.forget = saddlePrefoam.forget.reverse := rfl

end ExoticS4.Movie.FoamSaddleModel
