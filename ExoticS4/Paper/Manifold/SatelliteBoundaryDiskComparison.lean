import ExoticS4.Paper.Manifold.SatelliteHeegaardInnerAnnuli
import ExoticS4.Paper.Manifold.PlanarDiskAnnulusGluing
import TauCeti.Topology.Homotopy.Isotopy.Alexander
import TauCeti.Topology.Homotopy.AmbientIsotopyConj

/-! # Interpolation of disk sections in the boundary handle

The disk and annulus decomposition of the square can compare any two
closed disk sections in its interior. Comparing a selected foot with
the round disk gives a tube that can agree with a smooth round product
on a central interval (X l.1445–1451).
-/

open Set Topology TauCeti Metric
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.BandDisk.CollarAbsorption

/-- Two disk sections strictly inside the original square (X l.1445–1451). -/
structure SquareDiskPair where
  /-- The parametrized closed disk at each section (X l.1445–1451). -/
  disk : Fin 2 → C(closedBall (0 : ℂ) 1, I × I)
  /-- Each disk is closed embedded in its square. -/
  closed : ∀ i, IsClosedEmbedding (disk i)
  /-- The entire image, including its boundary circle, lies in the interior of the square. -/
  inside : ∀ i z, footCrossSection (disk i z) ∈ interior (range footCrossSection)

namespace SquareDiskPair

variable (D : SquareDiskPair)

private def diskPlane (i : Fin 2) : C(closedBall (0 : ℂ) 1, ℂ) :=
  footCrossSection.comp (D.disk i)

private theorem diskPlane_closed (i : Fin 2) : IsClosedEmbedding (D.diskPlane i) :=
  footCrossSection_closed.comp (D.closed i)

private theorem exists_endAnnulus (i : Fin 2) :
    ∃ Ψ : sphere (0 : ℂ) 1 × I ≃ₜ
        ↥(range footCrossSection \ interior (range (D.diskPlane i))),
      (∀ u, (Ψ (u, 1)).val = planarDiskBoundary (D.diskPlane i) u) ∧
      range (fun u ↦ (Ψ (u, 0)).val) = frontier (range footCrossSection) :=
  have hi : (interior (range footCrossSection)).Nonempty :=
    ⟨D.diskPlane i ⟨0, by simp⟩,
      D.inside i ⟨0, by simp⟩⟩
  exists_planarDiskAnnulus_boundaryParams (D.diskPlane i)
    (D.diskPlane_closed i).isEmbedding
    (isCompact_range footCrossSection.continuous) hi
    (isJordanCurve_frontier_of_convex
      (footCrossSection_range.symm ▸ Complex.convex_rectangle 0 ⟨1, 1⟩)
      hi (isCompact_range footCrossSection.continuous).isBounded)
    (fun _ ⟨z, hz⟩ ↦ hz ▸ D.inside i z)

/-- The whole complementary annulus at each end, retaining both the
prescribed inner parametrization and the entire outer frontier
(X l.1445–1451). -/
def endPlaneAnnulus (i : Fin 2) : sphere (0 : ℂ) 1 × I ≃ₜ
    ↥(range footCrossSection \ interior (range (D.diskPlane i))) :=
  (exists_endAnnulus D i).choose

/-- The inner boundary is the originally selected disk boundary
(X l.1445–1451). -/
@[simp] theorem endPlaneAnnulus_one (i : Fin 2) (u : sphere (0 : ℂ) 1) :
    (endPlaneAnnulus D i (u, 1)).val =
      planarDiskBoundary (D.diskPlane i) u :=
  (exists_endAnnulus D i).choose_spec.1 u

/-- The outer end covers the whole original square frontier
(X l.1445–1451). -/
theorem endPlaneAnnulus_zero_range (i : Fin 2) :
    range (fun u ↦ (endPlaneAnnulus D i (u, 0)).val) =
      frontier (range footCrossSection) :=
  (exists_endAnnulus D i).choose_spec.2

/-- The same complete annulus in original square coordinates
(X l.1445–1451). -/
def endAnnulus (i : Fin 2) : C(sphere (0 : ℂ) 1 × I, I × I) :=
  let e := (footCrossSection_closed.isEmbedding.homeomorphOfSubsetRange
    (sdiff_subset : range footCrossSection \ interior (range (D.diskPlane i)) ⊆ _)).symm
  ⟨fun q ↦ (e (endPlaneAnnulus D i q)).val,
    continuous_subtypeVal.comp (e.continuous.comp
      (endPlaneAnnulus D i).continuous)⟩

/-- Exact return to the original plane coordinates (X l.1445–1451). -/
@[simp] theorem footCrossSection_endAnnulus (i : Fin 2)
    (q : sphere (0 : ℂ) 1 × I) :
    footCrossSection (endAnnulus D i q) =
      (endPlaneAnnulus D i q).val := by
  exact congrArg Subtype.val
    ((footCrossSection_closed.isEmbedding.homeomorphOfSubsetRange sdiff_subset).apply_symm_apply
      (endPlaneAnnulus D i q))

/-- The end annulus is a closed embedded part of the original square
(X l.1445–1451). -/
theorem endAnnulus_closed (i : Fin 2) :
    IsClosedEmbedding (endAnnulus D i) := by
  exact (endAnnulus D i).continuous.isClosedEmbedding fun q r h ↦
    (endPlaneAnnulus D i).injective (Subtype.ext
      ((footCrossSection_endAnnulus D i q).symm.trans
        ((congrArg footCrossSection h).trans
          (footCrossSection_endAnnulus D i r))))

/-- The common boundary is exactly the selected inner disk boundary
(X l.1445–1451). -/
@[simp] theorem endAnnulus_one (i : Fin 2) (u : sphere (0 : ℂ) 1) :
    endAnnulus D i (u, 1) =
      D.disk i ⟨u.val, sphere_subset_closedBall u.property⟩ := by
  exact footCrossSection_closed.injective
    ((footCrossSection_endAnnulus D i (u, 1)).trans
      (endPlaneAnnulus_one D i u))

/-- The selected disk and whole annulus overlap only at their matching
boundary circle (X l.1445–1451). -/
theorem end_overlap (i : Fin 2) (z : closedBall (0 : ℂ) 1)
    (q : sphere (0 : ℂ) 1 × I) :
    D.disk i z = endAnnulus D i q ↔
      ∃ u : sphere (0 : ℂ) 1,
        z = ⟨u.val, sphere_subset_closedBall u.property⟩ ∧ q = (u, 1) := by
  rw [← footCrossSection_closed.injective.eq_iff, footCrossSection_endAnnulus]
  exact planarDiskAnnulus_overlap (D.diskPlane i)
    (D.diskPlane_closed i).isEmbedding (endPlaneAnnulus D i)
    (endPlaneAnnulus_one D i) z q

/-- The disk and the entire complementary annulus cover the original
square, including its boundary (X l.1445–1451). -/
theorem end_covers (i : Fin 2) :
    range (D.disk i) ∪ range (endAnnulus D i) = univ := by
  exact eq_univ_of_forall fun x ↦ (Classical.em (x ∈ range (D.disk i))).elim
    Or.inl (fun hx ↦
      have hn : footCrossSection x ∉ interior (range (D.diskPlane i)) :=
        fun h ↦ let ⟨z, hz⟩ := interior_subset h
          hx ⟨z, footCrossSection_closed.injective hz⟩
      let y : ↥(range footCrossSection \ interior (range (D.diskPlane i))) :=
        ⟨footCrossSection x, mem_range_self x, hn⟩
      let q := (endPlaneAnnulus D i).symm y
      Or.inr ⟨q, footCrossSection_closed.injective
        ((footCrossSection_endAnnulus D i q).trans
          (congrArg Subtype.val ((endPlaneAnnulus D i).apply_symm_apply y)))⟩)

private def outerCircle (i : Fin 2) : C(sphere (0 : ℂ) 1, ℂ) :=
  ⟨fun u ↦ (endPlaneAnnulus D i (u, 0)).val,
    continuous_subtypeVal.comp ((endPlaneAnnulus D i).continuous.comp
      (continuous_id.prodMk continuous_const))⟩

private theorem outerCircle_closed (i : Fin 2) :
    IsClosedEmbedding (outerCircle D i) :=
  (outerCircle D i).continuous.isClosedEmbedding
    fun _ _ h ↦ congrArg Prod.fst
      ((endPlaneAnnulus D i).injective (Subtype.ext h))

private def outerCircleHomeomorph (i : Fin 2) :
    sphere (0 : ℂ) 1 ≃ₜ frontier (range footCrossSection) :=
  (outerCircle_closed D i).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (endPlaneAnnulus_zero_range D i))

/-- The circle reparametrization matching the outer boundaries at the
two ends of the original handle (X l.1445–1451). -/
def boundaryComparison : sphere (0 : ℂ) 1 ≃ₜ sphere (0 : ℂ) 1 :=
  (outerCircleHomeomorph D 0).trans
    (outerCircleHomeomorph D 1).symm

/-- The outer square boundary is matched pointwise (X l.1445–1451). -/
theorem boundaryComparison_outer (u : sphere (0 : ℂ) 1) :
    endAnnulus D 1 (boundaryComparison D u, 0) =
      endAnnulus D 0 (u, 0) := by
  exact footCrossSection_closed.injective
    ((footCrossSection_endAnnulus D 1 _).trans
      ((congrArg Subtype.val ((outerCircleHomeomorph D 1).apply_symm_apply
        (outerCircleHomeomorph D 0 u))).trans
        (footCrossSection_endAnnulus D 0 _).symm))

/-- Radial extension of the boundary comparison over the parameter disk.
This need only be a homeomorphism (X l.1445–1451). -/
def diskComparison : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1 :=
  (boundaryComparison D).radialExtension.subtype fun z ↦ by simp

/-- The disk and annulus reparametrizations agree on their common circle
(X l.1445–1451). -/
@[simp] theorem diskComparison_boundary (u : sphere (0 : ℂ) 1) :
    diskComparison D ⟨u.val, sphere_subset_closedBall u.property⟩ =
      ⟨(boundaryComparison D u).val,
        sphere_subset_closedBall (boundaryComparison D u).property⟩ := by
  exact Subtype.ext ((boundaryComparison D).radialExtension_coe_sphere u)

private def targetDisk : C(closedBall (0 : ℂ) 1, I × I) :=
  (D.disk 1).comp (diskComparison D).toContinuousMap

private def targetAnnulus : C(sphere (0 : ℂ) 1 × I, I × I) :=
  (endAnnulus D 1).comp
    ((boundaryComparison D).prodCongr (Homeomorph.refl I)).toContinuousMap

private theorem targetDisk_closed : IsClosedEmbedding (targetDisk D) :=
  (D.closed 1).comp (diskComparison D).isClosedEmbedding

private theorem targetAnnulus_closed :
    IsClosedEmbedding (targetAnnulus D) :=
  (endAnnulus_closed D 1).comp
    ((boundaryComparison D).prodCongr (Homeomorph.refl I)).isClosedEmbedding

private theorem target_covers :
    range (targetDisk D) ∪ range (targetAnnulus D) = univ := by
  simpa only [targetDisk, targetAnnulus, ContinuousMap.coe_comp,
    Homeomorph.coe_toContinuousMap, EquivLike.range_comp] using end_covers D 1

private theorem target_overlap (z : closedBall (0 : ℂ) 1)
    (q : sphere (0 : ℂ) 1 × I) :
    D.disk 0 z = endAnnulus D 0 q ↔
      targetDisk D z = targetAnnulus D q := by
  exact ⟨fun h ↦
    let ⟨u, hz, hq⟩ := (end_overlap D 0 z q).mp h
    hz ▸ hq ▸ (congrArg (D.disk 1)
      (diskComparison_boundary D u)).trans
        (endAnnulus_one D 1 (boundaryComparison D u)).symm,
    fun h ↦
      let ⟨u, hz, hq⟩ := (end_overlap D 1
        (diskComparison D z) (boundaryComparison D q.1, q.2)).mp h
      have hzu : diskComparison D z =
          diskComparison D ⟨q.1.val, sphere_subset_closedBall q.1.property⟩ :=
        hz.trans ((congrArg (fun v : sphere (0 : ℂ) 1 ↦
          (⟨v.val, sphere_subset_closedBall v.property⟩ : closedBall (0 : ℂ) 1))
            (congrArg Prod.fst hq).symm).trans
              (diskComparison_boundary D q.1).symm)
      (end_overlap D 0 z q).mpr
        ⟨q.1, (diskComparison D).injective hzu,
          Prod.ext rfl (Prod.mk.inj hq).2⟩⟩

/-- A homeomorphism of the whole square carrying the first selected
inner disk to the second, with the exact radial reparametrization. Its
annulus map simultaneously compares the entire complements
(X l.1445–1451). -/
def crossSectionComparison : (I × I) ≃ₜ (I × I) :=
  closedCoverHomeomorph (D.disk 0) (endAnnulus D 0)
    (targetDisk D) (targetAnnulus D)
    (D.closed 0) (endAnnulus_closed D 0)
    (targetDisk_closed D) (targetAnnulus_closed D)
    (end_covers D 0) (target_covers D)
    (target_overlap D)

/-- Exact disk formula for the whole-cross-section comparison
(X l.1445–1451). -/
@[simp] theorem crossSectionComparison_disk (z : closedBall (0 : ℂ) 1) :
    crossSectionComparison D (D.disk 0 z) =
      D.disk 1 (diskComparison D z) :=
  closedCoverHomeomorph_disk _ _ _ _ _ _ _ _ _ _ _ z

/-- Exact formula on the entire complementary annulus (X l.1445–1451). -/
@[simp] theorem crossSectionComparison_annulus (q : sphere (0 : ℂ) 1 × I) :
    crossSectionComparison D (endAnnulus D 0 q) =
      endAnnulus D 1 (boundaryComparison D q.1, q.2) :=
  closedCoverHomeomorph_annulus _ _ _ _ _ _ _ _ _ _ _ q

/-- The whole-cross-section comparison fixes the original square
frontier pointwise (X l.1445–1451). -/
theorem crossSectionComparison_frontier (x : I × I)
    (hx : footCrossSection x ∈ frontier (range footCrossSection)) :
    crossSectionComparison D x = x := by
  exact
    let ⟨u, hu⟩ := (endPlaneAnnulus_zero_range D 0).symm ▸ hx
    have he : endAnnulus D 0 (u, 0) = x :=
      footCrossSection_closed.injective
        ((footCrossSection_endAnnulus D 0 (u, 0)).trans hu)
    he ▸ (crossSectionComparison_annulus D (u, 0)).trans
      (boundaryComparison_outer D u)

private def squareDiskCoordinates : closedBall (0 : ℂ) 1 ≃ₜ (I × I) :=
  have hi : (interior (range footCrossSection)).Nonempty :=
    ⟨D.diskPlane 0 ⟨0, by simp⟩,
      D.inside 0 ⟨0, by simp⟩⟩
  have hj : IsJordanCurve (frontier (range footCrossSection)) :=
    isJordanCurve_frontier_of_convex
      (footCrossSection_range.symm ▸ Complex.convex_rectangle 0 ⟨1, 1⟩)
      hi (isCompact_range footCrossSection.continuous).isBounded
  let e := hj.exists_homeomorph_image_sphere.choose
  have he : e '' closedBall (0 : ℂ) 1 = range footCrossSection :=
    hj.exists_homeomorph_image_sphere.choose_spec.2.2.trans
      (hj.filledHull_frontier_eq (isCompact_range footCrossSection.continuous) hi)
  ((e.image (closedBall (0 : ℂ) 1)).trans (Homeomorph.setCongr he)).trans
    footCrossSection_closed.isEmbedding.toHomeomorph.symm

private theorem squareDiskCoordinates_frontier (z : closedBall (0 : ℂ) 1)
    (hz : ‖z.val‖ = 1) :
    footCrossSection (squareDiskCoordinates D z) ∈
      frontier (range footCrossSection) := by
  exact (Homeomorph.coe_apply_mem_frontier_iff
    ((squareDiskCoordinates D).trans
      footCrossSection_closed.isEmbedding.toHomeomorph)
    (E := ℂ) (F := ℂ) rfl z).mpr
      (by simpa only [frontier_closedBall (0 : ℂ) (by norm_num : (1 : ℝ) ≠ 0),
        mem_sphere_zero_iff_norm] using hz)

private def comparisonOnDisk :
    closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1 :=
  ((squareDiskCoordinates D).trans
    (crossSectionComparison D)).trans
      (squareDiskCoordinates D).symm

private theorem comparisonOnDisk_boundary (z : closedBall (0 : ℂ) 1)
    (hz : ‖z.val‖ = 1) : comparisonOnDisk D z = z := by
  exact ((squareDiskCoordinates D).symm_apply_eq).mpr
    (crossSectionComparison_frontier D _
      (squareDiskCoordinates_frontier D z hz))

/-- Interpolation of the complete cross-section comparison, using the
proved Alexander isotopy relative to the original square frontier.
No smoothness of this topological isotopy is asserted (X l.1445–1451). -/
def crossSectionIsotopy : AmbientIsotopy (I × I) :=
  ((comparisonOnDisk D).alexanderIsotopyClosedBall
    (comparisonOnDisk_boundary D)).transport
      (squareDiskCoordinates D)

/-- The interpolation ends at the constructed whole-square comparison
(X l.1445–1451). -/
@[simp 1100] theorem crossSectionIsotopy_final (x : I × I) :
    (crossSectionIsotopy D).final x =
      crossSectionComparison D x := by
  simp [crossSectionIsotopy, comparisonOnDisk]

/-- The interpolation fixes the whole original lateral handle boundary
at every time (X l.1445–1451). -/
theorem crossSectionIsotopy_frontier (t : I) (x : I × I)
    (hx : footCrossSection x ∈ frontier (range footCrossSection)) :
    (crossSectionIsotopy D).toContinuousMap (t, x) = x :=
  have hz : ‖((squareDiskCoordinates D).symm x).val‖ = 1 := by
    simpa only [Homeomorph.trans_apply, Homeomorph.apply_symm_apply,
      Topology.IsEmbedding.toHomeomorph_apply_coe,
      frontier_closedBall (0 : ℂ) (by norm_num : (1 : ℝ) ≠ 0),
      mem_sphere_zero_iff_norm] using
      (Homeomorph.coe_apply_mem_frontier_iff
        ((squareDiskCoordinates D).trans
          footCrossSection_closed.isEmbedding.toHomeomorph)
        (E := ℂ) (F := ℂ) rfl ((squareDiskCoordinates D).symm x)).mp
          (by simpa only [Homeomorph.trans_apply, Homeomorph.apply_symm_apply,
            Topology.IsEmbedding.toHomeomorph_apply_coe] using hx)
  by simpa only [crossSectionIsotopy, AmbientIsotopy.transport_apply,
      Homeomorph.apply_symm_apply] using
    congrArg (squareDiskCoordinates D)
      ((comparisonOnDisk D).alexanderIsotopyClosedBall_apply_of_norm_eq_one
        (comparisonOnDisk_boundary D) t _ hz)

end SquareDiskPair

end ExoticS4.KnotBar.Satellite.MarkedSatellite.BandDisk.CollarAbsorption
