import ExoticS4.Paper.Manifold.SatelliteHeegaardInnerAnnuli
import ExoticS4.Paper.Manifold.PlanarDiskAnnulusGluing
import TauCeti.Topology.Homotopy.Isotopy.Alexander
import TauCeti.Topology.Homotopy.AmbientIsotopyConj

/-! # The thinner connecting handle for the exterior splitting

Glue and interpolate the two complete disk-and-annulus decompositions
of the actual boundary-handle cross-section relative to its outer boundary
(X l.1445–1451). This constructs the thinner connecting handle and its
entire annulus-product complement in the actual bar, with exact gluings
to the selected negative products. Disk reparametrizations are explicit;
only topological embeddings are claimed here.
-/

open Set Topology TauCeti Metric
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.BandDisk.CollarAbsorption

variable (p : ℕ) (hp : Odd p) {g : ℕ}
  (S : RelativeHeegaardSplitting (Exterior p hp) 1 g)

private theorem exists_subhandleEndAnnulus (i : Fin 2) :
    ∃ Ψ : sphere (0 : ℂ) 1 × I ≃ₜ
        ↥(range footCrossSection \ interior (range (innerFootPlane p hp S i))),
      (∀ u, (Ψ (u, 1)).val = planarDiskBoundary (innerFootPlane p hp S i) u) ∧
      range (fun u ↦ (Ψ (u, 0)).val) = frontier (range footCrossSection) :=
  have hi : (interior (range footCrossSection)).Nonempty :=
    ⟨innerFootPlane p hp S i ⟨0, by simp⟩,
      innerFootPlane_mem_interior p hp S i ⟨0, by simp⟩⟩
  exists_planarDiskAnnulus_boundaryParams (innerFootPlane p hp S i)
    (innerFootPlane_closed p hp S i).isEmbedding
    (isCompact_range footCrossSection.continuous) hi
    (isJordanCurve_frontier_of_convex
      (footCrossSection_range.symm ▸ Complex.convex_rectangle 0 ⟨1, 1⟩)
      hi (isCompact_range footCrossSection.continuous).isBounded)
    (fun _ ⟨z, hz⟩ ↦ hz ▸ innerFootPlane_mem_interior p hp S i z)

/-- The whole complementary annulus at each end, retaining both the
prescribed inner parametrization and the entire outer frontier
(X l.1445–1451). -/
def subhandleEndPlaneAnnulus (i : Fin 2) : sphere (0 : ℂ) 1 × I ≃ₜ
    ↥(range footCrossSection \ interior (range (innerFootPlane p hp S i))) :=
  (exists_subhandleEndAnnulus p hp S i).choose

/-- The inner boundary is the originally selected disk boundary
(X l.1445–1451). -/
@[simp] theorem subhandleEndPlaneAnnulus_one (i : Fin 2) (u : sphere (0 : ℂ) 1) :
    (subhandleEndPlaneAnnulus p hp S i (u, 1)).val =
      planarDiskBoundary (innerFootPlane p hp S i) u :=
  (exists_subhandleEndAnnulus p hp S i).choose_spec.1 u

/-- The outer end covers the whole original square frontier
(X l.1445–1451). -/
theorem subhandleEndPlaneAnnulus_zero_range (i : Fin 2) :
    range (fun u ↦ (subhandleEndPlaneAnnulus p hp S i (u, 0)).val) =
      frontier (range footCrossSection) :=
  (exists_subhandleEndAnnulus p hp S i).choose_spec.2

/-- The same complete annulus in original square coordinates
(X l.1445–1451). -/
def subhandleEndAnnulus (i : Fin 2) : C(sphere (0 : ℂ) 1 × I, I × I) :=
  let e := (footCrossSection_closed.isEmbedding.homeomorphOfSubsetRange
    (sdiff_subset : range footCrossSection \ interior (range (innerFootPlane p hp S i)) ⊆ _)).symm
  ⟨fun q ↦ (e (subhandleEndPlaneAnnulus p hp S i q)).val,
    continuous_subtypeVal.comp (e.continuous.comp
      (subhandleEndPlaneAnnulus p hp S i).continuous)⟩

/-- Exact return to the original plane coordinates (X l.1445–1451). -/
@[simp] theorem footCrossSection_subhandleEndAnnulus (i : Fin 2)
    (q : sphere (0 : ℂ) 1 × I) :
    footCrossSection (subhandleEndAnnulus p hp S i q) =
      (subhandleEndPlaneAnnulus p hp S i q).val := by
  exact congrArg Subtype.val
    ((footCrossSection_closed.isEmbedding.homeomorphOfSubsetRange sdiff_subset).apply_symm_apply
      (subhandleEndPlaneAnnulus p hp S i q))

/-- The end annulus is a closed embedded part of the original square
(X l.1445–1451). -/
theorem subhandleEndAnnulus_closed (i : Fin 2) :
    IsClosedEmbedding (subhandleEndAnnulus p hp S i) := by
  exact (subhandleEndAnnulus p hp S i).continuous.isClosedEmbedding fun q r h ↦
    (subhandleEndPlaneAnnulus p hp S i).injective (Subtype.ext
      ((footCrossSection_subhandleEndAnnulus p hp S i q).symm.trans
        ((congrArg footCrossSection h).trans
          (footCrossSection_subhandleEndAnnulus p hp S i r))))

/-- The common boundary is exactly the selected inner disk boundary
(X l.1445–1451). -/
@[simp] theorem subhandleEndAnnulus_one (i : Fin 2) (u : sphere (0 : ℂ) 1) :
    subhandleEndAnnulus p hp S i (u, 1) =
      innerFoot p hp S i ⟨u.val, sphere_subset_closedBall u.property⟩ := by
  exact footCrossSection_closed.injective
    ((footCrossSection_subhandleEndAnnulus p hp S i (u, 1)).trans
      (subhandleEndPlaneAnnulus_one p hp S i u))

/-- The selected disk and whole annulus overlap only at their matching
boundary circle (X l.1445–1451). -/
theorem subhandleEnd_overlap (i : Fin 2) (z : closedBall (0 : ℂ) 1)
    (q : sphere (0 : ℂ) 1 × I) :
    innerFoot p hp S i z = subhandleEndAnnulus p hp S i q ↔
      ∃ u : sphere (0 : ℂ) 1,
        z = ⟨u.val, sphere_subset_closedBall u.property⟩ ∧ q = (u, 1) := by
  rw [← footCrossSection_closed.injective.eq_iff, footCrossSection_subhandleEndAnnulus]
  exact planarDiskAnnulus_overlap (innerFootPlane p hp S i)
    (innerFootPlane_closed p hp S i).isEmbedding (subhandleEndPlaneAnnulus p hp S i)
    (subhandleEndPlaneAnnulus_one p hp S i) z q

/-- The disk and the entire complementary annulus cover the original
square, including its boundary (X l.1445–1451). -/
theorem subhandleEnd_covers (i : Fin 2) :
    range (innerFoot p hp S i) ∪ range (subhandleEndAnnulus p hp S i) = univ := by
  exact eq_univ_of_forall fun x ↦ (Classical.em (x ∈ range (innerFoot p hp S i))).elim
    Or.inl (fun hx ↦
      have hn : footCrossSection x ∉ interior (range (innerFootPlane p hp S i)) :=
        fun h ↦ let ⟨z, hz⟩ := interior_subset h
          hx ⟨z, footCrossSection_closed.injective hz⟩
      let y : ↥(range footCrossSection \ interior (range (innerFootPlane p hp S i))) :=
        ⟨footCrossSection x, mem_range_self x, hn⟩
      let q := (subhandleEndPlaneAnnulus p hp S i).symm y
      Or.inr ⟨q, footCrossSection_closed.injective
        ((footCrossSection_subhandleEndAnnulus p hp S i q).trans
          (congrArg Subtype.val ((subhandleEndPlaneAnnulus p hp S i).apply_symm_apply y)))⟩)

private def subhandleOuterCircle (i : Fin 2) : C(sphere (0 : ℂ) 1, ℂ) :=
  ⟨fun u ↦ (subhandleEndPlaneAnnulus p hp S i (u, 0)).val,
    continuous_subtypeVal.comp ((subhandleEndPlaneAnnulus p hp S i).continuous.comp
      (continuous_id.prodMk continuous_const))⟩

private theorem subhandleOuterCircle_closed (i : Fin 2) :
    IsClosedEmbedding (subhandleOuterCircle p hp S i) :=
  (subhandleOuterCircle p hp S i).continuous.isClosedEmbedding
    fun _ _ h ↦ congrArg Prod.fst
      ((subhandleEndPlaneAnnulus p hp S i).injective (Subtype.ext h))

private def subhandleOuterCircleHomeomorph (i : Fin 2) :
    sphere (0 : ℂ) 1 ≃ₜ frontier (range footCrossSection) :=
  (subhandleOuterCircle_closed p hp S i).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (subhandleEndPlaneAnnulus_zero_range p hp S i))

/-- The circle reparametrization matching the outer boundaries at the
two ends of the original handle (X l.1445–1451). -/
def subhandleBoundaryComparison : sphere (0 : ℂ) 1 ≃ₜ sphere (0 : ℂ) 1 :=
  (subhandleOuterCircleHomeomorph p hp S 0).trans
    (subhandleOuterCircleHomeomorph p hp S 1).symm

/-- The outer square boundary is matched pointwise (X l.1445–1451). -/
theorem subhandleBoundaryComparison_outer (u : sphere (0 : ℂ) 1) :
    subhandleEndAnnulus p hp S 1 (subhandleBoundaryComparison p hp S u, 0) =
      subhandleEndAnnulus p hp S 0 (u, 0) := by
  exact footCrossSection_closed.injective
    ((footCrossSection_subhandleEndAnnulus p hp S 1 _).trans
      ((congrArg Subtype.val ((subhandleOuterCircleHomeomorph p hp S 1).apply_symm_apply
        (subhandleOuterCircleHomeomorph p hp S 0 u))).trans
        (footCrossSection_subhandleEndAnnulus p hp S 0 _).symm))

/-- Radial extension of the boundary comparison over the parameter disk.
This need only be a homeomorphism (X l.1445–1451). -/
def subhandleDiskComparison : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1 :=
  (subhandleBoundaryComparison p hp S).radialExtension.subtype fun z ↦ by simp

/-- The disk and annulus reparametrizations agree on their common circle
(X l.1445–1451). -/
@[simp] theorem subhandleDiskComparison_boundary (u : sphere (0 : ℂ) 1) :
    subhandleDiskComparison p hp S ⟨u.val, sphere_subset_closedBall u.property⟩ =
      ⟨(subhandleBoundaryComparison p hp S u).val,
        sphere_subset_closedBall (subhandleBoundaryComparison p hp S u).property⟩ := by
  exact Subtype.ext ((subhandleBoundaryComparison p hp S).radialExtension_coe_sphere u)

private def subhandleTargetDisk : C(closedBall (0 : ℂ) 1, I × I) :=
  (innerFoot p hp S 1).comp (subhandleDiskComparison p hp S).toContinuousMap

private def subhandleTargetAnnulus : C(sphere (0 : ℂ) 1 × I, I × I) :=
  (subhandleEndAnnulus p hp S 1).comp
    ((subhandleBoundaryComparison p hp S).prodCongr (Homeomorph.refl I)).toContinuousMap

private theorem subhandleTargetDisk_closed : IsClosedEmbedding (subhandleTargetDisk p hp S) :=
  (innerFoot_closed p hp S 1).comp (subhandleDiskComparison p hp S).isClosedEmbedding

private theorem subhandleTargetAnnulus_closed :
    IsClosedEmbedding (subhandleTargetAnnulus p hp S) :=
  (subhandleEndAnnulus_closed p hp S 1).comp
    ((subhandleBoundaryComparison p hp S).prodCongr (Homeomorph.refl I)).isClosedEmbedding

private theorem subhandleTarget_covers :
    range (subhandleTargetDisk p hp S) ∪ range (subhandleTargetAnnulus p hp S) = univ := by
  simpa only [subhandleTargetDisk, subhandleTargetAnnulus, ContinuousMap.coe_comp,
    Homeomorph.coe_toContinuousMap, EquivLike.range_comp] using subhandleEnd_covers p hp S 1

private theorem subhandleTarget_overlap (z : closedBall (0 : ℂ) 1)
    (q : sphere (0 : ℂ) 1 × I) :
    innerFoot p hp S 0 z = subhandleEndAnnulus p hp S 0 q ↔
      subhandleTargetDisk p hp S z = subhandleTargetAnnulus p hp S q := by
  exact ⟨fun h ↦
    let ⟨u, hz, hq⟩ := (subhandleEnd_overlap p hp S 0 z q).mp h
    hz ▸ hq ▸ (congrArg (innerFoot p hp S 1)
      (subhandleDiskComparison_boundary p hp S u)).trans
        (subhandleEndAnnulus_one p hp S 1 (subhandleBoundaryComparison p hp S u)).symm,
    fun h ↦
      let ⟨u, hz, hq⟩ := (subhandleEnd_overlap p hp S 1
        (subhandleDiskComparison p hp S z) (subhandleBoundaryComparison p hp S q.1, q.2)).mp h
      have hzu : subhandleDiskComparison p hp S z =
          subhandleDiskComparison p hp S ⟨q.1.val, sphere_subset_closedBall q.1.property⟩ :=
        hz.trans ((congrArg (fun v : sphere (0 : ℂ) 1 ↦
          (⟨v.val, sphere_subset_closedBall v.property⟩ : closedBall (0 : ℂ) 1))
            (congrArg Prod.fst hq).symm).trans
              (subhandleDiskComparison_boundary p hp S q.1).symm)
      (subhandleEnd_overlap p hp S 0 z q).mpr
        ⟨q.1, (subhandleDiskComparison p hp S).injective hzu,
          Prod.ext rfl (Prod.mk.inj hq).2⟩⟩

/-- A homeomorphism of the whole square carrying the first selected
inner disk to the second, with the exact radial reparametrization. Its
annulus map simultaneously compares the entire complements
(X l.1445–1451). -/
def subhandleCrossSectionComparison : (I × I) ≃ₜ (I × I) :=
  closedCoverHomeomorph (innerFoot p hp S 0) (subhandleEndAnnulus p hp S 0)
    (subhandleTargetDisk p hp S) (subhandleTargetAnnulus p hp S)
    (innerFoot_closed p hp S 0) (subhandleEndAnnulus_closed p hp S 0)
    (subhandleTargetDisk_closed p hp S) (subhandleTargetAnnulus_closed p hp S)
    (subhandleEnd_covers p hp S 0) (subhandleTarget_covers p hp S)
    (subhandleTarget_overlap p hp S)

/-- Exact disk formula for the whole-cross-section comparison
(X l.1445–1451). -/
@[simp] theorem subhandleCrossSectionComparison_disk (z : closedBall (0 : ℂ) 1) :
    subhandleCrossSectionComparison p hp S (innerFoot p hp S 0 z) =
      innerFoot p hp S 1 (subhandleDiskComparison p hp S z) :=
  closedCoverHomeomorph_disk _ _ _ _ _ _ _ _ _ _ _ z

/-- Exact formula on the entire complementary annulus (X l.1445–1451). -/
@[simp] theorem subhandleCrossSectionComparison_annulus (q : sphere (0 : ℂ) 1 × I) :
    subhandleCrossSectionComparison p hp S (subhandleEndAnnulus p hp S 0 q) =
      subhandleEndAnnulus p hp S 1 (subhandleBoundaryComparison p hp S q.1, q.2) :=
  closedCoverHomeomorph_annulus _ _ _ _ _ _ _ _ _ _ _ q

/-- The whole-cross-section comparison fixes the original square
frontier pointwise (X l.1445–1451). -/
theorem subhandleCrossSectionComparison_frontier (x : I × I)
    (hx : footCrossSection x ∈ frontier (range footCrossSection)) :
    subhandleCrossSectionComparison p hp S x = x := by
  exact
    let ⟨u, hu⟩ := (subhandleEndPlaneAnnulus_zero_range p hp S 0).symm ▸ hx
    have he : subhandleEndAnnulus p hp S 0 (u, 0) = x :=
      footCrossSection_closed.injective
        ((footCrossSection_subhandleEndAnnulus p hp S 0 (u, 0)).trans hu)
    he ▸ (subhandleCrossSectionComparison_annulus p hp S (u, 0)).trans
      (subhandleBoundaryComparison_outer p hp S u)

private def subhandleSquareDiskCoordinates : closedBall (0 : ℂ) 1 ≃ₜ (I × I) :=
  have hi : (interior (range footCrossSection)).Nonempty :=
    ⟨innerFootPlane p hp S 0 ⟨0, by simp⟩,
      innerFootPlane_mem_interior p hp S 0 ⟨0, by simp⟩⟩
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

private theorem subhandleSquareDiskCoordinates_frontier (z : closedBall (0 : ℂ) 1)
    (hz : ‖z.val‖ = 1) :
    footCrossSection (subhandleSquareDiskCoordinates p hp S z) ∈
      frontier (range footCrossSection) := by
  exact (Homeomorph.coe_apply_mem_frontier_iff
    ((subhandleSquareDiskCoordinates p hp S).trans
      footCrossSection_closed.isEmbedding.toHomeomorph)
    (E := ℂ) (F := ℂ) rfl z).mpr
      (by simpa only [frontier_closedBall (0 : ℂ) (by norm_num : (1 : ℝ) ≠ 0),
        mem_sphere_zero_iff_norm] using hz)

private def subhandleComparisonOnDisk :
    closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1 :=
  ((subhandleSquareDiskCoordinates p hp S).trans
    (subhandleCrossSectionComparison p hp S)).trans
      (subhandleSquareDiskCoordinates p hp S).symm

private theorem subhandleComparisonOnDisk_boundary (z : closedBall (0 : ℂ) 1)
    (hz : ‖z.val‖ = 1) : subhandleComparisonOnDisk p hp S z = z := by
  exact ((subhandleSquareDiskCoordinates p hp S).symm_apply_eq).mpr
    (subhandleCrossSectionComparison_frontier p hp S _
      (subhandleSquareDiskCoordinates_frontier p hp S z hz))

/-- Interpolation of the complete cross-section comparison, using the
proved Alexander isotopy relative to the original square frontier.
No smoothness of this topological isotopy is asserted (X l.1445–1451). -/
def subhandleCrossSectionIsotopy : AmbientIsotopy (I × I) :=
  ((subhandleComparisonOnDisk p hp S).alexanderIsotopyClosedBall
    (subhandleComparisonOnDisk_boundary p hp S)).transport
      (subhandleSquareDiskCoordinates p hp S)

/-- The interpolation ends at the constructed whole-square comparison
(X l.1445–1451). -/
@[simp 1100] theorem subhandleCrossSectionIsotopy_final (x : I × I) :
    (subhandleCrossSectionIsotopy p hp S).final x =
      subhandleCrossSectionComparison p hp S x := by
  simp [subhandleCrossSectionIsotopy, subhandleComparisonOnDisk]

/-- The interpolation fixes the whole original lateral handle boundary
at every time (X l.1445–1451). -/
theorem subhandleCrossSectionIsotopy_frontier (t : I) (x : I × I)
    (hx : footCrossSection x ∈ frontier (range footCrossSection)) :
    (subhandleCrossSectionIsotopy p hp S).toContinuousMap (t, x) = x :=
  have hz : ‖((subhandleSquareDiskCoordinates p hp S).symm x).val‖ = 1 := by
    simpa only [Homeomorph.trans_apply, Homeomorph.apply_symm_apply,
      Topology.IsEmbedding.toHomeomorph_apply_coe,
      frontier_closedBall (0 : ℂ) (by norm_num : (1 : ℝ) ≠ 0),
      mem_sphere_zero_iff_norm] using
      (Homeomorph.coe_apply_mem_frontier_iff
        ((subhandleSquareDiskCoordinates p hp S).trans
          footCrossSection_closed.isEmbedding.toHomeomorph)
        (E := ℂ) (F := ℂ) rfl ((subhandleSquareDiskCoordinates p hp S).symm x)).mp
          (by simpa only [Homeomorph.trans_apply, Homeomorph.apply_symm_apply,
            Topology.IsEmbedding.toHomeomorph_apply_coe] using hx)
  by simpa only [subhandleCrossSectionIsotopy, AmbientIsotopy.transport_apply,
      Homeomorph.apply_symm_apply] using
    congrArg (subhandleSquareDiskCoordinates p hp S)
      ((subhandleComparisonOnDisk p hp S).alexanderIsotopyClosedBall_apply_of_norm_eq_one
        (subhandleComparisonOnDisk_boundary p hp S) t _ hz)

/-- The thinner connecting disk times an interval in original square
cross-section coordinates (X l.1445–1451). -/
def subhandleTube : C(closedBall (0 : ℂ) 1 × I, I × (I × I)) :=
  (subhandleCrossSectionIsotopy p hp S).totalHomeomorph.toContinuousMap.comp
    ⟨fun q ↦ (q.2, innerFoot p hp S 0 q.1),
      continuous_snd.prodMk ((innerFoot p hp S 0).continuous.comp continuous_fst)⟩

/-- The entire annulus-product complement, using the same interpolation
as the thinner tube (X l.1445–1451). -/
def subhandleAnnulusProduct : C((sphere (0 : ℂ) 1 × I) × I, I × (I × I)) :=
  (subhandleCrossSectionIsotopy p hp S).totalHomeomorph.toContinuousMap.comp
    ⟨fun q ↦ (q.2, subhandleEndAnnulus p hp S 0 q.1),
      continuous_snd.prodMk ((subhandleEndAnnulus p hp S 0).continuous.comp continuous_fst)⟩

/-- The whole thinner tube is closed embedded (X l.1445–1451). -/
theorem subhandleTube_closed : IsClosedEmbedding (subhandleTube p hp S) := by
  exact (subhandleTube p hp S).continuous.isClosedEmbedding fun a b h ↦
    let he := (subhandleCrossSectionIsotopy p hp S).totalHomeomorph.injective h
    Prod.ext ((innerFoot_closed p hp S 0).injective (Prod.mk.inj he).2)
      (Prod.mk.inj he).1

/-- The entire annulus product is closed embedded (X l.1445–1451). -/
theorem subhandleAnnulusProduct_closed : IsClosedEmbedding (subhandleAnnulusProduct p hp S) := by
  exact (subhandleAnnulusProduct p hp S).continuous.isClosedEmbedding fun a b h ↦
    let he := (subhandleCrossSectionIsotopy p hp S).totalHomeomorph.injective h
    Prod.ext ((subhandleEndAnnulus_closed p hp S 0).injective (Prod.mk.inj he).2)
      (Prod.mk.inj he).1

/-- The lower tube foot has the original selected disk parametrization
(X l.1445–1451). -/
@[simp] theorem subhandleTube_zero (z : closedBall (0 : ℂ) 1) :
    subhandleTube p hp S (z, 0) = (0, innerFoot p hp S 0 z) := by
  simp [subhandleTube]

/-- The upper tube foot has the explicitly retained radial disk
reparametrization (X l.1445–1451). -/
@[simp] theorem subhandleTube_one (z : closedBall (0 : ℂ) 1) :
    subhandleTube p hp S (z, 1) = (1, innerFoot p hp S 1 (subhandleDiskComparison p hp S z)) := by
  simp [subhandleTube, ← AmbientIsotopy.final_apply]

/-- Exact lower annulus parametrization (X l.1445–1451). -/
@[simp] theorem subhandleAnnulusProduct_zero (q : sphere (0 : ℂ) 1 × I) :
    subhandleAnnulusProduct p hp S (q, 0) = (0, subhandleEndAnnulus p hp S 0 q) := by
  simp [subhandleAnnulusProduct]

/-- Exact upper annulus parametrization with the same circle change
as the upper disk (X l.1445–1451). -/
@[simp] theorem subhandleAnnulusProduct_one (q : sphere (0 : ℂ) 1 × I) :
    subhandleAnnulusProduct p hp S (q, 1) =
      (1, subhandleEndAnnulus p hp S 1 (subhandleBoundaryComparison p hp S q.1, q.2)) := by
  simp [subhandleAnnulusProduct, ← AmbientIsotopy.final_apply]

/-- The tube and its whole annulus product glue along the full lateral
cylinder, with one common parametrization at all times (X l.1445–1451). -/
theorem subhandleAnnulusProduct_inner (u : sphere (0 : ℂ) 1) (t : I) :
    subhandleAnnulusProduct p hp S ((u, 1), t) =
      subhandleTube p hp S (⟨u.val, sphere_subset_closedBall u.property⟩, t) := by
  simp [subhandleAnnulusProduct, subhandleTube]

/-- The thinner tube and its annulus product cover the whole original
handle, including all lateral and end faces (X l.1445–1451). -/
theorem subhandleTube_union_annulusProduct :
    range (subhandleTube p hp S) ∪ range (subhandleAnnulusProduct p hp S) = univ := by
  exact eq_univ_of_forall fun x ↦
    let q := (subhandleCrossSectionIsotopy p hp S).totalHomeomorph.symm x
    have he : (subhandleCrossSectionIsotopy p hp S).totalHomeomorph q = x :=
      (subhandleCrossSectionIsotopy p hp S).totalHomeomorph.apply_symm_apply x
    ((subhandleEnd_covers p hp S 0).symm ▸ mem_univ q.2).elim
      (fun ⟨z, hz⟩ ↦ Or.inl ⟨(z, q.1),
        (congrArg (fun y ↦ (subhandleCrossSectionIsotopy p hp S).totalHomeomorph (q.1, y))
          hz).trans he⟩)
      (fun ⟨z, hz⟩ ↦ Or.inr ⟨(z, q.1),
        (congrArg (fun y ↦ (subhandleCrossSectionIsotopy p hp S).totalHomeomorph (q.1, y))
          hz).trans he⟩)

/-- The two products meet only at the same time and the same lateral
circle, with the exact common parametrization (X l.1445–1451). -/
theorem subhandleTube_overlap (a : closedBall (0 : ℂ) 1 × I)
    (b : (sphere (0 : ℂ) 1 × I) × I) :
    subhandleTube p hp S a = subhandleAnnulusProduct p hp S b ↔
      a.2 = b.2 ∧ ∃ u : sphere (0 : ℂ) 1,
        a.1 = ⟨u.val, sphere_subset_closedBall u.property⟩ ∧ b.1 = (u, 1) := by
  change (subhandleCrossSectionIsotopy p hp S).totalHomeomorph (a.2, innerFoot p hp S 0 a.1) =
    (subhandleCrossSectionIsotopy p hp S).totalHomeomorph
      (b.2, subhandleEndAnnulus p hp S 0 b.1) ↔ _
  rw [(subhandleCrossSectionIsotopy p hp S).totalHomeomorph.injective.eq_iff,
    Prod.mk.injEq, subhandleEnd_overlap]

/-- The intersection is the whole lateral cylinder of the thinner tube,
including its two end circles (X l.1445–1451). -/
theorem subhandleTube_inter_annulusProduct :
    range (subhandleTube p hp S) ∩ range (subhandleAnnulusProduct p hp S) =
      range (fun q : sphere (0 : ℂ) 1 × I ↦ subhandleTube p hp S
        (⟨q.1.val, sphere_subset_closedBall q.1.property⟩, q.2)) := by
  exact subset_antisymm
    (fun _ ⟨⟨a, ha⟩, b, hb⟩ ↦
      let ⟨_, u, hu, _⟩ := (subhandleTube_overlap p hp S a b).mp (ha.trans hb.symm)
      ⟨(u, a.2), (congrArg (fun z : closedBall (0 : ℂ) 1 ↦
        subhandleTube p hp S (z, a.2)) hu.symm).trans ha⟩)
    (fun _ ⟨q, hq⟩ ↦
      ⟨⟨(⟨q.1.val, sphere_subset_closedBall q.1.property⟩, q.2), hq⟩,
        ⟨((q.1, 1), q.2), (subhandleAnnulusProduct_inner p hp S q.1 q.2).trans hq⟩⟩)

/-- The whole annulus product is exactly the complement of the fibrewise
open disk tube, rather than an unspecified smaller neighborhood
(X l.1445–1451). -/
theorem subhandleAnnulusProduct_range :
    range (subhandleAnnulusProduct p hp S) =
      (subhandleTube p hp S '' {q | ‖q.1.val‖ < 1})ᶜ := by
  exact subset_antisymm
    (fun _ ⟨b, hb⟩ ⟨a, ha, he⟩ ↦
      let ⟨_, u, hu, _⟩ := (subhandleTube_overlap p hp S a b).mp (he.trans hb.symm)
      have hn : ‖a.1.val‖ = 1 :=
        (congrArg (fun z : closedBall (0 : ℂ) 1 ↦ ‖z.val‖) hu).trans
          (norm_eq_of_mem_sphere u)
      (ne_of_lt (show ‖a.1.val‖ < 1 from ha)) hn)
    (fun x hx ↦
      ((subhandleTube_union_annulusProduct p hp S).symm ▸ mem_univ x).elim
        (fun ⟨a, ha⟩ ↦
          have hn : ‖a.1.val‖ = 1 := le_antisymm
            (mem_closedBall_zero_iff.mp a.1.property)
            (le_of_not_gt (fun h ↦ hx ⟨a, h, ha⟩))
          let u : sphere (0 : ℂ) 1 := ⟨a.1.val, mem_sphere_zero_iff_norm.mpr hn⟩
          ⟨((u, 1), a.2), (subhandleAnnulusProduct_inner p hp S u a.2).trans ha⟩)
        id)

/-- The outer annulus product is the unchanged original lateral
boundary throughout the interpolation (X l.1445–1451). -/
theorem subhandleAnnulusProduct_outer (u : sphere (0 : ℂ) 1) (t : I) :
    subhandleAnnulusProduct p hp S ((u, 0), t) =
      (t, subhandleEndAnnulus p hp S 0 (u, 0)) := by
  exact Prod.ext rfl (subhandleCrossSectionIsotopy_frontier p hp S t _
    ((footCrossSection_subhandleEndAnnulus p hp S 0 (u, 0)).symm ▸
      (subhandleEndPlaneAnnulus_zero_range p hp S 0 ▸ mem_range_self u)))

/-- Every whole cross-section of the thinner tube lies strictly inside
the original square, including the tube's boundary circle
(X l.1445–1451). -/
theorem subhandleTube_mem_interior (z : closedBall (0 : ℂ) 1) (t : I) :
    footCrossSection (subhandleTube p hp S (z, t)).2 ∈
      interior (range footCrossSection) :=
  let e := (footCrossSection_closed.isEmbedding.toHomeomorph.symm.trans
    ((subhandleCrossSectionIsotopy p hp S).homeomorph t)).trans
      footCrossSection_closed.isEmbedding.toHomeomorph
  by simpa only [e, Homeomorph.trans_apply, Homeomorph.symm_apply_apply,
      Topology.IsEmbedding.toHomeomorph_apply_coe, AmbientIsotopy.homeomorph_apply,
      subhandleTube, ContinuousMap.comp_apply, Homeomorph.coe_toContinuousMap,
      AmbientIsotopy.totalHomeomorph_apply, ContinuousMap.coe_mk]
    using (Homeomorph.coe_apply_mem_interior_iff e (E := ℂ) (F := ℂ) rfl
      (footCrossSection_closed.isEmbedding.toHomeomorph (innerFoot p hp S 0 z))).mpr
        (innerFootPlane_mem_interior p hp S 0 z)

/-- The whole thinner tube avoids all four original lateral square
edges, including its own lateral cylinder (X l.1445–1451). -/
theorem subhandleTube_parameters_strict (z : closedBall (0 : ℂ) 1) (t : I) :
    (subhandleTube p hp S (z, t)).2.1.val ∈ Ioo (0 : ℝ) 1 ∧
      (subhandleTube p hp S (z, t)).2.2.val ∈ Ioo (0 : ℝ) 1 :=
  have h : footCrossSection (subhandleTube p hp S (z, t)).2 ∈
      interior (Complex.Rectangle 0 ⟨1, 1⟩) :=
    footCrossSection_range ▸ subhandleTube_mem_interior p hp S z t
  have he : footCrossSection (subhandleTube p hp S (z, t)).2 =
      ⟨(subhandleTube p hp S (z, t)).2.1.val,
        (subhandleTube p hp S (z, t)).2.2.val⟩ := rfl
  by simpa only [he, Complex.interior_rectangle
      (by norm_num : (0 : ℂ).re ≤ (⟨1, 1⟩ : ℂ).re)
      (by norm_num : (0 : ℂ).im ≤ (⟨1, 1⟩ : ℂ).im),
    Complex.mem_reProdIm, Complex.zero_re, Complex.zero_im] using h

/-- The affine interval coordinate from the lower to the upper original
handle foot (X l.1445–1451). -/
def subhandleNormalCoordinates : I ≃ₜ Normal :=
  (iccHomeoI (-(1 / 8) : ℝ) (1 / 8) (by norm_num)).symm

/-- Reorder the cross-section and interval into the actual original
band-block coordinates (X l.1445–1451). -/
def subhandleBlockCoordinates : (I × (I × I)) ≃ₜ (I × I × Normal) where
  toFun q := (q.2.1, q.2.2, subhandleNormalCoordinates q.1)
  invFun q := (subhandleNormalCoordinates.symm q.2.2, q.1, q.2.1)
  left_inv q := Prod.ext (subhandleNormalCoordinates.symm_apply_apply q.1) rfl
  right_inv q := Prod.ext rfl (Prod.ext rfl
    (subhandleNormalCoordinates.apply_symm_apply q.2.2))
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The lower level is exactly the original lower foot (X l.1445–1451). -/
@[simp] theorem subhandleBlockCoordinates_zero (q : I × I) :
    subhandleBlockCoordinates (0, q) = (q.1, q.2, footLevel 0) :=
  Prod.ext rfl (Prod.ext rfl (Subtype.ext (by
    norm_num [subhandleBlockCoordinates, subhandleNormalCoordinates, footLevel])))

/-- The upper level is exactly the original upper foot (X l.1445–1451). -/
@[simp] theorem subhandleBlockCoordinates_one (q : I × I) :
    subhandleBlockCoordinates (1, q) = (q.1, q.2, footLevel 1) :=
  Prod.ext rfl (Prod.ext rfl (Subtype.ext (by
    norm_num [subhandleBlockCoordinates, subhandleNormalCoordinates, footLevel])))

/-- The original whole band block in the bar, with interval first
(X l.1445–1451). -/
def subhandleBlockInBar : C(I × (I × I), Bar p hp) :=
  (thickening p hp).comp subhandleBlockCoordinates.toContinuousMap

private theorem subhandleBlockInBar_closed : IsClosedEmbedding (subhandleBlockInBar p hp) :=
  (thickening_closed p hp).comp subhandleBlockCoordinates.isClosedEmbedding

/-- The original block meets its cut complement precisely at the two
end times, including the lateral edges (X l.1445–1451). -/
theorem subhandleBlockInBar_mem_cutComplement (q : I × (I × I)) :
    subhandleBlockInBar p hp q ∈ cutComplement p hp ↔ q.1 = 0 ∨ q.1 = 1 := by
  change ¬thickening p hp (subhandleBlockCoordinates q) ∈
    thickening p hp '' {r | r.2.2.val ∈ Ioo (-(1 / 8) : ℝ) (1 / 8)} ↔ _
  rw [(thickening_closed p hp).injective.mem_set_image]
  change ¬ ((-(1 / 8) : ℝ) < (1 / 8 - -(1 / 8)) * q.1.val + -(1 / 8) ∧
    (1 / 8 - -(1 / 8)) * q.1.val + -(1 / 8) < 1 / 8) ↔ _
  exact ⟨fun h ↦ (not_and_or.mp h).elim
    (fun hlo ↦ Or.inl (Subtype.ext (show q.1.val = (0 : ℝ) from
      le_antisymm (by linarith) q.1.property.1)))
    (fun hhi ↦ Or.inr (Subtype.ext (show q.1.val = (1 : ℝ) from
      le_antisymm q.1.property.2 (by linarith)))),
    fun h ↦ h.elim (fun h₀ ↦ by norm_num [h₀]) (fun h₁ ↦ by norm_num [h₁])⟩

/-- The thinner connecting handle in the actual satellite bar
(X l.1445–1451). -/
def subhandleInBar : C(closedBall (0 : ℂ) 1 × I, Bar p hp) :=
  (subhandleBlockInBar p hp).comp (subhandleTube p hp S)

/-- The whole annulus-product complement in the actual satellite bar
(X l.1445–1451). -/
def subhandleAnnulusProductInBar : C((sphere (0 : ℂ) 1 × I) × I, Bar p hp) :=
  (subhandleBlockInBar p hp).comp (subhandleAnnulusProduct p hp S)

/-- The actual thinner handle is closed embedded (X l.1445–1451). -/
theorem subhandleInBar_closed : IsClosedEmbedding (subhandleInBar p hp S) :=
  (subhandleBlockInBar_closed p hp).comp (subhandleTube_closed p hp S)

/-- The actual whole annulus product is closed embedded (X l.1445–1451). -/
theorem subhandleAnnulusProductInBar_closed :
    IsClosedEmbedding (subhandleAnnulusProductInBar p hp S) :=
  (subhandleBlockInBar_closed p hp).comp (subhandleAnnulusProduct_closed p hp S)

/-- The thinner tube meets the retained cut complement only in its two
whole feet (X l.1445–1451). -/
theorem subhandleInBar_mem_cutComplement (q : closedBall (0 : ℂ) 1 × I) :
    subhandleInBar p hp S q ∈ cutComplement p hp ↔ q.2 = 0 ∨ q.2 = 1 :=
  subhandleBlockInBar_mem_cutComplement p hp (subhandleTube p hp S q)

/-- The complete annulus product meets the retained cut complement
only in its two end annuli (X l.1445–1451). -/
theorem subhandleAnnulusProductInBar_mem_cutComplement (q : (sphere (0 : ℂ) 1 × I) × I) :
    subhandleAnnulusProductInBar p hp S q ∈ cutComplement p hp ↔ q.2 = 0 ∨ q.2 = 1 :=
  subhandleBlockInBar_mem_cutComplement p hp (subhandleAnnulusProduct p hp S q)

/-- The thinner handle, including both feet and its lateral cylinder,
misses the intrinsic boundary of the actual bar (X l.1445–1451). -/
theorem subhandleInBar_notMem_boundary (q : closedBall (0 : ℂ) 1 × I) :
    subhandleInBar p hp S q ∉ (𝓡∂ 3).boundary (Bar p hp) :=
  have h := subhandleTube_parameters_strict p hp S q.1 q.2
  have h₀ : (subhandleTube p hp S q).2.1 ≠ 0 :=
    fun he ↦ (ne_of_gt h.1.1) (congrArg Subtype.val he)
  have h₁ : (subhandleTube p hp S q).2.1 ≠ 1 :=
    fun he ↦ (ne_of_lt h.1.2) (congrArg Subtype.val he)
  have ht₀ : (subhandleTube p hp S q).2.2 ≠ 0 :=
    fun he ↦ (ne_of_gt h.2.1) (congrArg Subtype.val he)
  have ht₁ : (subhandleTube p hp S q).2.2 ≠ 1 :=
    fun he ↦ (ne_of_lt h.2.2) (congrArg Subtype.val he)
  fun hb ↦
    ((thickening_mem_boundarySurface_iff p hp _ _ _).mp
      ((BarAtlas.boundary_eq_boundarySurface p hp) ▸ hb)).elim ht₀
      (fun he ↦ he.elim ht₁ (fun he ↦ he.elim h₀ h₁))

/-- The actual lower foot retains its selected inner disk exactly
(X l.1445–1451). -/
@[simp] theorem subhandleInBar_zero (z : closedBall (0 : ℂ) 1) :
    subhandleInBar p hp S (z, 0) = foot p hp 0 (innerFoot p hp S 0 z) := by
  simp only [subhandleInBar, ContinuousMap.comp_apply, subhandleTube_zero,
    subhandleBlockInBar, Homeomorph.coe_toContinuousMap, subhandleBlockCoordinates_zero,
    foot, ContinuousMap.coe_mk, ContinuousMap.comp_apply]

/-- The actual upper foot retains the explicit radial change of its
selected disk parameters (X l.1445–1451). -/
@[simp] theorem subhandleInBar_one (z : closedBall (0 : ℂ) 1) :
    subhandleInBar p hp S (z, 1) =
      foot p hp 1 (innerFoot p hp S 1 (subhandleDiskComparison p hp S z)) := by
  simp only [subhandleInBar, ContinuousMap.comp_apply, subhandleTube_one,
    subhandleBlockInBar, Homeomorph.coe_toContinuousMap, subhandleBlockCoordinates_one,
    foot, ContinuousMap.coe_mk, ContinuousMap.comp_apply]

/-- The complementary product exhausts the original actual handle
outside the fibrewise open thinner tube (X l.1445–1451). -/
theorem subhandleAnnulusProductInBar_range :
    range (subhandleAnnulusProductInBar p hp S) =
      range (thickening p hp) \ (subhandleInBar p hp S '' {q | ‖q.1.val‖ < 1}) := by
  rw [subhandleAnnulusProductInBar, ContinuousMap.coe_comp, range_comp,
    subhandleAnnulusProduct_range,
    image_compl_eq_range_sdiff_image (subhandleBlockInBar_closed p hp).injective,
    ← image_comp]
  simp only [subhandleBlockInBar, subhandleInBar, ContinuousMap.coe_comp,
    Homeomorph.coe_toContinuousMap, EquivLike.range_comp]

/-- The two end times of the connecting handle (X l.1445–1451). -/
def subhandleEndTime (i : Fin 2) : I := if i = 0 then 0 else 1

/-- The lower disk parameters are unchanged; the upper disk uses the
radial comparison already forced by the outer annuli (X l.1445–1451). -/
def subhandleEndDiskComparison (i : Fin 2) :
    closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1 :=
  if i = 0 then Homeomorph.refl _ else subhandleDiskComparison p hp S

/-- The originally selected negative product, reparametrized at both
ends to match the thinner connecting tube. Its image is unchanged
(X l.1445–1451, 3421–3425). -/
def subhandleNegativeProduct (i : Fin 2) :
    C(closedBall (0 : ℂ) 1 × I, cutComplement p hp) :=
  (surfaceDiskProductAfterBoundaryIsotopy p hp S (innerFeetIsotopy p hp S).symm i).comp
    ((subhandleEndDiskComparison p hp S i).prodCongr (Homeomorph.refl I)).toContinuousMap

/-- Each whole negative product is still closed embedded
(X l.1445–1451, 3421–3425). -/
theorem subhandleNegativeProduct_closed (i : Fin 2) :
    IsClosedEmbedding (subhandleNegativeProduct p hp S i) :=
  (surfaceDiskProductAfterBoundaryIsotopy_closed p hp S (innerFeetIsotopy p hp S).symm i).comp
    ((subhandleEndDiskComparison p hp S i).prodCongr (Homeomorph.refl I)).isClosedEmbedding

/-- No selected product is replaced by a smaller image or an arbitrary
boundary rectangle (X l.1445–1451, 3421–3425). -/
theorem subhandleNegativeProduct_range (i : Fin 2) :
    range (subhandleNegativeProduct p hp S i) =
      range (surfaceDiskProductAfterBoundaryIsotopy p hp S (innerFeetIsotopy p hp S).symm i) := by
  simp only [subhandleNegativeProduct, ContinuousMap.coe_comp,
    Homeomorph.coe_toContinuousMap, EquivLike.range_comp]

/-- The two complete negative products stay disjoint
(X l.1445–1451, 3532–3541). -/
theorem subhandleNegativeProduct_disjoint : Pairwise fun i j ↦
    Disjoint (range (subhandleNegativeProduct p hp S i))
      (range (subhandleNegativeProduct p hp S j)) := by
  simpa only [subhandleNegativeProduct_range] using
    surfaceDiskProductAfterBoundaryIsotopy_disjoint p hp S (innerFeetIsotopy p hp S).symm

/-- Every old closed negative co-core neighborhood is still avoided
(X l.1445–1451, 3532–3541). -/
theorem subhandleNegativeProduct_notMem_neighborhoods (i : Fin 2)
    (q : closedBall (0 : ℂ) 1 × I) :
    subhandleNegativeProduct p hp S i q ∉
      exteriorInComplement p hp '' S.negativeDisks.neighborhoods :=
  surfaceDiskProductAfterBoundaryIsotopy_notMem_neighborhoods p hp S
    (innerFeetIsotopy p hp S).symm i
      (((subhandleEndDiskComparison p hp S i).prodCongr (Homeomorph.refl I)) q)

/-- The upper negative face is on the same original `Sigma_K`, with
its disk parameter change displayed explicitly (X l.3421–3425). -/
@[simp] theorem subhandleNegativeProduct_one (i : Fin 2) (z : closedBall (0 : ℂ) 1) :
    subhandleNegativeProduct p hp S i (z, 1) =
      exteriorInComplement p hp
        (S.surface.incl (S.surfaceDiskCoordinates i (subhandleEndDiskComparison p hp S i z).val)) :=
  surfaceDiskProductAfterBoundaryIsotopy_one p hp S (innerFeetIsotopy p hp S).symm i
    (subhandleEndDiskComparison p hp S i z)

/-- Exact lower face after the same disk change at both product ends
(X l.1445–1451, 3421–3425). -/
@[simp] theorem subhandleNegativeProduct_zero (i : Fin 2) (z : closedBall (0 : ℂ) 1) :
    subhandleNegativeProduct p hp S i (z, 0) =
      feetInComplement p hp (i, innerFoot p hp S i (subhandleEndDiskComparison p hp S i z)) :=
  selectedProduct_zero_eq_innerFoot p hp S i (subhandleEndDiskComparison p hp S i z)

/-- Both disk faces of the thinner handle glue pointwise to the
original negative products in the actual bar
(X l.1445–1451, 3421–3425). -/
theorem subhandleInBar_glues_negativeProduct (i : Fin 2) (z : closedBall (0 : ℂ) 1) :
    subhandleInBar p hp S (z, subhandleEndTime i) =
      (subhandleNegativeProduct p hp S i (z, 0)).val := by
  rw [subhandleNegativeProduct_zero]
  fin_cases i <;> simp [subhandleEndTime, subhandleEndDiskComparison, feetInComplement]

/-- The inner boundary of the full annulus-product complement joins
the selected negative products at both ends, using the same disk
parameters as the connecting handle (X l.1445–1451, 3421–3425). -/
theorem subhandleAnnulusProductInBar_glues_negativeProduct (i : Fin 2)
    (u : sphere (0 : ℂ) 1) :
    subhandleAnnulusProductInBar p hp S ((u, 1), subhandleEndTime i) =
      (subhandleNegativeProduct p hp S i
        (⟨u.val, sphere_subset_closedBall u.property⟩, 0)).val := by
  exact (congrArg (subhandleBlockInBar p hp)
    (subhandleAnnulusProduct_inner p hp S u (subhandleEndTime i))).trans
      (subhandleInBar_glues_negativeProduct p hp S i _)

/-- The intersection with the cut complement is exactly the two
selected tube feet, with their retained parameters (X l.1445–1451). -/
theorem subhandleInBar_inter_cutComplement :
    range (subhandleInBar p hp S) ∩ cutComplement p hp =
      range (fun z ↦ subhandleInBar p hp S (z, 0)) ∪
        range (fun z ↦ subhandleInBar p hp S (z, 1)) := by
  exact subset_antisymm
    (fun _ ⟨⟨q, hq⟩, hx⟩ ↦
      ((subhandleInBar_mem_cutComplement p hp S q).mp (hq.symm ▸ hx)).elim
        (fun ht ↦ Or.inl ⟨q.1, (congrArg (fun t ↦ subhandleInBar p hp S (q.1, t))
          ht.symm).trans hq⟩)
        (fun ht ↦ Or.inr ⟨q.1, (congrArg (fun t ↦ subhandleInBar p hp S (q.1, t))
          ht.symm).trans hq⟩))
    (fun _ hx ↦ hx.elim
      (fun ⟨z, hz⟩ ↦ ⟨⟨(z, 0), hz⟩, hz ▸
        (subhandleInBar_mem_cutComplement p hp S (z, 0)).mpr (Or.inl rfl)⟩)
      (fun ⟨z, hz⟩ ↦ ⟨⟨(z, 1), hz⟩, hz ▸
        (subhandleInBar_mem_cutComplement p hp S (z, 1)).mpr (Or.inr rfl)⟩))

/-- A homeomorphism from the entire annulus product onto the exact
complement in the actual original handle (X l.1445–1451). -/
def subhandleAnnulusProductHomeomorph : ((sphere (0 : ℂ) 1 × I) × I) ≃ₜ
    ↥(range (thickening p hp) \ (subhandleInBar p hp S '' {q | ‖q.1.val‖ < 1})) :=
  (subhandleAnnulusProductInBar_closed p hp S).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (subhandleAnnulusProductInBar_range p hp S))

end ExoticS4.KnotBar.Satellite.MarkedSatellite.BandDisk.CollarAbsorption
