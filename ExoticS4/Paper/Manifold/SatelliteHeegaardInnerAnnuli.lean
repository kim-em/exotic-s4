import ExoticS4.Paper.Manifold.SatelliteHeegaardInnerFeet
import ExoticS4.Paper.Manifold.PlanarNestedDisks
import TauCeti.Analysis.Complex.Rectangle

/-! # The annular complements of the selected C7 inner feet

In the original square cross-section of each actual boundary-handle
foot, the selected inner disk is a Jordan disk strictly inside the
square. Its complement is a closed annulus by the proved planar annulus
theorem (X l.1445–1451). No matching to the whole foot is required.
-/

open Set Topology TauCeti Metric
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.BandDisk.CollarAbsorption

/-- Plane coordinates on the original square cross-section of the
actual boundary handle (X l.1445–1451). -/
def footCrossSection : C(I × I, ℂ) :=
  ⟨fun q ↦ ⟨q.1.val, q.2.val⟩, Complex.equivRealProdCLM.symm.continuous.comp
    ((continuous_subtypeVal.comp continuous_fst).prodMk
      (continuous_subtypeVal.comp continuous_snd))⟩

/-- The square coordinates are a closed embedding (X l.1445–1451). -/
theorem footCrossSection_closed : IsClosedEmbedding footCrossSection := by
  exact footCrossSection.continuous.isClosedEmbedding fun _ _ h ↦
    Prod.ext (Subtype.ext (congrArg Complex.re h)) (Subtype.ext (congrArg Complex.im h))

/-- The original square is the closed complex rectangle with corners
zero and `1 + I` (X l.1445–1451). -/
theorem footCrossSection_range :
    range footCrossSection = Complex.Rectangle 0 ⟨1, 1⟩ := by
  exact subset_antisymm
    (fun _ ⟨q, hq⟩ ↦ hq ▸
      (Complex.mem_rectangle_iff (z := 0) (w := ⟨1, 1⟩)
        (by norm_num) (by norm_num)).mpr ⟨q.1.property, q.2.property⟩)
    (fun z hz ↦ let h := (Complex.mem_rectangle_iff (z := 0) (w := ⟨1, 1⟩)
        (by norm_num) (by norm_num)).mp hz
      ⟨(⟨z.re, h.1⟩, ⟨z.im, h.2⟩), Complex.ext rfl rfl⟩)

private theorem footCrossSection_interior_nonempty :
    (interior (range footCrossSection)).Nonempty := by
  simpa only [footCrossSection_range] using
    Complex.interior_rectangle_nonempty
      (by norm_num : (0 : ℂ).re ≠ (⟨1, 1⟩ : ℂ).re)
      (by norm_num : (0 : ℂ).im ≠ (⟨1, 1⟩ : ℂ).im)

private theorem footCrossSection_frontier_jordan :
    IsJordanCurve (frontier (range footCrossSection)) := by
  exact isJordanCurve_frontier_of_convex
    (footCrossSection_range.symm ▸ Complex.convex_rectangle 0 ⟨1, 1⟩)
    footCrossSection_interior_nonempty (isCompact_range footCrossSection.continuous).isBounded

variable (p : ℕ) (hp : Odd p) {g : ℕ}
  (S : RelativeHeegaardSplitting (Exterior p hp) 1 g)

/-- The selected inner disk in the plane coordinates of its original
square foot (X l.1445–1451). -/
def innerFootPlane (i : Fin 2) : C(closedBall (0 : ℂ) 1, ℂ) :=
  footCrossSection.comp (innerFoot p hp S i)

/-- The selected planar disk is closed embedded (X l.1445–1451). -/
theorem innerFootPlane_closed (i : Fin 2) : IsClosedEmbedding (innerFootPlane p hp S i) :=
  footCrossSection_closed.comp (innerFoot_closed p hp S i)

/-- Each whole selected disk lies strictly inside the original square
cross-section. Invariance of domain transports the torus-interior
condition, so no smoothness of the lower disk is needed (X l.1445–1451). -/
theorem innerFootPlane_mem_interior (i : Fin 2) (z : closedBall (0 : ℂ) 1) :
    innerFootPlane p hp S i z ∈ interior (range footCrossSection) :=
  letI := torusChartedSpace
  let e := footCrossSection_closed.isEmbedding.toHomeomorph.symm.trans
    (absorbedFootBoundary_closed p hp i).isEmbedding.toHomeomorph
  let q := innerFoot p hp S i z
  have he : (e (footCrossSection_closed.isEmbedding.toHomeomorph q)).val =
      absorbedFootBoundary i q := by
    simp only [e, Homeomorph.trans_apply, Homeomorph.symm_apply_apply,
      Topology.IsEmbedding.toHomeomorph_apply_coe]
  have hq : absorbedFootBoundary i q ∈ interior (range (absorbedFootBoundary i)) :=
    (absorbedFootBoundary_innerFoot p hp S i z).symm ▸
      innerFeetIsotopy_subset p hp S i (mem_image_of_mem _ (mem_range_self z))
  by simpa only [q, innerFootPlane, ContinuousMap.comp_apply,
      Topology.IsEmbedding.toHomeomorph_apply_coe] using
    (Homeomorph.coe_apply_mem_interior_iff e
      (E := ℂ) (F := EuclideanSpace ℝ (Fin 2)) (by simp)
      (footCrossSection_closed.isEmbedding.toHomeomorph q)).mp (he.symm ▸ hq)

/-- The whole closed region between the original square foot and its
selected inner disk is an annulus, with its actual two boundary curves
(X l.1445–1451). -/
theorem exists_innerFootPlaneAnnulus (i : Fin 2) :
    ∃ Φ : sphere (0 : ℂ) 1 × I ≃ₜ
        ↥(range footCrossSection \ interior (range (innerFootPlane p hp S i))),
      (fun q ↦ (Φ q).val) '' (univ ×ˢ {0}) = frontier (range footCrossSection) ∧
      (fun q ↦ (Φ q).val) '' (univ ×ˢ {1}) = frontier (range (innerFootPlane p hp S i)) :=
  exists_planarDiskComplementAnnulus (innerFootPlane p hp S i)
    (innerFootPlane_closed p hp S i).isEmbedding
    (isCompact_range footCrossSection.continuous) footCrossSection_interior_nonempty
    footCrossSection_frontier_jordan
    (fun _ ⟨z, hz⟩ ↦ hz ▸ innerFootPlane_mem_interior p hp S i z)

/-- The annular complement can be parametrized with exactly the given
selected disk-boundary parametrization at its inner end
(X l.1445–1451). -/
theorem exists_innerFootPlaneAnnulus_innerParam (i : Fin 2) :
    ∃ Φ : sphere (0 : ℂ) 1 × I ≃ₜ
        ↥(range footCrossSection \ interior (range (innerFootPlane p hp S i))),
      ∀ u, (Φ (u, 1)).val =
        footCrossSection (innerFoot p hp S i ⟨u.val, sphere_subset_closedBall u.property⟩) :=
  exists_planarDiskComplementAnnulus_innerParam (innerFootPlane p hp S i)
    (innerFootPlane_closed p hp S i).isEmbedding
    (isCompact_range footCrossSection.continuous) footCrossSection_interior_nonempty
    footCrossSection_frontier_jordan
    (fun _ ⟨z, hz⟩ ↦ hz ▸ innerFootPlane_mem_interior p hp S i z)

/-- The selected complementary annulus with its exact inner boundary
parametrization (X l.1445–1451). -/
def innerFootPlaneAnnulus (i : Fin 2) : sphere (0 : ℂ) 1 × I ≃ₜ
    ↥(range footCrossSection \ interior (range (innerFootPlane p hp S i))) :=
  (exists_innerFootPlaneAnnulus_innerParam p hp S i).choose

/-- Pointwise agreement on the whole inner boundary circle
(X l.1445–1451). -/
@[simp] theorem innerFootPlaneAnnulus_one (i : Fin 2) (u : sphere (0 : ℂ) 1) :
    (innerFootPlaneAnnulus p hp S i (u, 1)).val =
      footCrossSection (innerFoot p hp S i ⟨u.val, sphere_subset_closedBall u.property⟩) :=
  (exists_innerFootPlaneAnnulus_innerParam p hp S i).choose_spec u

/-- The annulus in the original square foot coordinates, as a
homeomorphism onto exactly the region outside the inner disk's interior
(X l.1445–1451). -/
def innerFootAnnulusHomeomorph (i : Fin 2) : sphere (0 : ℂ) 1 × I ≃ₜ
    ↥(footCrossSection ⁻¹'
      (range footCrossSection \ interior (range (innerFootPlane p hp S i)))) :=
  (innerFootPlaneAnnulus p hp S i).trans
    (footCrossSection_closed.isEmbedding.homeomorphOfSubsetRange sdiff_subset).symm

/-- The annulus as a closed embedded subset of the original square
cross-section (X l.1445–1451). -/
def innerFootAnnulus (i : Fin 2) : C(sphere (0 : ℂ) 1 × I, I × I) :=
  (⟨Subtype.val, continuous_subtypeVal⟩ : C(_, I × I)).comp
    (innerFootAnnulusHomeomorph p hp S i).toContinuousMap

/-- The square-coordinate annulus is closed embedded (X l.1445–1451). -/
theorem innerFootAnnulus_closed (i : Fin 2) :
    IsClosedEmbedding (innerFootAnnulus p hp S i) := by
  exact (innerFootAnnulus p hp S i).continuous.isClosedEmbedding
    (Subtype.val_injective.comp (innerFootAnnulusHomeomorph p hp S i).injective)

/-- Exact agreement with the planar annulus after returning to the
original square coordinates (X l.1445–1451). -/
@[simp] theorem footCrossSection_innerFootAnnulus (i : Fin 2)
    (q : sphere (0 : ℂ) 1 × I) :
    footCrossSection (innerFootAnnulus p hp S i q) =
      (innerFootPlaneAnnulus p hp S i q).val := by
  exact congrArg Subtype.val
    ((footCrossSection_closed.isEmbedding.homeomorphOfSubsetRange sdiff_subset).apply_symm_apply
      (innerFootPlaneAnnulus p hp S i q))

/-- The annulus glues exactly to the given selected inner disk along
its whole boundary circle (X l.1445–1451). -/
@[simp] theorem innerFootAnnulus_one (i : Fin 2) (u : sphere (0 : ℂ) 1) :
    innerFootAnnulus p hp S i (u, 1) =
      innerFoot p hp S i ⟨u.val, sphere_subset_closedBall u.property⟩ := by
  exact footCrossSection_closed.injective
    ((footCrossSection_innerFootAnnulus p hp S i (u, 1)).trans
      (innerFootPlaneAnnulus_one p hp S i u))

/-- The inner end of the annulus agrees pointwise with the lower end
of the original selected negative product, in the actual cut complement
(X l.1445–1451, 3421–3425). -/
theorem innerFootAnnulus_glues_selectedProduct (i : Fin 2) (u : sphere (0 : ℂ) 1) :
    feetInComplement p hp (i, innerFootAnnulus p hp S i (u, 1)) =
      surfaceDiskProductAfterBoundaryIsotopy p hp S (innerFeetIsotopy p hp S).symm i
        (⟨u.val, sphere_subset_closedBall u.property⟩, 0) := by
  simp only [innerFootAnnulus_one, selectedProduct_zero_eq_innerFoot]

/-- The complete annulus, embedded in its actual foot of the cut
complement (X l.1445–1451). -/
def innerFootAnnulusInComplement (i : Fin 2) :
    C(sphere (0 : ℂ) 1 × I, cutComplement p hp) :=
  (feetInComplement p hp).comp
    ⟨fun q ↦ (i, innerFootAnnulus p hp S i q),
      continuous_const.prodMk (innerFootAnnulus p hp S i).continuous⟩

/-- The whole annulus remains closed embedded in the actual foot
(X l.1445–1451). -/
theorem innerFootAnnulusInComplement_closed (i : Fin 2) :
    IsClosedEmbedding (innerFootAnnulusInComplement p hp S i) := by
  exact (innerFootAnnulusInComplement p hp S i).continuous.isClosedEmbedding
    (fun _ _ h ↦ (innerFootAnnulus_closed p hp S i).injective
      (congrArg Prod.snd ((feetInComplement_closed p hp).injective h)))

/-- Both square parameters of every selected inner-foot point are
strictly between the original edges. This includes the whole closed
disk and its boundary (X l.1445–1451). -/
theorem innerFoot_parameters_strict (i : Fin 2) (z : closedBall (0 : ℂ) 1) :
    (innerFoot p hp S i z).1.val ∈ Ioo (0 : ℝ) 1 ∧
      (innerFoot p hp S i z).2.val ∈ Ioo (0 : ℝ) 1 :=
  have h : innerFootPlane p hp S i z ∈ interior (Complex.Rectangle 0 ⟨1, 1⟩) :=
    footCrossSection_range ▸ innerFootPlane_mem_interior p hp S i z
  have he : innerFootPlane p hp S i z =
      ⟨(innerFoot p hp S i z).1.val, (innerFoot p hp S i z).2.val⟩ := rfl
  by simpa only [he, Complex.interior_rectangle
      (by norm_num : (0 : ℂ).re ≤ (⟨1, 1⟩ : ℂ).re)
      (by norm_num : (0 : ℂ).im ≤ (⟨1, 1⟩ : ℂ).im),
    Complex.mem_reProdIm, Complex.zero_re, Complex.zero_im]
    using h

/-- The two whole annuli are disjoint, since they lie in the paired
disjoint actual feet (X l.1445–1451). -/
theorem innerFootAnnulusInComplement_disjoint : Pairwise fun i j ↦
    Disjoint (range (innerFootAnnulusInComplement p hp S i))
      (range (innerFootAnnulusInComplement p hp S j)) := by
  exact fun _i _j hij ↦ disjoint_range_iff.mpr fun _ _ h ↦
    hij (congrArg Prod.fst ((feetInComplement_closed p hp).injective h))

end ExoticS4.KnotBar.Satellite.MarkedSatellite.BandDisk.CollarAbsorption
