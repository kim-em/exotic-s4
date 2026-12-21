import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import TauCeti.Analysis.Complex.Conformal.Jordan.Annulus

/-! # Planar annuli outside embedded disks

The interior and frontier of an embedded closed disk are determined by
invariance of domain. This identifies its filled hull and allows the
proved planar annulus theorem to be applied to the inner disks in the
C7 boundary-handle feet (X l.1445–1451).
-/

open Set Topology Metric TauCeti
open scoped unitInterval

noncomputable section

namespace ExoticS4.KnotBar

variable (f : C(closedBall (0 : ℂ) 1, ℂ)) (hf : IsEmbedding f)

/-- Parametrization of the boundary of an embedded disk (X l.1445–1451). -/
def planarDiskBoundary : C(sphere (0 : ℂ) 1, ℂ) :=
  f.comp ⟨fun z ↦ ⟨z.val, sphere_subset_closedBall z.property⟩,
    continuous_subtypeVal.subtype_mk _⟩

include hf in
/-- Boundary points of the parameter disk are exactly frontier points
of the embedded disk, by invariance of domain (X l.1445–1451). -/
theorem planarDisk_mem_frontier (z : closedBall (0 : ℂ) 1) :
    f z ∈ frontier (range f) ↔ ‖z.val‖ = 1 := by
  simpa only [Topology.IsEmbedding.toHomeomorph_apply_coe,
    frontier_closedBall (0 : ℂ) (by norm_num : (1 : ℝ) ≠ 0),
    mem_sphere_zero_iff_norm] using
    Homeomorph.coe_apply_mem_frontier_iff hf.toHomeomorph (E := ℂ) (F := ℂ) rfl z

include hf in
/-- The boundary parametrization covers the whole frontier of the disk
image (X l.1445–1451). -/
theorem planarDiskBoundary_range : range (planarDiskBoundary f) = frontier (range f) := by
  exact subset_antisymm
    (fun _ ⟨z, hz⟩ ↦ hz ▸ (planarDisk_mem_frontier f hf
      ⟨z.val, sphere_subset_closedBall z.property⟩).mpr
        (mem_sphere_zero_iff_norm.mp z.property))
    (fun x hx ↦ let ⟨z, hz⟩ :=
        (isCompact_range f.continuous).isClosed.frontier_subset hx
      ⟨⟨z.val, mem_sphere_zero_iff_norm.mpr
        ((planarDisk_mem_frontier f hf z).mp (hz.symm ▸ hx))⟩, hz⟩)

include hf in
/-- The frontier of a planar embedded closed disk is a Jordan curve
(X l.1445–1451). -/
theorem planarDisk_frontier_jordan : IsJordanCurve (frontier (range f)) := by
  exact (planarDiskBoundary_range f hf) ▸
    (sphereCircleHomeomorph 0 one_pos).isJordanCurve_range
      (planarDiskBoundary f).continuous
      (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj (hf.injective h)))

include hf in
/-- The image of a planar embedded disk has nonempty interior, by
invariance of domain (X l.1445–1451). -/
theorem planarDisk_interior_nonempty : (interior (range f)).Nonempty := by
  exact ⟨f ⟨0, by simp⟩, by simpa using
    (Homeomorph.coe_apply_mem_interior_iff hf.toHomeomorph
      (E := ℂ) (F := ℂ) rfl ⟨0, by simp⟩).mpr (by simp [interior_closedBall])⟩

include hf in
/-- The embedded disk is exactly the filled hull of its actual boundary
curve (X l.1445–1451). -/
theorem planarDisk_filledHull_frontier : filledHull (frontier (range f)) = range f := by
  exact (planarDisk_frontier_jordan f hf).filledHull_frontier_eq
    (isCompact_range f.continuous) (planarDisk_interior_nonempty f hf)

include hf in
/-- A disk strictly inside a compact Jordan domain leaves a closed
annulus. Both boundary components are the actual frontiers; no matching
of the two disk parametrizations is required (X l.1445–1451). -/
theorem exists_planarDiskComplementAnnulus {A : Set ℂ} (hA : IsCompact A)
    (hAi : (interior A).Nonempty) (hAj : IsJordanCurve (frontier A))
    (hsub : range f ⊆ interior A) :
    ∃ Φ : sphere (0 : ℂ) 1 × I ≃ₜ ↥(A \ interior (range f)),
      (fun q ↦ (Φ q).val) '' (univ ×ˢ {0}) = frontier A ∧
      (fun q ↦ (Φ q).val) '' (univ ×ˢ {1}) = frontier (range f) :=
  let houter := hAj.filledHull_frontier_eq hA hAi
  let hinner := planarDisk_filledHull_frontier f hf
  let ⟨Φ, hΦ₀, hΦ₁⟩ := hAj.exists_homeomorph_sphere_prod_unitInterval
    (planarDisk_frontier_jordan f hf)
    (by simpa only [houter, self_sdiff_frontier] using
      ((isCompact_range f.continuous).isClosed.frontier_subset.trans hsub))
  ⟨Φ.trans (Homeomorph.setCongr (by rw [houter, hinner, self_sdiff_frontier])), hΦ₀, hΦ₁⟩

include hf in
/-- The boundary map is a closed embedding with its given disk
parametrization (X l.1445–1451). -/
theorem planarDiskBoundary_closed : IsClosedEmbedding (planarDiskBoundary f) := by
  exact (planarDiskBoundary f).continuous.isClosedEmbedding
    (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj (hf.injective h)))

include hf in
/-- The complementary annulus can use the original disk's boundary
parametrization on its inner end. The original outer foot need not have
any prescribed parametrization (X l.1445–1451). -/
theorem exists_planarDiskComplementAnnulus_innerParam {A : Set ℂ} (hA : IsCompact A)
    (hAi : (interior A).Nonempty) (hAj : IsJordanCurve (frontier A))
    (hsub : range f ⊆ interior A) :
    ∃ Φ : sphere (0 : ℂ) 1 × I ≃ₜ ↥(A \ interior (range f)),
      ∀ u, (Φ (u, 1)).val = planarDiskBoundary f u :=
  let ⟨Φ, _, hΦ₁⟩ := exists_planarDiskComplementAnnulus f hf hA hAi hAj hsub
  let s : C(sphere (0 : ℂ) 1, ℂ) :=
    ⟨fun u ↦ (Φ (u, 1)).val,
      continuous_subtypeVal.comp (Φ.continuous.comp (continuous_id.prodMk continuous_const))⟩
  have hs : IsEmbedding s :=
    (Topology.IsEmbedding.subtypeVal.comp Φ.isEmbedding).comp (isEmbedding_prodMkLeft (1 : I))
  have hsrange : range s = frontier (range f) := by
    simpa only [prod_singleton, ← image_comp, image_univ, ← range_comp, s,
      ContinuousMap.coe_mk, Function.comp_def]
      using hΦ₁
  let es := hs.toHomeomorph.trans (Homeomorph.setCongr hsrange)
  let ef := (planarDiskBoundary_closed f hf).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (planarDiskBoundary_range f hf))
  let b := ef.trans es.symm
  have hb (u) : (Φ (b u, 1)).val = planarDiskBoundary f u :=
    congrArg Subtype.val (es.apply_symm_apply (ef u))
  ⟨(b.prodCongr (Homeomorph.refl I)).trans Φ, hb⟩

end ExoticS4.KnotBar
