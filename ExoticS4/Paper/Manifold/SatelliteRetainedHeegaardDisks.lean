import ExoticS4.Paper.Manifold.SatellitePositiveHandleAttachment
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective

/-! # Retaining the exterior co-core coordinates in the actual bar

The old co-core thickenings lie off the contact annulus. The original
exterior inclusion therefore carries their entire ambient neighborhoods
smoothly into the fixed bar atlas (X l.1445–1451, 3532–3541).
No smoothness of the negative compression homeomorphism is needed.
-/

open Set Topology TauCeti Metric
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.BandDisk.CollarAbsorption

variable (p : ℕ) (hp : Odd p)

private theorem exteriorInclusion_local {x : Exterior p hp}
    (hx : x ∈ ExteriorBank.away p hp) :
    IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ (fromExterior p hp) x := by
  exact IsLocalDiffeomorphAt.of_comp_right
    (e := (Subtype.val : ExteriorBank.away p hp → Exterior p hp))
    (f := fromExterior p hp) (BarAtlas.exterior_local p hp ⟨x, hx⟩)
    (isLocalDiffeomorph_subtype_val ⟨x, hx⟩)

/-- The original exterior inclusion, as a partial diffeomorphism off the
closed contact annulus. It retains the existing smooth structures
(X l.1445–1451). -/
def retainedExteriorDiffeomorph :
    PartialDiffeomorph (𝓡∂ 3) (𝓡∂ 3) (Exterior p hp) (Bar p hp) ∞ :=
  letI : Nonempty (Exterior p hp) := ⟨knotBoundary p hp (1, 1)⟩
  (show IsLocalDiffeomorphOn (𝓡∂ 3) (𝓡∂ 3) ∞ (fromExterior p hp)
    (ExteriorBank.away p hp) from fun x ↦ exteriorInclusion_local p hp x.property)
    |>.partialDiffeomorphOfInjOn (ExteriorBank.away p hp).isOpen
      (fromExterior_closed p hp).injective.injOn

private theorem exteriorInterior_subset_away :
    (𝓡∂ 3).interior (Exterior p hp) ⊆ ExteriorBank.away p hp := by
  exact fun x hx ⟨q, hq⟩ ↦
    ((𝓡∂ 3).isBoundaryPoint_iff_not_isInteriorPoint x).mp
      (show x ∈ (𝓡∂ 3).boundary (Exterior p hp) from
        (ExteriorAtlas.boundary_eq_knotBoundary p hp).symm ▸
          (show x ∈ range (knotBoundary p hp) from
            ⟨(q.1, longitudeArc q.2), hq⟩)) hx

/-- The original exterior splitting surface remains smooth and immersive
in the actual bar before the boundary handle is added (X l.1445–1451,
3421–3425). This is the retained surface, of the original genus. -/
def retainedSurface {g : ℕ} (T : RelativeHeegaardSurface (Exterior p hp) g) :
    RelativeHeegaardSurface (Bar p hp) g where
  carrier := T.carrier
  orientation := T.orientation
  euler := T.euler
  incl := (fromExterior p hp).hom.comp T.incl
  embedding := (fromExterior_closed p hp).isEmbedding.comp T.embedding
  incl_smooth := fun x ↦
    (exteriorInclusion_local p hp
      (exteriorInterior_subset_away p hp (T.range_interior (mem_range_self x)))).contMDiffAt.comp x
        T.incl_smooth.contMDiffAt
  incl_immersive := fun x ↦
    have h := exteriorInclusion_local p hp
      (exteriorInterior_subset_away p hp (T.range_interior (mem_range_self x)))
    (mfderiv_comp x (h.mdifferentiableAt (by simp))
      (T.incl_smooth.mdifferentiableAt (by simp))).symm ▸
        (h.isInvertible_mfderiv (by simp)).injective.comp (T.incl_immersive x)
  range_interior := fun _ ⟨x, hx⟩ ↦ hx ▸
    (exteriorInclusion_local p hp
      (exteriorInterior_subset_away p hp (T.range_interior (mem_range_self x)))).isInteriorPoint_iff
      (by simp) |>.mp (T.range_interior (mem_range_self x))

variable {g n : ℕ} {T : RelativeHeegaardSurface (Exterior p hp) g}
  {side : Set (Exterior p hp)} (D : RelativeHeegaardDiskSystem T side n)

/-- Each old co-core has ambient smooth product coordinates in the actual
bar, restricted only away from the contact annulus (X l.1445–1451,
3532–3541). -/
def retainedDiskCoordinates (i : Fin n) :
    PartialDiffeomorph 𝓘(ℝ, ℂ × ℝ) (𝓡∂ 3) (ℂ × ℝ) (Bar p hp) ∞ :=
  ({ (D.disk i).toPartialEquiv with
      open_source := (D.disk i).open_source
      open_target := (D.disk i).open_target
      contMDiffOn_toFun := D.disk_smooth i
      contMDiffOn_invFun := D.disk_symm_smooth i } :
        PartialDiffeomorph 𝓘(ℝ, ℂ × ℝ) (𝓡∂ 3) (ℂ × ℝ) (Exterior p hp) ∞).trans
    (retainedExteriorDiffeomorph p hp)

/-- The retained coordinates extend beyond every point of the entire
closed old co-core thickening, including its end disks and lateral
annulus (X l.1445–1451, 3532–3541). -/
theorem retainedDiskCoordinates_source_contains (i : Fin n) :
    closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1 ⊆
      (retainedDiskCoordinates p hp D i).source := by
  exact fun q hq ↦ ⟨D.source_contains i hq,
    exteriorInterior_subset_away p hp
      (D.neighborhoods_subset_interior (mem_iUnion.mpr ⟨i, q, hq, rfl⟩))⟩

/-- Retention leaves the original co-core parametrization unchanged,
pointwise through the exterior inclusion (X l.1445–1451, 3532–3541). -/
@[simp] theorem retainedDiskCoordinates_apply (i : Fin n) (q : ℂ × ℝ) :
    retainedDiskCoordinates p hp D i q = fromExterior p hp (D.disk i q) := rfl

/-- Every specified part of an old product neighborhood has exactly its
original image in the bar (X l.1445–1451, 3532–3541). -/
theorem retainedDiskCoordinates_image (i : Fin n) (A : Set (ℂ × ℝ)) :
    retainedDiskCoordinates p hp D i '' A = fromExterior p hp '' (D.disk i '' A) := by
  exact (image_image (fromExterior p hp) (D.disk i) A).symm

/-- The old smooth disk system in the actual bar. Its surface is the
retained exterior surface, before attaching the new handle; no modified
splitting is asserted (X l.1445–1451, 3532–3541). -/
def retainedDiskSystem :
    RelativeHeegaardDiskSystem (retainedSurface p hp T) (fromExterior p hp '' side) n where
  disk := fun i ↦ (retainedDiskCoordinates p hp D i).toOpenPartialHomeomorph
  source_contains := retainedDiskCoordinates_source_contains p hp D
  disk_smooth := fun i ↦ (retainedDiskCoordinates p hp D i).contMDiffOn
  disk_symm_smooth := fun i ↦ (retainedDiskCoordinates p hp D i).symm.contMDiffOn
  disk_subset := fun i _ ⟨q, hq, he⟩ ↦
    ⟨D.disk i q, D.disk_subset i ⟨q, hq, rfl⟩, he⟩
  disk_disjoint := by
    intro i j hij
    change Disjoint (retainedDiskCoordinates p hp D i '' _)
      (retainedDiskCoordinates p hp D j '' _)
    simpa only [retainedDiskCoordinates_image] using
      (disjoint_image_iff (fromExterior_closed p hp).injective).mpr (D.disk_disjoint hij)
  meets_surface := by
    intro i
    change (retainedDiskCoordinates p hp D i '' _) ∩
      range ((fromExterior p hp) ∘ T.incl) = retainedDiskCoordinates p hp D i '' _
    rw [retainedDiskCoordinates_image, retainedDiskCoordinates_image, range_comp,
      ← image_inter (fromExterior_closed p hp).injective, D.meets_surface]
  nonseparating := by
    intro i
    change IsConnected (((fromExterior p hp) ∘ T.incl) ⁻¹'
      (retainedDiskCoordinates p hp D i '' _))ᶜ
    simpa only [retainedDiskCoordinates_image, preimage_comp,
      preimage_image_eq _ (fromExterior_closed p hp).injective] using D.nonseparating i

/-- The retained disk neighborhoods are exactly the exterior images of
the original neighborhoods (X l.1445–1451, 3532–3541). -/
theorem retainedDiskSystem_neighborhoods :
    (retainedDiskSystem p hp D).neighborhoods = fromExterior p hp '' D.neighborhoods := by
  simp only [RelativeHeegaardDiskSystem.neighborhoods, retainedDiskSystem,
    show ∀ i, ⇑(retainedDiskCoordinates p hp D i).toOpenPartialHomeomorph =
      ⇑(retainedDiskCoordinates p hp D i) from fun _ ↦ rfl,
    retainedDiskCoordinates_image, image_iUnion]

/-- Cutting the retained smooth disks in the old side commutes exactly
with its exterior inclusion, retaining the original end disks
(X l.1445–1451, 3532–3541). -/
theorem retainedDiskSystem_cutSide :
    (retainedDiskSystem p hp D).cutSide = fromExterior p hp '' D.cutSide := by
  simp only [RelativeHeegaardDiskSystem.cutSide, retainedDiskSystem,
    show ∀ i, ⇑(retainedDiskCoordinates p hp D i).toOpenPartialHomeomorph =
      ⇑(retainedDiskCoordinates p hp D i) from fun _ ↦ rfl,
    retainedDiskCoordinates_image, image_sdiff (fromExterior_closed p hp).injective,
    image_iUnion]

/-- The complete old compression retains its actual topology in the bar.
This homeomorphism is topological; no extra smoothness of a compression
map is required (X l.1445–1451, 3532–3541). -/
def retainedCutSideHomeomorph :
    (retainedDiskSystem p hp D).cutSide ≃ₜ D.cutSide :=
  (Homeomorph.setCongr (retainedDiskSystem_cutSide p hp D)).trans
    ((fromExterior_closed p hp).isEmbedding.homeomorphImage D.cutSide).symm

/-- The comparison of cut-open sides uses the original exterior
inclusion, pointwise (X l.1445–1451, 3532–3541). -/
theorem retainedCutSideHomeomorph_apply_val
    (x : (retainedDiskSystem p hp D).cutSide) :
    fromExterior p hp (retainedCutSideHomeomorph p hp D x).val = x.val := by
  exact congrArg Subtype.val
    (((fromExterior_closed p hp).isEmbedding.homeomorphImage D.cutSide).apply_symm_apply
      ((Homeomorph.setCongr (retainedDiskSystem_cutSide p hp D)) x))

variable (S : RelativeHeegaardSplitting (Exterior p hp) 1 g)

/-- The original complete positive compression, now inside the actual
bar. Its disk count remains `g`, before the extra boundary handle is
attached (X l.1445–1451). -/
def retainedPositiveCompression :
    (retainedDiskSystem p hp S.positiveDisks).cutSide ≃ₜ
      closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  (retainedCutSideHomeomorph p hp S.positiveDisks).trans S.positiveComplete

/-- The original complete negative compression in the actual bar, still
onto the original torus boundary times an interval. The extra handle's
complement has not been adjoined (X l.1445–1451, 3532–3541). -/
def retainedNegativeCompression :
    (retainedDiskSystem p hp S.negativeDisks).cutSide ≃ₜ
      ((𝓡∂ 3).boundary (Exterior p hp) × I) :=
  (retainedCutSideHomeomorph p hp S.negativeDisks).trans S.negativeComplete

/-- The retained negative compression has exactly the original zero-face
condition, expressed using the actual exterior inclusion
(X l.1445–1451, 3532–3541). -/
theorem retainedNegativeCompression_boundary
    (x : (retainedDiskSystem p hp S.negativeDisks).cutSide) :
    x.val ∈ fromExterior p hp '' (𝓡∂ 3).boundary (Exterior p hp) ↔
      (retainedNegativeCompression p hp S x).2 = 0 := by
  rw [← retainedCutSideHomeomorph_apply_val p hp S.negativeDisks x,
    (fromExterior_closed p hp).injective.mem_set_image]
  exact S.negative_boundary (retainedCutSideHomeomorph p hp S.negativeDisks x)

/-- The new connecting handle misses all the retained smooth negative
co-core neighborhoods, including their end disks (X l.3532–3541). -/
theorem exteriorConnectingHandle_disjoint_retainedNegativeDisks :
    Disjoint (range (exteriorConnectingHandle p hp S))
      (retainedDiskSystem p hp S.negativeDisks).neighborhoods := by
  simpa only [retainedDiskSystem_neighborhoods] using
    exteriorConnectingHandle_disjoint_negative p hp S

/-- The retained old positive disk neighborhoods lie in the actual
positive attachment. This does not assert their boundary-incidence
condition for the modified surface (X l.1445–1451). -/
theorem retainedPositiveDisks_subset_attachedPositive :
    (retainedDiskSystem p hp S.positiveDisks).neighborhoods ⊆ attachedPositive p hp S := by
  rw [retainedDiskSystem_neighborhoods]
  exact (image_mono (iUnion_subset fun i ↦ S.positiveDisks.disk_subset i)).trans subset_union_left

/-- The chosen attaching disks have smooth ambient parametrizations in
the original bar atlas, extending beyond their boundary circles. This
asserts smoothness of the end disks, not of the joined tube
(X l.1445–1451, 3421–3425). -/
theorem retainedSurfaceDiskCoordinates_ambient_smooth (i : Fin 2) :
    ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞
      ((retainedSurface p hp S.surface).incl ∘ S.surfaceDiskCoordinates i)
      (S.surfaceDiskCoordinates i).source :=
  (retainedSurface p hp S.surface).incl_smooth.comp_contMDiffOn
    (S.surfaceDiskCoordinates i).contMDiffOn

/-- The same attaching-disk parametrizations have injective ambient
differential everywhere in their open domains (X l.3421–3425). -/
theorem retainedSurfaceDiskCoordinates_ambient_immersive (i : Fin 2)
    {z : ℂ} (hz : z ∈ (S.surfaceDiskCoordinates i).source) :
    Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3)
      ((retainedSurface p hp S.surface).incl ∘ S.surfaceDiskCoordinates i) z) := by
  rw [mfderiv_comp z ((retainedSurface p hp S.surface).incl_smooth.mdifferentiable (by simp) _)
    ((S.surfaceDiskCoordinates i).mdifferentiableAt (by simp) hz)]
  exact ((retainedSurface p hp S.surface).incl_immersive _).comp
    ((S.surfaceDiskCoordinates i).isInvertible_mfderiv (by simp) hz).injective

/-- Both complete end disks of the topological connecting handle have
exactly these original smooth disk images in the actual bar. The upper
end's radial change of parameter need not itself be smooth
(X l.1445–1451, 3421–3425). -/
theorem exteriorConnectingHandle_end_range_retained (i : Fin 2) :
    range (fun z ↦ exteriorConnectingHandle p hp S (z, subhandleEndTime i)) =
      range (fun z : closedBall (0 : ℂ) 1 ↦
        (retainedSurface p hp S.surface).incl (S.surfaceDiskCoordinates i z.val)) := by
  exact (exteriorConnectingHandle_end_range p hp S i).trans
    (range_comp (fromExterior p hp)
      (fun z : closedBall (0 : ℂ) 1 ↦ S.surface.incl (S.surfaceDiskCoordinates i z.val))).symm

end ExoticS4.KnotBar.Satellite.MarkedSatellite.BandDisk.CollarAbsorption
