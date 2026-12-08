import ExoticS4.Paper.Manifold.BarHeegaard
import ExoticS4.Paper.Manifold.CompactBarCompletion
import ExoticS4.Paper.Manifold.SeamBarAttachment
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Prod.Basic

/-!
# A compact marked bar as a collared end

Complete the compact bar outwards. A diffeomorphism to its actual boundary transports the
genus-two marking to the zero slice. The copy of the compact bar is exactly the closed piece
of the resulting collared end, and the outward rays are closed (X l.618–623, 649–656, 857–869).
-/

open Set Topology TauCeti TauCeti.EuclideanHalfSpace
open scoped ContDiff Manifold

namespace ExoticS4.KnotBar.CompactBarCompletion

noncomputable section

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

local notation "∂M" => ModelWithCorners.boundary (I := 𝓡∂ 3) M
local notation "M₀" => ModelWithCorners.interior (I := 𝓡∂ 3) M

variable [Nonempty ↥(ModelWithCorners.boundary (I := 𝓡∂ 3) M)]
  [Nonempty ↥(ModelWithCorners.interior (I := 𝓡∂ 3) M)]
variable (c : SmoothCollar 2 ∞ M) {B : GenusTwoMarking}
variable (mark : B.carrier ≃ₘ⟮𝓘(ℝ, ℂ), 𝓡 2⟯ ↥(ModelWithCorners.boundary (I := 𝓡∂ 3) M))

private def markedCylinder : B.carrier × ℝ → Space M :=
  fun p ↦ cylinder c (mark p.1, p.2)

private theorem markedCylinder_local :
    letI := chartedSpace c
    IsLocalDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) 𝓘(ℝ, ℂ × ℝ) ∞ (markedCylinder c mark) := by
  let _ := chartedSpace c
  intro p
  exact ((mark.prodCongr (Diffeomorph.refl 𝓘(ℝ) ℝ ∞)).isLocalDiffeomorph p).comp (hg :=
    cylinder_isLocalDiffeomorph c _)

private def markedPartialDiffeomorph :
    letI := chartedSpace c
    PartialDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) 𝓘(ℝ, ℂ × ℝ) (B.carrier × ℝ) (Space M) ∞ := by
  let _ := chartedSpace c
  have hinj : Function.Injective (markedCylinder c mark) := by
    intro p q h
    have he := (isOpenEmbedding_cylinder c).injective h
    have hf : mark p.1 = mark q.1 := congrArg Prod.fst he
    have hs : p.2 = q.2 := congrArg (fun z : ∂M × ℝ ↦ z.2) he
    exact Prod.ext (mark.injective hf) hs
  exact IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn
    (fun p : (univ : Set (B.carrier × ℝ)) ↦ markedCylinder_local c mark p.val) isOpen_univ
    hinj.injOn

/-- The marked cylinder gives an open collar of the physical boundary of the compact bar. -/
def markedCollar : OpenPartialHomeomorph (B.carrier × ℝ) (Space M) := by
  let _ := chartedSpace c
  exact (markedPartialDiffeomorph c mark).toOpenPartialHomeomorph

@[simp] theorem markedCollar_source : (markedCollar c mark).source = univ := rfl

theorem markedCollar_apply (p : B.carrier × ℝ) :
    markedCollar c mark p = cylinder c (mark p.1, p.2) := rfl

/-- At zero height the marked collar is the actual compact bar on its boundary. -/
@[simp] theorem markedCollar_zero (x : B.carrier) :
    markedCollar c mark (x, 0) = includeCore M (mark x).val :=
  cylinder_zero c (mark x)

private theorem markedCollar_image_height (R : Set ℝ) :
    markedCollar c mark '' (Prod.snd ⁻¹' R) = cylinder c '' (Prod.snd ⁻¹' R) := by
  ext q
  constructor
  · rintro ⟨⟨x, t⟩, ht, hq⟩
    exact ⟨(mark x, t), ht, hq⟩
  · rintro ⟨⟨x, t⟩, ht, hq⟩
    obtain ⟨b, rfl⟩ := mark.surjective x
    exact ⟨(b, t), ht, hq⟩

variable [T2Space M] [CompactSpace M] [ConnectedSpace M]
  (coreOrientation : TauCeti.Manifold.Orientation (𝓡∂ 3) M (Fin 3))
  (base : Space M) (tail : ∀ i : Fin 3, Path base (markedCollar c mark (B.cuff i 1, 0)))

/-- The outward completion of the compact bar with its specified boundary marking and
based cuff paths. The original compact bar is the core. -/
def collaredEnd : CollaredGenusTwoEnd := by
  let _ := chartedSpace c
  let _ := mark.toHomeomorph.connectedSpace_iff.mp (inferInstance : ConnectedSpace B.carrier)
  exact
    { carrier := Space M
      connected := connectedSpace c
      charted := chartedSpace c
      smooth := isManifold c
      orientation := orientation c coreOrientation
      boundary := B
      collar := markedCollar c mark
      collar_source := markedCollar_source c mark
      collar_smooth := (markedPartialDiffeomorph c mark).contMDiffOn
      collar_symm_smooth := (markedPartialDiffeomorph c mark).symm.contMDiffOn
      core := range (includeCore M)
      compact_core := isCompact_range (includeCore M).continuous
      core_cover := by
        change range (includeCore M) ∪ markedCollar c mark '' (Prod.snd ⁻¹' Ici 0) = univ
        rw [markedCollar_image_height]
        exact range_includeCore_union_cylinder c
      core_disjoint_tail := by
        change Disjoint (range (includeCore M)) (markedCollar c mark '' (Prod.snd ⁻¹' Ioi 1))
        rw [markedCollar_image_height]
        apply (disjoint_includeCore_cylinder_pos c (show (0 : ℝ) < 1 by norm_num)).mono_right
        exact Set.image_mono fun p hp ↦ (show 1 < p.2 from hp).le
      basepoint := base
      tail := tail }

local notation "H" => collaredEnd c mark coreOrientation base tail

/-- The constructed end has closed outward rays. -/
theorem collaredEnd_isClosedRays : CollaredGenusTwoEnd.IsClosedRays H := by
  intro r hr
  change IsClosed (markedCollar c mark '' (Prod.snd ⁻¹' Ici r))
  rw [markedCollar_image_height]
  exact isClosed_cylinder_ray c r hr

/-- Removing the positive cylinder recovers exactly the original compact factor. -/
theorem collaredEnd_closedPiece : (CollaredGenusTwoEnd.closedPiece H) = range (includeCore M) := by
  change (markedCollar c mark '' (Prod.snd ⁻¹' Ioi 0))ᶜ = _
  rw [markedCollar_image_height, range_includeCore]
  ext q
  constructor
  · intro hq
    by_contra ht
    have hp : 0 < q.val.2 := lt_of_le_of_ne q.property.1 (Ne.symm ht)
    have hb := q.property.2.resolve_left ht
    apply hq
    exact ⟨(⟨q.val.1, hb⟩, q.val.2), hp,
      Subtype.ext (cylinder_of_nonneg c ⟨q.val.1, hb⟩ q.property.1)⟩
  · intro hq hpos
    have hmem : q ∈ range (includeCore M) := (Set.ext_iff.mp (range_includeCore M) q).mpr hq
    obtain ⟨p, hp, hq'⟩ := hpos
    have hdis := disjoint_includeCore_cylinder_pos c (show 0 < p.2 from hp)
    exact Set.disjoint_left.mp hdis hmem ⟨p, (show p.2 ≤ p.2 from le_rfl), hq'⟩

/-- The original compact bar is homeomorphic to the closed piece of its collared end. -/
def closedPieceHomeomorph : M ≃ₜ (CollaredGenusTwoEnd.closedPiece H) := by
  have h : Function.Injective (includeCore M) := fun x y h ↦
    congrArg (fun q : Space M ↦ q.val.1) h
  exact ((includeCore M).continuous.isClosedEmbedding h).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (collaredEnd_closedPiece c mark coreOrientation base tail).symm)

end

end ExoticS4.KnotBar.CompactBarCompletion
