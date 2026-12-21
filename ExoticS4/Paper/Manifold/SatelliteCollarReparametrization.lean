import ExoticS4.Paper.Manifold.SatelliteRetainedAnnulusRadial

/-! # The cut complement as an explicit product-collar attachment

The radial coordinates identify the retained pants product with a collar
of the original attaching annulus, pointwise on the attaching face and on
both actual feet (X l.1445–1451). Absorption into the full torus collar of
the exterior requires a further reparametrization at both ends of this
annulus; the exterior inclusion alone is not that homeomorphism.
-/

open Set Topology CategoryTheory Limits
open scoped unitInterval

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.BandDisk

/-- The original attaching annulus is the depth-one face of the product
collar (X l.1445–1451). -/
def collarOuterFace : C(Circle × I, (Circle × I) × I) :=
  ⟨fun q ↦ (q, 1), continuous_id.prodMk continuous_const⟩

variable (p : ℕ) (hp : Odd p)

/-- Inclusion of the explicit product collar into the actual cut
complement (X l.1445–1451). -/
def collarInComplement : C((Circle × I) × I, cutComplement p hp) :=
  (retainedInComplement p hp).comp retainedCollarCoordinates.symm.toContinuousMap

/-- The new collar face is glued along the original meridional annulus,
with its circle and height parameters unchanged (X l.1445–1451). -/
@[simp] theorem collarInComplement_outer (q : Circle × I) :
    collarInComplement p hp (collarOuterFace q) =
      exteriorInComplement p hp (meridionalAnnulus p hp q) := by
  simpa only [collarInComplement, collarOuterFace, ContinuousMap.coe_mk,
    ContinuousMap.comp_apply,
    Homeomorph.coe_toContinuousMap, ← retainedCollarCoordinates_annulus,
    Homeomorph.symm_apply_apply] using retainedInComplement_annulus p hp q

/-- The full explicit product collar embeds as a closed subset of the
actual compact complement (X l.1445–1451). -/
theorem collarInComplement_closed : IsClosedEmbedding (collarInComplement p hp) :=
  (retainedInComplement_closed p hp).comp retainedCollarCoordinates.symm.isClosedEmbedding

/-- The product collar meets the original exterior exactly at its
depth-one face (X l.1445–1451). -/
theorem collar_exterior_overlap (x : (Circle × I) × I) (y : Exterior p hp) :
    collarInComplement p hp x = exteriorInComplement p hp y ↔
      ∃ q : Circle × I, (q, 1) = x ∧ meridionalAnnulus p hp q = y := by
  constructor
  · intro h
    obtain ⟨q, hq, he⟩ := (retained_exterior_overlap p hp _ y).mp h
    exact ⟨q, by
      simpa only [retainedCollarCoordinates_annulus, Homeomorph.coe_toContinuousMap,
        Homeomorph.apply_symm_apply] using
        congrArg retainedCollarCoordinates hq, he⟩
  · rintro ⟨q, rfl, rfl⟩
    exact collarInComplement_outer p hp q

/-- In collar coordinates each original foot is its actual inner-face
rectangle, including its edges (X l.1445–1451). -/
@[simp] theorem collarInComplement_foot (i : Fin 2) (q : I × I) :
    collarInComplement p hp ((collarFootAngle i q, q.2), 0) =
      feetInComplement p hp (i, q) := by
  simpa only [collarInComplement, ContinuousMap.comp_apply,
    Homeomorph.coe_toContinuousMap, ← retainedCollarCoordinates_foot,
    Homeomorph.symm_apply_apply] using retainedInComplement_foot p hp i q

/-- The exact complement pushout in explicit product-collar coordinates
(X l.1445–1451, 3532–3541). -/
theorem collarComplementSquare : IsPushout (TopCat.ofHom collarOuterFace)
    (TopCat.ofHom (meridionalAnnulus p hp))
    (TopCat.ofHom (collarInComplement p hp))
    (TopCat.ofHom (exteriorInComplement p hp)) := by
  apply (complementSquare p hp).of_iso (Iso.refl _)
    (TopCat.isoOfHomeo retainedCollarCoordinates) (Iso.refl _) (Iso.refl _)
  · exact TopCat.ext retainedCollarCoordinates_annulus
  · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
  · exact TopCat.ext fun z ↦ (congrArg (retainedInComplement p hp)
      (retainedCollarCoordinates.symm_apply_apply z)).symm
  · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]

/-- Attach the explicitly parametrized collar along the original
meridional annulus (X l.1445–1451). -/
abbrev CollarAttachment : TopCat :=
  pushout (TopCat.ofHom collarOuterFace) (TopCat.ofHom (meridionalAnnulus p hp))

/-- Product-collar inclusion in the attachment (X l.1445–1451). -/
abbrev collarAttachmentIn :=
  pushout.inl (TopCat.ofHom collarOuterFace) (TopCat.ofHom (meridionalAnnulus p hp))

/-- Original exterior inclusion in the attachment (X l.1445–1451). -/
abbrev collarAttachmentExterior :=
  pushout.inr (TopCat.ofHom collarOuterFace) (TopCat.ofHom (meridionalAnnulus p hp))

/-- Explicit comparison with the actual cut complement, using the same
original exterior and actual handle feet (X l.1445–1451). -/
def collarAttachmentHomeomorph : CollarAttachment p hp ≃ₜ cutComplement p hp :=
  TopCat.homeoOfIso (collarComplementSquare p hp).isoPushout.symm

/-- The comparison uses the proved radial coordinates on the collar
(X l.1445–1451). -/
@[simp] theorem collarAttachmentHomeomorph_collar (q : (Circle × I) × I) :
    collarAttachmentHomeomorph p hp (collarAttachmentIn p hp q) =
      collarInComplement p hp q :=
  ConcreteCategory.congr_hom (collarComplementSquare p hp).inl_isoPushout_inv q

/-- The original exterior is unchanged by this comparison
(X l.1445–1451). -/
@[simp] theorem collarAttachmentHomeomorph_exterior (q : Exterior p hp) :
    collarAttachmentHomeomorph p hp (collarAttachmentExterior p hp q) =
      exteriorInComplement p hp q :=
  ConcreteCategory.congr_hom (collarComplementSquare p hp).inr_isoPushout_inv q

/-- The two parametrized inner-face rectangles give the exact original
feet in the actual complement (X l.1445–1451). -/
@[simp] theorem collarAttachmentHomeomorph_foot (i : Fin 2) (q : I × I) :
    collarAttachmentHomeomorph p hp
      (collarAttachmentIn p hp ((collarFootAngle i q, q.2), 0)) =
      feetInComplement p hp (i, q) :=
  (collarAttachmentHomeomorph_collar p hp _).trans (collarInComplement_foot p hp i q)

end ExoticS4.KnotBar.Satellite.MarkedSatellite.BandDisk
