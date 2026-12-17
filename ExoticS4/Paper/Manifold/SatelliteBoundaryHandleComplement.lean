import ExoticS4.Paper.Manifold.SatelliteRetainedPants

/-! # Annulus attachment for the actual boundary-handle complement

The compact cut complement is precisely the topological pushout of the
retained planar product and the original knot exterior along the original
meridional annulus (X l.1445–1451). The comparison preserves the exterior
and the two actual feet pointwise. It does not yet absorb this product
into an exterior boundary collar or construct the resulting splitting.
-/

open Set Topology CategoryTheory Limits
open scoped unitInterval

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.BandDisk

variable (p : ℕ) (hp : Odd p)

/-- The actual cut complement is the annulus attachment of the retained
planar product to the original exterior (X l.1445–1451). -/
theorem complementSquare : IsPushout (TopCat.ofHom retainedAnnulus)
    (TopCat.ofHom (meridionalAnnulus p hp))
    (TopCat.ofHom (retainedInComplement p hp))
    (TopCat.ofHom (exteriorInComplement p hp)) :=
  IsPushout.of_isClosedEmbedding_of_range_union_range
    (TopCat.ext (retainedInComplement_annulus p hp))
    (retainedInComplement_closed p hp) (exteriorInComplement_closed p hp)
    (retained_exterior_cover p hp) (fun x y ↦ (retained_exterior_overlap p hp x y).mp)

/-- Attach the retained planar product along its original outer annulus
to the original knot exterior (X l.1445–1451). -/
abbrev ComplementAttachment : TopCat :=
  pushout (TopCat.ofHom retainedAnnulus) (TopCat.ofHom (meridionalAnnulus p hp))

/-- The retained planar product in this annulus attachment
(X l.1445–1451). -/
abbrev complementPants :=
  pushout.inl (TopCat.ofHom retainedAnnulus) (TopCat.ofHom (meridionalAnnulus p hp))

/-- The original exterior in this annulus attachment (X l.1445–1451). -/
abbrev complementExterior :=
  pushout.inr (TopCat.ofHom retainedAnnulus) (TopCat.ofHom (meridionalAnnulus p hp))

/-- Pasting the two original inclusions gives a homeomorphism onto the
actual compact cut complement, with its subspace topology
(X l.1445–1451, 3532–3541). -/
def complementAttachmentHomeomorph : ComplementAttachment p hp ≃ₜ cutComplement p hp :=
  TopCat.homeoOfIso (complementSquare p hp).isoPushout.symm

/-- The comparison retains every original pants coordinate
(X l.1445–1451). -/
@[simp] theorem complementAttachmentHomeomorph_pants (q : retainedPants × I) :
    complementAttachmentHomeomorph p hp (complementPants p hp q) =
      retainedInComplement p hp q :=
  ConcreteCategory.congr_hom (complementSquare p hp).inl_isoPushout_inv q

/-- The comparison retains the original exterior inclusion pointwise
(X l.1445–1451, 3532–3541). -/
@[simp] theorem complementAttachmentHomeomorph_exterior (q : Exterior p hp) :
    complementAttachmentHomeomorph p hp (complementExterior p hp q) =
      exteriorInComplement p hp q :=
  ConcreteCategory.congr_hom (complementSquare p hp).inr_isoPushout_inv q

/-- The actual boundary-handle feet in the annulus attachment, expressed
in the original planar arc and height coordinates (X l.1445–1451). -/
def complementFoot (i : Fin 2) : C(I × I, ComplementAttachment p hp) :=
  (complementPants p hp).hom.comp (retainedFoot i)

/-- The comparison identifies each parametrized foot exactly, including
its boundary edges (X l.1445–1451). -/
@[simp] theorem complementAttachmentHomeomorph_foot (i : Fin 2) (q : I × I) :
    complementAttachmentHomeomorph p hp (complementFoot p hp i q) =
      feetInComplement p hp (i, q) :=
  complementAttachmentHomeomorph_pants p hp (retainedFoot i q)

/-- Inverse coordinates of the two original feet in the actual cut
complement (X l.1445–1451). -/
@[simp] theorem complementAttachmentHomeomorph_symm_foot (i : Fin 2) (q : I × I) :
    (complementAttachmentHomeomorph p hp).symm (feetInComplement p hp (i, q)) =
      complementFoot p hp i q := by
  simpa only [Homeomorph.symm_apply_apply] using
    (congrArg (complementAttachmentHomeomorph p hp).symm
      (complementAttachmentHomeomorph_foot p hp i q)).symm

end ExoticS4.KnotBar.Satellite.MarkedSatellite.BandDisk
