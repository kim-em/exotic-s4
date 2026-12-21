import ExoticS4.Paper.Manifold.SatelliteBoundaryHandleCut

/-! # Reconstructing the satellite bar from its boundary-handle cut

The two actual feet attach the actual band block to its compact cut
complement. The resulting topological pushout is homeomorphic to the
original satellite bar, with exact agreement on both constituents
(X l.1445–1451, 3421–3425, 3532–3541).

This is a topological attachment before rounding. In particular, it does
not identify the cut complement smoothly with the knot exterior or produce
a Heegaard splitting after attachment.
-/

open Set Topology CategoryTheory Limits
open scoped unitInterval

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.BandDisk

/-- The two end disks, with their common rectangular parametrization
(X l.1445–1451). -/
abbrev Feet := Fin 2 × (I × I)

/-- Inclusion of the two actual feet into the band block
(X l.1445–1451). -/
def feetInBlock : C(Feet, I × I × Normal) :=
  ⟨fun q ↦ (q.2.1, q.2.2, footLevel q.1),
    (continuous_fst.comp continuous_snd).prodMk
      ((continuous_snd.comp continuous_snd).prodMk
        ((continuous_of_discreteTopology : Continuous footLevel).comp continuous_fst))⟩

variable (p : ℕ) (hp : Odd p)

/-- The same two disks in the compact cut complement
(X l.1445–1451). -/
def feetInComplement : C(Feet, cutComplement p hp) :=
  ⟨fun q ↦ ⟨foot p hp q.1 q.2, foot_mem_cutComplement p hp q.1 q.2⟩,
    by
      change Continuous (fun q : Feet ↦
        (⟨thickening p hp (feetInBlock q), _⟩ : cutComplement p hp))
      exact ((thickening p hp).continuous.comp feetInBlock.continuous).subtype_mk _⟩

/-- The pair of feet is a closed embedding in the cut complement, using
both the individual embeddings and their disjoint images
(X l.1445–1451). -/
theorem feetInComplement_closed : IsClosedEmbedding (feetInComplement p hp) := by
  apply (feetInComplement p hp).continuous.isClosedEmbedding
  rintro ⟨i, a⟩ ⟨j, b⟩ h
  have he : foot p hp i a = foot p hp j b := congrArg Subtype.val h
  by_cases hij : i = j
  · subst j
    exact Prod.ext rfl ((foot_closed p hp i).injective he)
  · exact (disjoint_range_iff.mp (feet_disjoint p hp hij) a b he).elim

/-- The original exterior is retained as a closed embedded constituent
of the compact cut complement (X l.1445–1451, 3532–3541). -/
def exteriorInComplement : C(Exterior p hp, cutComplement p hp) :=
  ⟨fun x ↦ ⟨fromExterior p hp x, exterior_subset_cutComplement p hp (mem_range_self x)⟩,
    (fromExterior p hp).hom.continuous.subtype_mk _⟩

/-- The retained original exterior remains a closed embedding after the
cut (X l.1445–1451). -/
theorem exteriorInComplement_closed : IsClosedEmbedding (exteriorInComplement p hp) := by
  exact (exteriorInComplement p hp).continuous.isClosedEmbedding fun _ _ h ↦
    (fromExterior_closed p hp).injective (congrArg Subtype.val h)

private abbrev blockLeg := TopCat.ofHom feetInBlock
private abbrev complementLeg := TopCat.ofHom (feetInComplement p hp)

/-- The topological attachment of the actual band block along its two
retained feet (X l.1445–1451). -/
abbrev Attachment : TopCat := pushout blockLeg (complementLeg p hp)

/-- The band block in the reconstructed attachment (X l.1445–1451). -/
abbrev attachedBlock := pushout.inl blockLeg (complementLeg p hp)

/-- The compact complement in the reconstructed attachment
(X l.1445–1451). -/
abbrev attachedComplement := pushout.inr blockLeg (complementLeg p hp)

private theorem attachmentSquare :
    IsPushout blockLeg (complementLeg p hp)
      (attachedBlock p hp) (attachedComplement p hp) := IsPushout.of_hasPushout _ _

private instance : CompactSpace (cutComplement p hp) :=
  isCompact_iff_compactSpace.mp (isCompact_cutComplement p hp)

private instance : CompactSpace (Attachment p hp) :=
  TauCeti.TopCat.compactSpace_of_isPushout (attachmentSquare p hp)

private def reassemble : Attachment p hp ⟶ Bar p hp :=
  pushout.desc (TopCat.ofHom (thickening p hp))
    (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩) (by
      ext q
      change thickening p hp (feetInBlock q) = foot p hp q.1 q.2
      rfl)

private theorem reassemble_block (q : I × I × Normal) :
    reassemble p hp (attachedBlock p hp q) = thickening p hp q := by
  exact ConcreteCategory.congr_hom
    (show attachedBlock p hp ≫ reassemble p hp = TopCat.ofHom (thickening p hp) from
      pushout.inl_desc _ _ _) q

private theorem reassemble_complement (q : cutComplement p hp) :
    reassemble p hp (attachedComplement p hp q) = q.val := by
  exact ConcreteCategory.congr_hom
    (show attachedComplement p hp ≫ reassemble p hp =
      TopCat.ofHom (⟨Subtype.val, continuous_subtypeVal⟩ : C(cutComplement p hp, Bar p hp)) from
      pushout.inr_desc _ _ _) q

private theorem reassemble_surjective : Function.Surjective (reassemble p hp) := by
  intro x
  have hx : x ∈ range (thickening p hp) ∪ cutComplement p hp :=
    (thickening_union_cutComplement p hp).symm ▸ mem_univ x
  rcases hx with ⟨q, rfl⟩ | hx
  · exact ⟨attachedBlock p hp q, reassemble_block p hp q⟩
  · exact ⟨attachedComplement p hp ⟨x, hx⟩, reassemble_complement p hp ⟨x, hx⟩⟩

private theorem attachedBlock_eq_complement (q : I × I × Normal)
    (x : cutComplement p hp) (h : thickening p hp q = x.val) :
    attachedBlock p hp q = attachedComplement p hp x := by
  have hx : thickening p hp q ∈ range (thickening p hp) ∩ cutComplement p hp :=
    ⟨mem_range_self _, h.symm ▸ x.property⟩
  rw [thickening_inter_cutComplement] at hx
  obtain ⟨i, a, ha⟩ := mem_iUnion.mp hx
  have hq : feetInBlock (i, a) = q := (thickening_closed p hp).injective (by
    simpa only [feetInBlock, foot, ContinuousMap.coe_mk, ContinuousMap.comp_apply] using ha)
  have he : feetInComplement p hp (i, a) = x := Subtype.ext (ha.trans h)
  have hg := ConcreteCategory.congr_hom (pushout.condition (f := blockLeg)
    (g := complementLeg p hp)) (i, a)
  change attachedBlock p hp (feetInBlock (i, a)) =
    attachedComplement p hp (feetInComplement p hp (i, a)) at hg
  simpa only [hq, he] using hg

private theorem attachment_cases (x : Attachment p hp) :
    (∃ q, attachedBlock p hp q = x) ∨
      ∃ q, attachedComplement p hp q = x := by
  have hx : x ∈ range (attachedBlock p hp) ∪ range (attachedComplement p hp) :=
    (TauCeti.TopCat.range_union_range_of_isPushout (attachmentSquare p hp)).symm ▸ mem_univ x
  exact hx

private theorem reassemble_injective : Function.Injective (reassemble p hp) := by
  intro x y h
  rcases attachment_cases p hp x with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    rcases attachment_cases p hp y with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · rw [reassemble_block, reassemble_block] at h
    exact congrArg (attachedBlock p hp) ((thickening_closed p hp).injective h)
  · rw [reassemble_block, reassemble_complement] at h
    exact attachedBlock_eq_complement p hp a b h
  · rw [reassemble_complement, reassemble_block] at h
    exact (attachedBlock_eq_complement p hp b a h.symm).symm
  · rw [reassemble_complement, reassemble_complement] at h
    exact congrArg (attachedComplement p hp) (Subtype.ext h)

/-- Gluing the actual block to the compact complement along the two actual
feet recovers the original bar. Compactness makes the continuous bijection
a homeomorphism; no smoothing statement is used (X l.1445–1451). -/
def attachmentHomeomorph : Attachment p hp ≃ₜ Bar p hp :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (reassemble p hp)
      ⟨reassemble_injective p hp, reassemble_surjective p hp⟩)
    (reassemble p hp).hom.continuous

/-- The reconstruction agrees exactly with the original embedded block
(X l.1445–1451). -/
@[simp] theorem attachmentHomeomorph_block (q : I × I × Normal) :
    attachmentHomeomorph p hp (attachedBlock p hp q) = thickening p hp q :=
  reassemble_block p hp q

/-- The reconstruction agrees exactly with the inclusion of the compact
cut complement (X l.1445–1451, 3532–3541). -/
@[simp] theorem attachmentHomeomorph_complement (q : cutComplement p hp) :
    attachmentHomeomorph p hp (attachedComplement p hp q) = q.val :=
  reassemble_complement p hp q

/-- The reconstructed attachment retains the original exterior inclusion
pointwise, rather than merely identifying the spaces abstractly
(X l.1445–1451, 3532–3541). -/
@[simp] theorem attachmentHomeomorph_exterior (q : Exterior p hp) :
    attachmentHomeomorph p hp (attachedComplement p hp (exteriorInComplement p hp q)) =
      fromExterior p hp q :=
  attachmentHomeomorph_complement p hp (exteriorInComplement p hp q)

end ExoticS4.KnotBar.Satellite.MarkedSatellite.BandDisk
