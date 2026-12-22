import ExoticS4.Paper.Manifold.SatelliteNontriangularRimRectangleReplacement

/-!
# Pasting two signed rim rectangle embeddings

Given two embeddings of the closed half-rectangles fixing the common edge at depth zero and
preserving strict depth signs, paste them along that edge. Relative openness in the closed
half-planes gives an open interior image for the pasted embedding. This applies to rectangle
parametrizations in the boundary marking of X, §2.2, lines 652–656 and §2.4, lines 864–883.
-/

open Function Set Topology

noncomputable section

namespace ExoticS4.KnotBar.SignedDepth

private abbrev Plane := ℝ × ℝ

/-- The nonpositive target half-plane in the angular and signed-depth coordinates. -/
abbrev NonpositiveRimPlane : Set Plane := {z | z.2 ≤ 0}

/-- The nonnegative target half-plane in the angular and signed-depth coordinates. -/
abbrev NonnegativeRimPlane : Set Plane := {z | 0 ≤ z.2}

/-- The lower half with only the outer angular and depth edges removed. -/
def lowerRimRelativeInterior (a b l : ℝ) : Set (ClosedRimRectangle a b l 0) :=
  {z | z.val.1 ∈ Ioo a b ∧ l < z.val.2}

/-- The upper half with only the outer angular and depth edges removed. -/
def upperRimRelativeInterior (a b u : ℝ) : Set (ClosedRimRectangle a b 0 u) :=
  {z | z.val.1 ∈ Ioo a b ∧ z.val.2 < u}

/-- Given lower and upper half-rectangle embeddings, store the conditions that they fix the
common edge, preserve the sign of depth, and have relatively open images after removing the
outer edges. These conditions suffice for pasting rectangle parametrizations in the boundary
marking of X, §2.2, lines 652–656 and §2.4, lines 864–883. -/
structure RimHalfRectangleEmbeddings (a b l u : ℝ) where
  /-- The lower half-rectangle parametrization. -/
  lower : ClosedRimRectangle a b l 0 → Plane
  /-- The upper half-rectangle parametrization. -/
  upper : ClosedRimRectangle a b 0 u → Plane
  lower_embedding : IsEmbedding lower
  upper_embedding : IsEmbedding upper
  lower_negative : ∀ z, z.val.2 < 0 → (lower z).2 < 0
  upper_positive : ∀ z, 0 < z.val.2 → 0 < (upper z).2
  lower_zero : ∀ z, z.val.2 = 0 → lower z = z.val
  upper_zero : ∀ z, z.val.2 = 0 → upper z = z.val
  lower_open : IsOpen
    ((Subtype.val : NonpositiveRimPlane → Plane) ⁻¹' (lower '' lowerRimRelativeInterior a b l))
  upper_open : IsOpen
    ((Subtype.val : NonnegativeRimPlane → Plane) ⁻¹' (upper '' upperRimRelativeInterior a b u))

namespace RimHalfRectangleEmbeddings

variable {a b l u : ℝ} (B : RimHalfRectangleEmbeddings a b l u)

private def restrictLower (q : ClosedRimRectangle a b l u) (h : q.val.2 ≤ 0) :
    ClosedRimRectangle a b l 0 :=
  ⟨q.val, q.property.1, q.property.2.1, h⟩

private def restrictUpper (q : ClosedRimRectangle a b l u) (h : 0 ≤ q.val.2) :
    ClosedRimRectangle a b 0 u :=
  ⟨q.val, q.property.1, h, q.property.2.2⟩

/-- Paste the two half-rectangle parametrizations along their common edge at depth zero,
where both are the identity. -/
def paste (q : ClosedRimRectangle a b l u) : Plane :=
  if h : q.val.2 ≤ 0 then B.lower (restrictLower q h)
  else B.upper (restrictUpper q (le_of_not_ge h))

/-- Given the half-rectangle embeddings and a point of nonpositive depth, the pasted map
agrees with the lower parametrization. -/
theorem paste_lower (q : ClosedRimRectangle a b l u) (h : q.val.2 ≤ 0) :
    B.paste q = B.lower (restrictLower q h) :=
  dite_eq_left h

/-- Given the half-rectangle embeddings and a point of nonnegative depth, the pasted map
agrees with the upper parametrization. -/
theorem paste_upper (q : ClosedRimRectangle a b l u) (h : 0 ≤ q.val.2) :
    B.paste q = B.upper (restrictUpper q h) := by
  rcases h.eq_or_lt with he | hp
  · rw [B.paste_lower q he.ge, B.lower_zero _ he.symm, B.upper_zero _ he.symm]
    rfl
  · exact dite_eq_right hp.not_ge

/-- Given the half-rectangle embeddings and a point of zero depth, the pasted map fixes that
point. -/
theorem paste_zero (q : ClosedRimRectangle a b l u) (h : q.val.2 = 0) :
    B.paste q = q.val := by
  rw [B.paste_lower q h.le, B.lower_zero _ h]
  rfl

private theorem paste_negative_iff (q : ClosedRimRectangle a b l u) :
    (B.paste q).2 < 0 ↔ q.val.2 < 0 := by
  rcases lt_trichotomy q.val.2 0 with hn | hz | hp
  · exact iff_of_true (B.paste_lower q hn.le ▸ B.lower_negative _ hn) hn
  · rw [B.paste_zero q hz]
  · have hpos : 0 < (B.paste q).2 := B.paste_upper q hp.le ▸ B.upper_positive _ hp
    exact iff_of_false hpos.not_gt hp.not_gt

private theorem paste_positive_iff (q : ClosedRimRectangle a b l u) :
    0 < (B.paste q).2 ↔ 0 < q.val.2 := by
  rcases lt_trichotomy q.val.2 0 with hn | hz | hp
  · have hneg : (B.paste q).2 < 0 := B.paste_lower q hn.le ▸ B.lower_negative _ hn
    exact iff_of_false hneg.not_gt hn.not_gt
  · rw [B.paste_zero q hz]
  · exact iff_of_true (B.paste_upper q hp.le ▸ B.upper_positive _ hp) hp

private theorem paste_nonpos_iff (q : ClosedRimRectangle a b l u) :
    (B.paste q).2 ≤ 0 ↔ q.val.2 ≤ 0 := by
  rw [← not_lt, B.paste_positive_iff, not_lt]

private theorem paste_nonneg_iff (q : ClosedRimRectangle a b l u) :
    0 ≤ (B.paste q).2 ↔ 0 ≤ q.val.2 := by
  rw [← not_lt, B.paste_negative_iff, not_lt]

private theorem paste_continuous : Continuous B.paste := by
  let R := ClosedRimRectangle a b l u
  let L : Set R := {q | q.val.2 ≤ 0}
  let U : Set R := {q | 0 ≤ q.val.2}
  let iL (q : L) := restrictLower q.val q.property
  let iU (q : U) := restrictUpper q.val q.property
  have hL : ContinuousOn B.paste L := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hc : Continuous iL := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
    exact (B.lower_embedding.continuous.comp hc).congr
      (fun q ↦ (B.paste_lower q.val q.property).symm)
  have hU : ContinuousOn B.paste U := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hc : Continuous iU := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
    exact (B.upper_embedding.continuous.comp hc).congr
      (fun q ↦ (B.paste_upper q.val q.property).symm)
  have hcover : L ∪ U = univ :=
    eq_univ_of_forall fun q ↦ le_total q.val.2 0
  exact continuousOn_univ.mp (hcover ▸ hL.union_of_isClosed hU
    (isClosed_le (continuous_snd.comp continuous_subtypeVal) continuous_const)
    (isClosed_le continuous_const (continuous_snd.comp continuous_subtypeVal)))

private theorem paste_injective : Injective B.paste := by
  intro q q' he
  rcases le_total q.val.2 0 with hn | hp
  · have hn' := (B.paste_nonpos_iff q').mp (he ▸ (B.paste_nonpos_iff q).mpr hn)
    have h := B.lower_embedding.injective
      ((B.paste_lower q hn).symm.trans (he.trans (B.paste_lower q' hn')))
    have h' := congrArg (fun z : ClosedRimRectangle a b l 0 ↦ z.val) h
    exact Subtype.ext h'
  · have hp' := (B.paste_nonneg_iff q').mp (he ▸ (B.paste_nonneg_iff q).mpr hp)
    have h := B.upper_embedding.injective
      ((B.paste_upper q hp).symm.trans (he.trans (B.paste_upper q' hp')))
    have h' := congrArg (fun z : ClosedRimRectangle a b 0 u ↦ z.val) h
    exact Subtype.ext h'

/-- Given signed half-rectangle embeddings fixing the common zero-depth edge, the pasted map
is a closed embedding of the entire rectangle, as needed for the boundary marking of Paper
X, §2.2, lines 652–656 and §2.4, lines 864–883. -/
theorem paste_closedEmbedding : IsClosedEmbedding B.paste := by
  let : CompactSpace (ClosedRimRectangle a b l u) :=
    isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
  exact B.paste_continuous.isClosedEmbedding B.paste_injective

private theorem lower_preimage_pasteInterior (hu : 0 < u) :
    (Subtype.val : NonpositiveRimPlane → Plane) ⁻¹'
        (B.paste '' RimRectangleInterior a b l u) =
      (Subtype.val : NonpositiveRimPlane → Plane) ⁻¹'
        (B.lower '' lowerRimRelativeInterior a b l) := by
  ext y
  constructor
  · rintro ⟨q, hq, he⟩
    have hn : q.val.2 ≤ 0 := (B.paste_nonpos_iff q).mp (he.symm ▸ y.property)
    exact ⟨restrictLower q hn, ⟨hq.1, hq.2.1⟩, (B.paste_lower q hn).symm.trans he⟩
  · rintro ⟨q, hq, he⟩
    let x : ClosedRimRectangle a b l u :=
      ⟨q.val, q.property.1, q.property.2.1, q.property.2.2.trans hu.le⟩
    have hp : x.val.2 ≤ 0 := q.property.2.2
    exact ⟨x, ⟨hq.1, hq.2, hp.trans_lt hu⟩, (B.paste_lower x hp).trans he⟩

private theorem upper_preimage_pasteInterior (hl : l < 0) :
    (Subtype.val : NonnegativeRimPlane → Plane) ⁻¹'
        (B.paste '' RimRectangleInterior a b l u) =
      (Subtype.val : NonnegativeRimPlane → Plane) ⁻¹'
        (B.upper '' upperRimRelativeInterior a b u) := by
  ext y
  constructor
  · rintro ⟨q, hq, he⟩
    have hp : 0 ≤ q.val.2 := (B.paste_nonneg_iff q).mp (he.symm ▸ y.property)
    exact ⟨restrictUpper q hp, ⟨hq.1, hq.2.2⟩, (B.paste_upper q hp).symm.trans he⟩
  · rintro ⟨q, hq, he⟩
    let x : ClosedRimRectangle a b l u :=
      ⟨q.val, q.property.1, hl.le.trans q.property.2.1, q.property.2.2⟩
    have hp : 0 ≤ x.val.2 := q.property.2.1
    exact ⟨x, ⟨hq.1, hl.trans_le hp, hq.2⟩, (B.paste_upper x hp).trans he⟩

private theorem isOpen_of_halfPlane_preimages {V : Set Plane}
    (hL : IsOpen ((Subtype.val : NonpositiveRimPlane → Plane) ⁻¹' V))
    (hU : IsOpen ((Subtype.val : NonnegativeRimPlane → Plane) ⁻¹' V)) : IsOpen V := by
  have hcL : IsClosed NonpositiveRimPlane := isClosed_le continuous_snd continuous_const
  have hcU : IsClosed NonnegativeRimPlane := isClosed_le continuous_const continuous_snd
  have hL' := hcL.isClosedMap_subtypeVal _ hL.isClosed_compl
  have hU' := hcU.isClosedMap_subtypeVal _ hU.isClosed_compl
  rw [← preimage_compl, image_preimage_eq_inter_range, Subtype.range_coe] at hL' hU'
  have hu : Vᶜ = Vᶜ ∩ NonpositiveRimPlane ∪ Vᶜ ∩ NonnegativeRimPlane := by
    ext y
    constructor
    · intro hy
      rcases le_total y.2 0 with hn | hp
      · exact Or.inl ⟨hy, hn⟩
      · exact Or.inr ⟨hy, hp⟩
    · rintro (h | h) <;> exact h.1
  apply isClosed_compl_iff.mp
  rw [hu]
  exact hL'.union hU'

/-- Given signed half-rectangle embeddings with relatively open images and a depth interval
straddling zero, the pasted map has open interior image. This is the openness condition for
the relative extension used in the boundary marking of Paper X, §2.2, lines 652–656 and
§2.4, lines 864–883. -/
theorem paste_openInterior (hl : l < 0) (hu : 0 < u) :
    IsOpen (B.paste '' RimRectangleInterior a b l u) := by
  apply isOpen_of_halfPlane_preimages
  · rw [B.lower_preimage_pasteInterior hu]
    exact B.lower_open
  · rw [B.upper_preimage_pasteInterior hl]
    exact B.upper_open

end RimHalfRectangleEmbeddings

/-- Given two pairs of signed half-rectangle embeddings with relatively open images, a
positive-length angular interval and a depth interval straddling zero, and agreement on the
outer edges, their pasted parametrizations are related by an ambient homeomorphism fixing
the complement of their common interior image and any prescribed set disjoint from that
image. The midpoint of the common edge belongs to both interior images. This supplies a
relative extension for the boundary marking of X, §2.2, lines 652–656 and §2.4, lines
864–883. -/
theorem exists_ambient_pastedRimRectangle_replacement {a b l u : ℝ}
    (hab : a < b) (hl : l < 0) (hu : 0 < u) (old new : RimHalfRectangleEmbeddings a b l u)
    (hlower : ∀ q : ClosedRimRectangle a b l 0, q.val ∉ OpenRimRectangle a b l u →
      old.lower q = new.lower q)
    (hupper : ∀ q : ClosedRimRectangle a b 0 u, q.val ∉ OpenRimRectangle a b l u →
      old.upper q = new.upper q)
    {fixed : Set Plane}
    (hfixed : Disjoint fixed (old.paste '' RimRectangleInterior a b l u)) :
    ∃ A : Plane ≃ₜ Plane, (A : Plane → Plane) ∘ old.paste = new.paste ∧
      EqOn A id fixed ∧ ∀ y ∉ old.paste '' RimRectangleInterior a b l u, A y = y := by
  have hboundary (q : ClosedRimRectangle a b l u) (hq : q.val ∉ OpenRimRectangle a b l u) :
      old.paste q = new.paste q := by
    rcases le_total q.val.2 0 with hn | hp
    · rw [old.paste_lower q hn, new.paste_lower q hn]
      exact hlower _ hq
    · rw [old.paste_upper q hp, new.paste_upper q hp]
      exact hupper _ hq
  let q : ClosedRimRectangle a b l u :=
    ⟨((a + b) / 2, 0), ⟨⟨by linarith, by linarith⟩, hl.le, hu.le⟩⟩
  have hq : q ∈ RimRectangleInterior a b l u :=
    ⟨⟨by dsimp [q]; linarith, by dsimp [q]; linarith⟩, hl, hu⟩
  have hmeet : (old.paste '' RimRectangleInterior a b l u ∩
      new.paste '' RimRectangleInterior a b l u).Nonempty :=
    ⟨q.val, ⟨q, hq, old.paste_zero q rfl⟩, ⟨q, hq, new.paste_zero q rfl⟩⟩
  exact exists_ambient_rimRectangle_replacement old.paste new.paste
    old.paste_closedEmbedding.isEmbedding new.paste_closedEmbedding.isEmbedding
    (old.paste_openInterior hl hu) (new.paste_openInterior hl hu) hboundary hmeet hfixed

end ExoticS4.KnotBar.SignedDepth
