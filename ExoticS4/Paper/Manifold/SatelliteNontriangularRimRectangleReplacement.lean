import ExoticS4.Paper.Manifold.SatelliteRimRectangleAmbientCorrection

/-!
# Common image of two relative rim rectangle embeddings

Given two embeddings of the same compact rectangle into a Hausdorff space with open interior
images, matching boundary values and intersecting interior images, the two images agree.
This gives an ambient homeomorphism for changing rectangle parametrizations in the boundary
marking of X, §2.2, lines 652–656 and §2.4, lines 864–883. -/

open Function Set Topology

noncomputable section

namespace ExoticS4.KnotBar.SignedDepth

/-- The open rim rectangle regarded as a subset of the closed rectangle. -/
abbrev RimRectangleInterior (a b l u : ℝ) : Set (ClosedRimRectangle a b l u) :=
  {q | q.val ∈ OpenRimRectangle a b l u}

private theorem rectangleInterior_preconnected (a b l u : ℝ) :
    IsPreconnected (RimRectangleInterior a b l u) := by
  apply IsInducing.subtypeVal.isPreconnected_image.mp
  have he : Subtype.val '' RimRectangleInterior a b l u = OpenRimRectangle a b l u := by
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact hq
    · intro hx
      exact ⟨⟨x, ⟨Ioo_subset_Icc_self hx.1, Ioo_subset_Icc_self hx.2⟩⟩, hx, rfl⟩
  rw [he]
  exact isPreconnected_Ioo.prod isPreconnected_Ioo

private theorem interiorImage_subset_of_relative_boundary {R M : Type*}
    [TopologicalSpace R] [CompactSpace R] [TopologicalSpace M] [T2Space M]
    {S : Set R} (hS : IsPreconnected S) {f g : R → M} (hf : IsEmbedding f) (hg : IsEmbedding g)
    (hgo : IsOpen (g '' S)) (hboundary : EqOn f g Sᶜ) (hmeet : (f '' S ∩ g '' S).Nonempty) :
    f '' S ⊆ g '' S := by
  have hc : IsClosed (range g) := (isCompact_range hg.continuous).isClosed
  have hdisj : Disjoint (g '' S) (range g)ᶜ := by
    exact disjoint_left.mpr fun _ hy hn ↦ hn (image_subset_range _ _ hy)
  have hsub : f '' S ⊆ g '' S ∪ (range g)ᶜ := by
    rintro y ⟨q, hq, rfl⟩
    by_cases h : f q ∈ range g
    · obtain ⟨r, hr⟩ := h
      have hrs : r ∈ S := by
        by_contra hn
        have he : f r = f q := (hboundary hn).trans hr
        exact hn ((hf.injective he).symm ▸ hq)
      exact Or.inl ⟨r, hrs, hr⟩
    · exact Or.inr h
  exact (hS.image f hf.continuous.continuousOn).subset_left_of_subset_union
    hgo hc.isOpen_compl hdisj hsub hmeet

/-- Given two embeddings of the same closed rim rectangle into a Hausdorff space with
matching boundary values and intersecting open interior images, their interior images and
ranges agree. This applies to rectangle parametrizations in the boundary marking of X, §2.2,
lines 652–656 and §2.4, lines 864–883. -/
theorem rimRectangle_embeddings_common_image {M : Type*} [TopologicalSpace M] [T2Space M]
    {a b l u : ℝ} (f g : ClosedRimRectangle a b l u → M) (hf : IsEmbedding f) (hg : IsEmbedding g)
    (hfo : IsOpen (f '' RimRectangleInterior a b l u))
    (hgo : IsOpen (g '' RimRectangleInterior a b l u))
    (hboundary : ∀ q, q.val ∉ OpenRimRectangle a b l u → f q = g q)
    (hmeet : (f '' RimRectangleInterior a b l u ∩ g '' RimRectangleInterior a b l u).Nonempty) :
    f '' RimRectangleInterior a b l u = g '' RimRectangleInterior a b l u ∧ range f = range g := by
  let R := ClosedRimRectangle a b l u
  let S := RimRectangleInterior a b l u
  let : CompactSpace R := isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
  have hS : IsPreconnected S := rectangleInterior_preconnected a b l u
  have hi : f '' S = g '' S :=
    Subset.antisymm
      (interiorImage_subset_of_relative_boundary hS hf hg hgo hboundary hmeet)
      (interiorImage_subset_of_relative_boundary hS hg hf hfo
        (fun q hq ↦ (hboundary q hq).symm) (inter_comm _ _ ▸ hmeet))
  refine ⟨hi, ?_⟩
  have hunion (e : R → M) : range e = e '' S ∪ e '' Sᶜ := by
    rw [← image_union, union_compl_self, image_univ]
  rw [hunion f, hunion g, hi, (show EqOn f g Sᶜ from hboundary).image_eq]

/-- Given two rectangle embeddings into a Hausdorff space with matching boundary values and
intersecting open interior images, an ambient homeomorphism takes one parametrization to the
other and fixes the complement of the common interior image, including any prescribed set
disjoint from that image. This supplies a relative extension for the boundary marking of X,
§2.2, lines 652–656 and §2.4, lines 864–883. -/
theorem exists_ambient_rimRectangle_replacement {M : Type*} [TopologicalSpace M] [T2Space M]
    {a b l u : ℝ} (old new : ClosedRimRectangle a b l u → M)
    (ho : IsEmbedding old) (hn : IsEmbedding new)
    (hoo : IsOpen (old '' RimRectangleInterior a b l u))
    (hno : IsOpen (new '' RimRectangleInterior a b l u))
    (hboundary : ∀ q, q.val ∉ OpenRimRectangle a b l u → old q = new q)
    (hmeet : (old '' RimRectangleInterior a b l u ∩ new '' RimRectangleInterior a b l u).Nonempty)
    {fixed : Set M} (hfixed : Disjoint fixed (old '' RimRectangleInterior a b l u)) :
    ∃ A : M ≃ₜ M, (A : M → M) ∘ old = new ∧ EqOn A id fixed ∧
      ∀ y ∉ old '' RimRectangleInterior a b l u, A y = y := by
  obtain ⟨_, hr⟩ := rimRectangle_embeddings_common_image old new ho hn hoo hno hboundary hmeet
  let oldHomeomorph := ho.toHomeomorph
  let newHomeomorph := hn.toHomeomorph
  let H := (newHomeomorph.trans (Homeomorph.setCongr hr.symm)).trans oldHomeomorph.symm
  have hH (q : ClosedRimRectangle a b l u) : old (H q) = new q := by
    have h := oldHomeomorph.apply_symm_apply (Homeomorph.setCongr hr.symm (newHomeomorph q))
    exact congrArg Subtype.val h
  have hfix (q : ClosedRimRectangle a b l u) (hq : q.val ∉ OpenRimRectangle a b l u) :
      H q = q := ho.injective ((hH q).trans (hboundary q hq).symm)
  obtain ⟨A, hA, hout⟩ := exists_ambient_rimRectangle_extension old ho hoo H hfix
  refine ⟨A, funext fun q ↦ (hA q).trans (hH q), ?_, hout⟩
  intro y hy
  exact hout y (fun h ↦ disjoint_left.mp hfixed hy h)

end ExoticS4.KnotBar.SignedDepth
