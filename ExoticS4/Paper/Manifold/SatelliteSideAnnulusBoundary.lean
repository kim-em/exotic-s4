import TauCeti.Geometry.Manifold.Instances.Sphere.Basic
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import TauCeti.Geometry.Manifold.ModelTransport.EuclideanSpace
import TauCeti.Geometry.Manifold.ModelTransport.Homeomorph

/-!
# Boundary and interior of an embedded topological annulus

The frontier of an embedded compact annulus in the cylinder consists of its
two boundary circles. If a bicollar meets the frontier exactly along its
zero section, one closed half-cylinder maps into the annulus. These
topological facts are used for the marked annuli associated to Paper X §2.2,
lines 649–656, and the knot-bar marking in §2.4, lines 857–875.
-/

open Function Set TauCeti Topology
open scoped unitInterval ContDiff

namespace ExoticS4.KnotBar.Satellite

private abbrev Cylinder := Circle × ℝ
private abbrev CylinderChart := EuclideanSpace ℝ (Fin 2)

private def annulusInclusion (p : Circle × I) : Cylinder := (p.1, p.2.val)

private theorem annulusInclusion_embedding : IsEmbedding annulusInclusion :=
  (Homeomorph.refl Circle).isEmbedding.prodMap IsEmbedding.subtypeVal

/-- Given a homeomorphism `F : (Circle × I) ≃ₜ K` onto `K ⊆ Circle × ℝ`, by invariance of domain
the ambient interior of `K` is the image of `Circle × (0, 1)` (for the marking in Paper X, §2.2,
lines 649–656, and §2.4, lines 857–875). -/
theorem mem_interior_sideAnnulus_iff {K : Set Cylinder} (F : (Circle × I) ≃ₜ K)
    (p : Circle × I) :
    (F p).val ∈ interior K ↔ (p.2.val : ℝ) ∈ Ioo 0 1 := by
  let := (EuclideanSpace.swapConsDiffeomorph 1 ⊤).toHomeomorph.chartedSpaceComp Cylinder
  constructor
  · intro hp
    let U : TopologicalSpace.Opens Cylinder := ⟨interior K, isOpen_interior⟩
    let g (x : U) : Cylinder := annulusInclusion (F.symm ⟨x.val, interior_subset x.property⟩)
    have hg : Continuous g := annulusInclusion_embedding.continuous.comp
      (F.symm.continuous.comp (continuous_subtypeVal.subtype_mk _))
    have hgi : Injective g := fun x y h ↦
      Subtype.ext (congrArg (fun z : K ↦ z.val)
        (F.symm.injective (annulusInclusion_embedding.injective h)))
    have hgopen := (hg.isOpenEmbedding_of_injective (E := CylinderChart)
      (F := CylinderChart) hgi rfl).isOpen_range
    have hsub : range g ⊆ (univ : Set Circle) ×ˢ Icc (0 : ℝ) 1 :=
      fun _ ⟨x, hx⟩ ↦ hx ▸ ⟨mem_univ _, (F.symm ⟨x.val, interior_subset x.property⟩).2.property⟩
    have hmem : annulusInclusion p ∈ range g := ⟨⟨(F p).val, hp⟩, by simp [g]⟩
    have hi := interior_maximal hsub hgopen hmem
    rw [interior_prod_eq, interior_Icc] at hi
    exact hi.2
  · intro hp
    let U : TopologicalSpace.Opens Cylinder :=
      ⟨(univ : Set Circle) ×ˢ Ioo (0 : ℝ) 1, isOpen_univ.prod isOpen_Ioo⟩
    let j (x : U) : Circle × I :=
      (x.val.1, ⟨x.val.2, ⟨x.property.2.1.le, x.property.2.2.le⟩⟩)
    have hj : Continuous j := (continuous_fst.comp continuous_subtypeVal).prodMk
      ((continuous_snd.comp continuous_subtypeVal).subtype_mk _)
    let g (x : U) : Cylinder := (F (j x)).val
    have hg : Continuous g := continuous_subtypeVal.comp (F.continuous.comp hj)
    have hgi : Injective g := fun x y h ↦
      Subtype.ext (congrArg annulusInclusion (F.injective (Subtype.ext h)))
    have hgopen := (hg.isOpenEmbedding_of_injective (E := CylinderChart)
      (F := CylinderChart) hgi rfl).isOpen_range
    have hsub : range g ⊆ K := fun _ ⟨x, hx⟩ ↦ hx ▸ (F (j x)).property
    exact interior_maximal hsub hgopen ⟨⟨annulusInclusion p, mem_univ _, hp⟩, rfl⟩

/-- Given a homeomorphism `F : (Circle × I) ≃ₜ K` onto `K ⊆ Circle × ℝ`, the frontier of `K` is
the union of the two boundary circles (for the marking in Paper X, §2.2, lines 649–656, and §2.4,
lines 857–875). -/
theorem frontier_sideAnnulus {K : Set Cylinder} (F : (Circle × I) ≃ₜ K) :
    frontier K = range (fun w : Circle ↦ (F (w, 0)).val) ∪
      range (fun w : Circle ↦ (F (w, 1)).val) := by
  have hK : IsCompact K := by
    rw [← Subtype.range_coe (s := K), ← F.surjective.range_comp]
    exact isCompact_range (continuous_subtypeVal.comp F.continuous)
  rw [hK.isClosed.frontier_eq]
  ext x
  constructor
  · rintro ⟨hx, hxi⟩
    obtain ⟨⟨w, t⟩, ht⟩ := F.surjective ⟨x, hx⟩
    have hval : (F (w, t)).val = x := congrArg Subtype.val ht
    have hne : ¬(t.val : ℝ) ∈ Ioo 0 1 := fun h ↦ hxi
      (hval ▸ (mem_interior_sideAnnulus_iff F (w, t)).2 h)
    rcases (not_and_or.mp hne) with h | h
    · have he : t = 0 := Subtype.ext (t.property.1.antisymm' (le_of_not_gt h))
      exact Or.inl ⟨w, congrArg Subtype.val (he ▸ ht)⟩
    · have he : t = 1 := Subtype.ext (t.property.2.antisymm (le_of_not_gt h))
      exact Or.inr ⟨w, congrArg Subtype.val (he ▸ ht)⟩
  · rintro (⟨w, rfl⟩ | ⟨w, rfl⟩)
    · exact ⟨(F (w, 0)).property, fun h ↦ (lt_irrefl (0 : ℝ))
        ((mem_interior_sideAnnulus_iff F (w, 0)).1 h).1⟩
    · exact ⟨(F (w, 1)).property, fun h ↦ (lt_irrefl (1 : ℝ))
        ((mem_interior_sideAnnulus_iff F (w, 1)).1 h).2⟩

/-- Given a homeomorphism `F : (Circle × I) ≃ₜ K` onto `K ⊆ Circle × ℝ`, the compact annulus `K`
is the closure of its ambient interior (for the marking in Paper X, §2.2, lines 649–656, and §2.4,
lines 857–875). -/
theorem closure_interior_sideAnnulus {K : Set Cylinder} (F : (Circle × I) ≃ₜ K) :
    closure (interior K) = K := by
  have hK : IsCompact K := by
    rw [← Subtype.range_coe (s := K), ← F.surjective.range_comp]
    exact isCompact_range (continuous_subtypeVal.comp F.continuous)
  apply Subset.antisymm (hK.isClosed.closure_subset_iff.mpr interior_subset)
  intro x hx
  obtain ⟨p, hp⟩ := F.surjective ⟨x, hx⟩
  let S : Set (Circle × I) := {q | (q.2.val : ℝ) ∈ Ioo 0 1}
  have himage : annulusInclusion '' S = (univ : Set Circle) ×ˢ Ioo (0 : ℝ) 1 := by
    ext q
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨mem_univ _, hz⟩
    · intro h
      exact ⟨(q.1, ⟨q.2, ⟨h.2.1.le, h.2.2.le⟩⟩), h.2, rfl⟩
  have hpc : p ∈ closure S := by
    rw [annulusInclusion_embedding.closure_eq_preimage_closure_image, himage, closure_prod_eq,
      closure_univ, closure_Ioo zero_ne_one]
    exact ⟨mem_univ _, p.2.property⟩
  let f : Circle × I → Cylinder := fun q ↦ (F q).val
  have hf : Continuous f := continuous_subtypeVal.comp F.continuous
  have hS : S ⊆ f ⁻¹' interior K := fun q hq ↦ (mem_interior_sideAnnulus_iff F q).2 hq
  have hval : f p = x := congrArg Subtype.val hp
  exact hval ▸ hf.closure_preimage_subset _ (closure_mono hS hpc)

/-- Given a homeomorphism `F : (Circle × I) ≃ₜ K` onto `K ⊆ Circle × ℝ` and an open embedding
`b` of `Circle × ℝ` whose preimage of `frontier K` is its zero section, the preimage of `K` under
`b` is one of the two closed half-cylinders (for the marking in Paper X, §2.2, lines 649–656, and
§2.4, lines 857–875). -/
theorem sideAnnulus_bicollar_side {K : Set Cylinder} (F : (Circle × I) ≃ₜ K)
    {b : Cylinder → Cylinder} (hb : IsOpenEmbedding b)
    (hfront : ∀ q, b q ∈ frontier K ↔ q.2 = 0) :
    (∀ w t, b (w, t) ∈ K ↔ 0 ≤ t) ∨ (∀ w t, b (w, t) ∈ K ↔ t ≤ 0) := by
  let S := b ⁻¹' K
  have hK : IsClosed K := by
    rw [← Subtype.range_coe (s := K), ← F.surjective.range_comp]
    exact (isCompact_range (continuous_subtypeVal.comp F.continuous)).isClosed
  have hS : IsClosed S := hK.preimage hb.continuous
  have hSf (q : Cylinder) : q ∈ frontier S ↔ q.2 = 0 := by
    rw [show frontier S = b ⁻¹' frontier K from
      (hb.isOpenMap.preimage_frontier_eq_frontier_preimage hb.continuous _).symm]
    exact hfront q
  have hzero {q : Cylinder} (hq : q.2 = 0) : q ∈ S :=
    hS.frontier_subset ((hSf q).2 hq)
  have hSi : closure (interior S) = S := by
    change closure (interior (b ⁻¹' K)) = b ⁻¹' K
    rw [← hb.isOpenMap.preimage_interior_eq_interior_preimage hb.continuous,
      ← hb.isOpenMap.preimage_closure_eq_closure_preimage hb.continuous,
      closure_interior_sideAnnulus F]
  let P : Set Cylinder := univ ×ˢ Ioi (0 : ℝ)
  let N : Set Cylinder := univ ×ˢ Iio (0 : ℝ)
  have hpartition {A : Set Cylinder} (hc : IsPreconnected A)
      (ha : ∀ q ∈ A, q.2 ≠ 0) : A ⊆ interior S ∨ A ⊆ Sᶜ := by
    apply (isPreconnected_iff_subset_of_disjoint.mp hc) (interior S) Sᶜ
      isOpen_interior hS.isOpen_compl
    · intro q hq
      by_cases h : q ∈ S
      · exact Or.inl (by_contra fun hi ↦ ha q hq ((hSf q).1
          (hS.frontier_eq.symm ▸ ⟨h, hi⟩)))
      · exact Or.inr h
    · exact eq_empty_iff_forall_notMem.mpr fun _ h ↦ h.2.2 (interior_subset h.2.1)
  have hp := hpartition ((isPreconnected_univ (α := Circle)).prod isPreconnected_Ioi)
    (A := P) (fun _ h ↦ ne_of_gt h.2)
  have hn := hpartition ((isPreconnected_univ (α := Circle)).prod isPreconnected_Iio)
    (A := N) (fun _ h ↦ ne_of_lt h.2)
  have hz : ((1 : Circle), (0 : ℝ)) ∈ frontier S := (hSf _).2 rfl
  rcases hp with hp | hp <;> rcases hn with hn | hn
  · have hfull : univ ⊆ S := by
      intro q _
      rcases lt_trichotomy q.2 0 with h | h | h
      · exact interior_subset (hn ⟨mem_univ _, h⟩)
      · exact hzero h
      · exact interior_subset (hp ⟨mem_univ _, h⟩)
    have hSu : S = univ := Subset.antisymm (subset_univ _) hfull
    simp [hSu] at hz
  · left
    intro w t
    constructor
    · exact fun h ↦ le_of_not_gt fun hneg ↦ hn (show (w, t) ∈ N from ⟨mem_univ _, hneg⟩) h
    · intro h
      rcases h.eq_or_lt with he | ht
      · exact hzero he.symm
      · exact interior_subset (s := S) (hp (show (w, t) ∈ P from ⟨mem_univ _, ht⟩))
  · right
    intro w t
    constructor
    · exact fun h ↦ le_of_not_gt fun hpos ↦ hp (show (w, t) ∈ P from ⟨mem_univ _, hpos⟩) h
    · intro h
      rcases h.eq_or_lt with he | ht
      · exact hzero he
      · exact interior_subset (s := S) (hn (show (w, t) ∈ N from ⟨mem_univ _, ht⟩))
  · have hempty : interior S = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro q h
      rcases lt_trichotomy q.2 0 with hneg | he | hpos
      · exact hn ⟨mem_univ _, hneg⟩ (interior_subset h)
      · exact ((hSf q).2 he).2 h
      · exact hp ⟨mem_univ _, hpos⟩ (interior_subset h)
    have hSe : S = ∅ := by rw [← hSi, hempty, closure_empty]
    simp [hSe] at hz

end ExoticS4.KnotBar.Satellite
