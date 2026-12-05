/-
Maps out of a space glued along open subsets.
-/
module

public import ExoticS4.Paper.Manifold.OpenGlue

/-!
# Maps and charts out of an open gluing

The manifold `X` of paper X is assembled by attaching one piece at a time (`OpenGlue`). The
attaching region of a later piece (a bar along two seams, a cap along a circuit of slot collars
and match strips, X l.610-715) usually lies across several earlier pieces, so its attaching map
is given piecewise. This file provides the two constructions needed for that.

## Main declarations

* `OpenPartialHomeomorph.unionOfCompatible`: two open partial homeomorphisms `X ⇀ Z` that agree
  on the overlap of their sources and are jointly injective combine to one defined on the union
  of the sources.
* `ExoticS4.OpenGlue.lift`: the map out of `OpenGlue e` induced by compatible maps on the pieces,
  with `OpenGlue.continuous_lift`.
* `ExoticS4.OpenGlue.inlHomeomorph`, `inrHomeomorph`: the two pieces as open partial
  homeomorphisms into the glued space.
* `ExoticS4.OpenGlue.partialHomeomorph`: an open partial homeomorphism `OpenGlue e ⇀ Z` from
  open partial homeomorphisms `M ⇀ Z` and `N ⇀ Z` that correspond under `e`.
* `ExoticS4.OpenGlue.contMDiffOn_partialHomeomorph`, `contMDiffOn_partialHomeomorph_symm`: it is
  `C^n` in both directions when the two given maps are, so it can serve as the next gluing map.
* `ExoticS4.OpenGlue.preconnectedSpace`: gluing two preconnected spaces along a nonempty set
  gives a preconnected space.
-/

@[expose] public section

open Set Topology Function

namespace OpenPartialHomeomorph

variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]

open Classical in
/-- Two open partial homeomorphisms that agree where both are defined, and that never send
two distinct points to the same point, combine to an open partial homeomorphism on the union of
their sources. -/
noncomputable def unionOfCompatible (e₁ e₂ : OpenPartialHomeomorph X Z)
    (hagree : ∀ p ∈ e₁.source, p ∈ e₂.source → e₁ p = e₂ p)
    (hinj : ∀ p ∈ e₁.source, ∀ q ∈ e₂.source, e₁ p = e₂ q → p = q) :
    OpenPartialHomeomorph X Z where
  toFun p := if p ∈ e₁.source then e₁ p else e₂ p
  invFun z := if z ∈ e₁.target then e₁.symm z else e₂.symm z
  source := e₁.source ∪ e₂.source
  target := e₁.target ∪ e₂.target
  map_source' p hp := by
    by_cases h : p ∈ e₁.source
    · simp [h]
    · simp [h, e₂.map_source (hp.resolve_left h)]
  map_target' z hz := by
    by_cases h : z ∈ e₁.target
    · simp [h]
    · simp [h, e₂.map_target (hz.resolve_left h)]
  left_inv' p hp := by
    by_cases h : p ∈ e₁.source
    · simp [h, e₁.map_source h, e₁.left_inv h]
    · have h2 : p ∈ e₂.source := hp.resolve_left h
      by_cases h' : e₂ p ∈ e₁.target
      · simpa [h, h'] using hinj _ (e₁.map_target h') p h2 (e₁.right_inv h')
      · simp [h, h', e₂.left_inv h2]
  right_inv' z hz := by
    by_cases h : z ∈ e₁.target
    · simp [h, e₁.map_target h, e₁.right_inv h]
    · have h2 : z ∈ e₂.target := hz.resolve_left h
      by_cases h' : e₂.symm z ∈ e₁.source
      · simp [h, h', hagree _ h' (e₂.map_target h2), e₂.right_inv h2]
      · simp [h, h', e₂.right_inv h2]
  open_source := e₁.open_source.union e₂.open_source
  open_target := e₁.open_target.union e₂.open_target
  continuousOn_toFun := by
    refine ContinuousOn.union_of_isOpen ?_ ?_ e₁.open_source e₂.open_source
    · exact e₁.continuousOn.congr fun p hp ↦ by simp [hp]
    · refine e₂.continuousOn.congr fun p hp ↦ ?_
      by_cases h : p ∈ e₁.source
      · simp [h, hagree p h hp]
      · simp [h]
  continuousOn_invFun := by
    refine ContinuousOn.union_of_isOpen ?_ ?_ e₁.open_target e₂.open_target
    · exact e₁.symm.continuousOn.congr fun z hz ↦ by simp [show z ∈ e₁.target from hz]
    · refine e₂.symm.continuousOn.congr fun z hz ↦ ?_
      by_cases h : z ∈ e₁.target
      · simpa [h] using hinj _ (e₁.map_target h) _ (e₂.map_target hz)
          ((e₁.right_inv h).trans (e₂.right_inv hz).symm)
      · simp [h]

theorem unionOfCompatible_source (e₁ e₂ : OpenPartialHomeomorph X Z) (hagree hinj) :
    (unionOfCompatible e₁ e₂ hagree hinj).source = e₁.source ∪ e₂.source := rfl

theorem unionOfCompatible_target (e₁ e₂ : OpenPartialHomeomorph X Z) (hagree hinj) :
    (unionOfCompatible e₁ e₂ hagree hinj).target = e₁.target ∪ e₂.target := rfl

theorem unionOfCompatible_apply_left (e₁ e₂ : OpenPartialHomeomorph X Z) (hagree hinj) {p : X}
    (hp : p ∈ e₁.source) : unionOfCompatible e₁ e₂ hagree hinj p = e₁ p := by
  simp [unionOfCompatible, hp]

theorem unionOfCompatible_apply_right (e₁ e₂ : OpenPartialHomeomorph X Z) (hagree hinj) {p : X}
    (hp : p ∈ e₂.source) : unionOfCompatible e₁ e₂ hagree hinj p = e₂ p := by
  by_cases h : p ∈ e₁.source
  · simp [unionOfCompatible, h, hagree p h hp]
  · simp [unionOfCompatible, h]

open Classical in
theorem unionOfCompatible_symm_apply_left (e₁ e₂ : OpenPartialHomeomorph X Z) (hagree hinj)
    {z : Z} (hz : z ∈ e₁.target) : (unionOfCompatible e₁ e₂ hagree hinj).symm z = e₁.symm z := by
  change (if z ∈ e₁.target then e₁.symm z else e₂.symm z) = _
  simp [hz]

open Classical in
theorem unionOfCompatible_symm_apply_right (e₁ e₂ : OpenPartialHomeomorph X Z) (hagree hinj)
    {z : Z} (hz : z ∈ e₂.target) : (unionOfCompatible e₁ e₂ hagree hinj).symm z = e₂.symm z := by
  change (if z ∈ e₁.target then e₁.symm z else e₂.symm z) = _
  by_cases h : z ∈ e₁.target
  · simpa [h] using hinj _ (e₁.map_target h) _ (e₂.map_target hz)
      ((e₁.right_inv h).trans (e₂.right_inv hz).symm)
  · simp [h]

end OpenPartialHomeomorph

namespace ExoticS4.OpenGlue

universe u

variable {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  {e : OpenPartialHomeomorph M N} {Z : Type*}

/-- The map out of the glued space induced by maps on the two pieces that correspond under the
gluing map. -/
def lift (f : M → Z) (g : N → Z) (h : ∀ x ∈ e.source, g (e x) = f x) : OpenGlue e → Z :=
  Quotient.lift (s := setoid e) (Sum.elim f g) (by
    rintro (a | a) (b | b) hab
    · exact congrArg f hab
    · obtain ⟨hx, rfl⟩ := hab
      exact (h a hx).symm
    · obtain ⟨hx, rfl⟩ := hab
      exact h b hx
    · exact congrArg g hab)

@[simp]
theorem lift_inl (f : M → Z) (g : N → Z) (h : ∀ x ∈ e.source, g (e x) = f x) (x : M) :
    lift f g h (inl e x) = f x := rfl

@[simp]
theorem lift_inr (f : M → Z) (g : N → Z) (h : ∀ x ∈ e.source, g (e x) = f x) (y : N) :
    lift f g h (inr e y) = g y := rfl

theorem continuous_lift [TopologicalSpace Z] {f : M → Z} {g : N → Z}
    (h : ∀ x ∈ e.source, g (e x) = f x) (hf : Continuous f) (hg : Continuous g) :
    Continuous (lift f g h) :=
  Continuous.quotient_lift (hf.sumElim hg) _

/-- The first piece, as an open partial homeomorphism onto its image in the glued space. -/
noncomputable def inlHomeomorph (e : OpenPartialHomeomorph M N) [Nonempty M] :
    OpenPartialHomeomorph M (OpenGlue e) :=
  isOpenEmbedding_inl.toOpenPartialHomeomorph (inl e)

/-- The second piece, as an open partial homeomorphism onto its image in the glued space. -/
noncomputable def inrHomeomorph (e : OpenPartialHomeomorph M N) [Nonempty N] :
    OpenPartialHomeomorph N (OpenGlue e) :=
  isOpenEmbedding_inr.toOpenPartialHomeomorph (inr e)

@[simp]
theorem inlHomeomorph_symm_inl [Nonempty M] (x : M) : (inlHomeomorph e).symm (inl e x) = x :=
  isOpenEmbedding_inl.toOpenPartialHomeomorph_left_inv

@[simp]
theorem inrHomeomorph_symm_inr [Nonempty N] (y : N) : (inrHomeomorph e).symm (inr e y) = y :=
  isOpenEmbedding_inr.toOpenPartialHomeomorph_left_inv

variable [TopologicalSpace Z]

theorem mem_source_inl_trans [Nonempty M] (e₁ : OpenPartialHomeomorph M Z) {p : OpenGlue e} :
    p ∈ ((inlHomeomorph e).symm.trans e₁).source ↔ ∃ x ∈ e₁.source, inl e x = p := by
  simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, inlHomeomorph,
    IsOpenEmbedding.toOpenPartialHomeomorph_target, mem_inter_iff, mem_preimage, mem_range]
  constructor
  · rintro ⟨⟨x, rfl⟩, hx⟩
    exact ⟨x, by simpa [isOpenEmbedding_inl.toOpenPartialHomeomorph_left_inv] using hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, rfl⟩, by simpa [isOpenEmbedding_inl.toOpenPartialHomeomorph_left_inv] using hx⟩

theorem mem_source_inr_trans [Nonempty N] (e₂ : OpenPartialHomeomorph N Z) {p : OpenGlue e} :
    p ∈ ((inrHomeomorph e).symm.trans e₂).source ↔ ∃ y ∈ e₂.source, inr e y = p := by
  simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, inrHomeomorph,
    IsOpenEmbedding.toOpenPartialHomeomorph_target, mem_inter_iff, mem_preimage, mem_range]
  constructor
  · rintro ⟨⟨y, rfl⟩, hy⟩
    exact ⟨y, by simpa [isOpenEmbedding_inr.toOpenPartialHomeomorph_left_inv] using hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨⟨y, rfl⟩, by simpa [isOpenEmbedding_inr.toOpenPartialHomeomorph_left_inv] using hy⟩

/-- An open partial homeomorphism out of the glued space, from open partial homeomorphisms on
the two pieces that correspond under the gluing map: where both are defined at a glued point
they agree, and `e₁`, `e₂` take a common value only at glued points. This is how a piece is
attached along a region spread over both sides of an earlier gluing. -/
noncomputable def partialHomeomorph [Nonempty M] [Nonempty N] (e₁ : OpenPartialHomeomorph M Z)
    (e₂ : OpenPartialHomeomorph N Z)
    (hagree : ∀ x ∈ e.source, x ∈ e₁.source → e x ∈ e₂.source → e₁ x = e₂ (e x))
    (hinj : ∀ x ∈ e₁.source, ∀ y ∈ e₂.source, e₁ x = e₂ y → x ∈ e.source ∧ e x = y) :
    OpenPartialHomeomorph (OpenGlue e) Z :=
  OpenPartialHomeomorph.unionOfCompatible ((inlHomeomorph e).symm.trans e₁)
    ((inrHomeomorph e).symm.trans e₂)
    (by
      intro p hp1 hp2
      obtain ⟨x, hx1, rfl⟩ := (mem_source_inl_trans e₁).1 hp1
      obtain ⟨y, hy2, hy⟩ := (mem_source_inr_trans e₂).1 hp2
      obtain ⟨hx, rfl⟩ := inr_eq_inl_iff.1 hy
      simp only [OpenPartialHomeomorph.coe_trans, comp_apply, inlHomeomorph_symm_inl]
      rw [inl_eq_inr hx, inrHomeomorph_symm_inr]
      exact hagree x hx hx1 hy2)
    (by
      intro p hp1 q hq2 hpq
      obtain ⟨x, hx1, rfl⟩ := (mem_source_inl_trans e₁).1 hp1
      obtain ⟨y, hy2, rfl⟩ := (mem_source_inr_trans e₂).1 hq2
      simp only [OpenPartialHomeomorph.coe_trans, comp_apply, inlHomeomorph_symm_inl,
        inrHomeomorph_symm_inr] at hpq
      exact inl_eq_inr_iff.2 (hinj x hx1 y hy2 hpq))

theorem partialHomeomorph_source [Nonempty M] [Nonempty N] (e₁ : OpenPartialHomeomorph M Z)
    (e₂ : OpenPartialHomeomorph N Z) (hagree hinj) :
    (partialHomeomorph (e := e) e₁ e₂ hagree hinj).source =
      inl e '' e₁.source ∪ inr e '' e₂.source := by
  ext p
  rw [partialHomeomorph, OpenPartialHomeomorph.unionOfCompatible_source, mem_union,
    mem_source_inl_trans, mem_source_inr_trans]
  rfl

theorem partialHomeomorph_inl [Nonempty M] [Nonempty N] (e₁ : OpenPartialHomeomorph M Z)
    (e₂ : OpenPartialHomeomorph N Z) (hagree hinj) {x : M} (hx : x ∈ e₁.source) :
    partialHomeomorph (e := e) e₁ e₂ hagree hinj (inl e x) = e₁ x := by
  rw [partialHomeomorph, OpenPartialHomeomorph.unionOfCompatible_apply_left _ _ _ _
    ((mem_source_inl_trans e₁).2 ⟨x, hx, rfl⟩)]
  simp

theorem partialHomeomorph_inr [Nonempty M] [Nonempty N] (e₁ : OpenPartialHomeomorph M Z)
    (e₂ : OpenPartialHomeomorph N Z) (hagree hinj) {y : N} (hy : y ∈ e₂.source) :
    partialHomeomorph (e := e) e₁ e₂ hagree hinj (inr e y) = e₂ y := by
  rw [partialHomeomorph, OpenPartialHomeomorph.unionOfCompatible_apply_right _ _ _ _
    ((mem_source_inr_trans e₂).2 ⟨y, hy, rfl⟩)]
  simp

theorem partialHomeomorph_target [Nonempty M] [Nonempty N] (e₁ : OpenPartialHomeomorph M Z)
    (e₂ : OpenPartialHomeomorph N Z) (hagree hinj) :
    (partialHomeomorph (e := e) e₁ e₂ hagree hinj).target = e₁.target ∪ e₂.target := by
  simp [partialHomeomorph, OpenPartialHomeomorph.unionOfCompatible_target, inlHomeomorph,
    inrHomeomorph]

theorem partialHomeomorph_symm_left [Nonempty M] [Nonempty N] (e₁ : OpenPartialHomeomorph M Z)
    (e₂ : OpenPartialHomeomorph N Z) (hagree hinj) {z : Z} (hz : z ∈ e₁.target) :
    (partialHomeomorph (e := e) e₁ e₂ hagree hinj).symm z = inl e (e₁.symm z) := by
  rw [partialHomeomorph, OpenPartialHomeomorph.unionOfCompatible_symm_apply_left _ _ _ _
    (by simpa [inlHomeomorph] using hz)]
  simp [inlHomeomorph]

theorem partialHomeomorph_symm_right [Nonempty M] [Nonempty N] (e₁ : OpenPartialHomeomorph M Z)
    (e₂ : OpenPartialHomeomorph N Z) (hagree hinj) {z : Z} (hz : z ∈ e₂.target) :
    (partialHomeomorph (e := e) e₁ e₂ hagree hinj).symm z = inr e (e₂.symm z) := by
  rw [partialHomeomorph, OpenPartialHomeomorph.unionOfCompatible_symm_apply_right _ _ _ _
    (by simpa [inrHomeomorph] using hz)]
  simp [inrHomeomorph]

/-- The graph of the open partial homeomorphism assembled from `e₁` and `e₂` is closed when the
graphs of `e₁` and `e₂` are, provided that on the glued region `e₁` is defined at `x` exactly
when `e₂` is defined at `e x`. So the Hausdorff property of the next gluing is checked on the
two pieces separately. -/
theorem isClosed_graph_partialHomeomorph {Z : Type u} [TopologicalSpace Z] [Nonempty M]
    [Nonempty N]
    (e₁ : OpenPartialHomeomorph M Z) (e₂ : OpenPartialHomeomorph N Z)
    (hagree : ∀ x ∈ e.source, x ∈ e₁.source → e x ∈ e₂.source → e₁ x = e₂ (e x))
    (hinj : ∀ x ∈ e₁.source, ∀ y ∈ e₂.source, e₁ x = e₂ y → x ∈ e.source ∧ e x = y)
    (hsrc : ∀ x ∈ e.source, x ∈ e₁.source ↔ e x ∈ e₂.source) (h₁ : IsClosed (graph e₁))
    (h₂ : IsClosed (graph e₂)) :
    IsClosed (graph (partialHomeomorph (e := e) e₁ e₂ hagree hinj)) := by
  set F := partialHomeomorph (e := e) e₁ e₂ hagree hinj with hF
  have hl : ∀ x z, (inl e x, z) ∈ graph F → (x, z) ∈ graph e₁ := by
    rintro x z ⟨hx, hz⟩
    rw [hF, partialHomeomorph_source] at hx
    have hx1 : x ∈ e₁.source := by
      rcases hx with ⟨x', hx', h⟩ | ⟨y, hy, h⟩
      · rwa [← inl_injective h]
      · obtain ⟨hxs, rfl⟩ := inr_eq_inl_iff.1 h
        exact (hsrc x hxs).2 hy
    exact ⟨hx1, by rw [← hz, hF, partialHomeomorph_inl _ _ _ _ hx1]⟩
  have hr : ∀ y z, (inr e y, z) ∈ graph F → (y, z) ∈ graph e₂ := by
    rintro y z ⟨hy, hz⟩
    rw [hF, partialHomeomorph_source] at hy
    have hy2 : y ∈ e₂.source := by
      rcases hy with ⟨x, hx, h⟩ | ⟨y', hy', h⟩
      · obtain ⟨hxs, rfl⟩ := inl_eq_inr_iff.1 h
        exact (hsrc x hxs).1 hx
      · rwa [← inr_injective h]
    exact ⟨hy2, by rw [← hz, hF, partialHomeomorph_inr _ _ _ _ hy2]⟩
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  rintro ⟨p, z⟩ hpz
  obtain ⟨a | a, rfl⟩ := mk_surjective p
  · have ho : IsOpen (Prod.map (inl e) (id : Z → Z) '' (graph e₁)ᶜ) :=
      (isOpenEmbedding_inl.isOpenMap.prodMap IsOpenMap.id) _ h₁.isOpen_compl
    refine Filter.mem_of_superset (ho.mem_nhds ⟨(a, z), fun h ↦ hpz ?_, rfl⟩) ?_
    · exact ⟨by rw [hF, partialHomeomorph_source]; exact .inl ⟨a, h.1, rfl⟩,
        by rw [hF]; exact (partialHomeomorph_inl _ _ _ _ h.1).trans h.2⟩
    · rintro _ ⟨⟨x, z'⟩, hxz, rfl⟩ hg
      exact hxz (hl x z' hg)
  · have ho : IsOpen (Prod.map (inr e) (id : Z → Z) '' (graph e₂)ᶜ) :=
      (isOpenEmbedding_inr.isOpenMap.prodMap IsOpenMap.id) _ h₂.isOpen_compl
    refine Filter.mem_of_superset (ho.mem_nhds ⟨(a, z), fun h ↦ hpz ?_, rfl⟩) ?_
    · exact ⟨by rw [hF, partialHomeomorph_source]; exact .inr ⟨a, h.1, rfl⟩,
        by rw [hF]; exact (partialHomeomorph_inr _ _ _ _ h.1).trans h.2⟩
    · rintro _ ⟨⟨y, z'⟩, hyz, rfl⟩ hg
      exact hyz (hr y z' hg)

/-- Gluing two preconnected spaces along a nonempty set gives a preconnected space. -/
theorem preconnectedSpace [PreconnectedSpace M] [PreconnectedSpace N] (h : e.source.Nonempty) :
    PreconnectedSpace (OpenGlue e) := by
  refine ⟨?_⟩
  rw [← range_inl_union_range_inr]
  obtain ⟨x, hx⟩ := h
  exact (isPreconnected_range continuous_inl).union (inl e x) ⟨x, rfl⟩
    ⟨e x, (inl_eq_inr hx).symm⟩ (isPreconnected_range continuous_inr)

/-! ### Smoothness -/

section Smooth

open scoped Manifold ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners 𝕜 E' H'} {n : ℕ∞ω}

/-- A map is `C^n` at `f x` if its composite with a local diffeomorphism `f` at `x` is. -/
theorem contMDiffAt_of_comp_isLocalDiffeomorphAt {A B C : Type*} [TopologicalSpace A]
    [ChartedSpace H A] [TopologicalSpace B] [ChartedSpace H B] [TopologicalSpace C]
    [ChartedSpace H' C] {f : A → B} {F : B → C} {x : A} (hf : IsLocalDiffeomorphAt I I n f x)
    (h : ContMDiffAt I J n (F ∘ f) x) : ContMDiffAt I J n F (f x) := by
  have hg : ContMDiffAt I I n hf.localInverse (f x) := hf.contMDiffAt_localInverse
  have hx : hf.localInverse (f x) = x := hf.localInverse_left_inv hf.localInverse_mem_target
  have h' : ContMDiffAt I J n ((F ∘ f) ∘ hf.localInverse) (f x) :=
    ContMDiffAt.comp (f x) (by rwa [hx]) hg
  refine h'.congr_of_eventuallyEq ?_
  filter_upwards [hf.localInverse_eventuallyEq_right] with y hy
  simp only [comp_apply, id_eq] at hy ⊢
  rw [hy]

variable [ChartedSpace H M] [ChartedSpace H N] [IsManifold I n M] [IsManifold I n N]
  [ChartedSpace H' Z] [Nonempty M] [Nonempty N]

/-- The open partial homeomorphism out of a glued manifold assembled from `C^n` maps on the two
pieces is `C^n` on its source. -/
theorem contMDiffOn_partialHomeomorph (he : ContMDiffOn I I n e e.source)
    (he' : ContMDiffOn I I n e.symm e.target) (e₁ : OpenPartialHomeomorph M Z)
    (e₂ : OpenPartialHomeomorph N Z) (hagree hinj) (h₁ : ContMDiffOn I J n e₁ e₁.source)
    (h₂ : ContMDiffOn I J n e₂ e₂.source) :
    letI := chartedSpace (H := H) e
    ContMDiffOn I J n (partialHomeomorph (e := e) e₁ e₂ hagree hinj)
      (partialHomeomorph (e := e) e₁ e₂ hagree hinj).source := by
  let := chartedSpace (H := H) e
  intro p hp
  refine ContMDiffAt.contMDiffWithinAt ?_
  rw [partialHomeomorph_source] at hp
  rcases hp with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
  · refine contMDiffAt_of_comp_isLocalDiffeomorphAt (isLocalDiffeomorph_inl he he' x) ?_
    refine (h₁.contMDiffAt (e₁.open_source.mem_nhds hx)).congr_of_eventuallyEq ?_
    filter_upwards [e₁.open_source.mem_nhds hx] with x' hx'
    exact partialHomeomorph_inl e₁ e₂ hagree hinj hx'
  · refine contMDiffAt_of_comp_isLocalDiffeomorphAt (isLocalDiffeomorph_inr he he' y) ?_
    refine (h₂.contMDiffAt (e₂.open_source.mem_nhds hy)).congr_of_eventuallyEq ?_
    filter_upwards [e₂.open_source.mem_nhds hy] with y' hy'
    exact partialHomeomorph_inr e₁ e₂ hagree hinj hy'

/-- The inverse of the open partial homeomorphism out of a glued manifold is `C^n` on its
target when the inverses of the two given maps are. -/
theorem contMDiffOn_partialHomeomorph_symm (he : ContMDiffOn I I n e e.source)
    (he' : ContMDiffOn I I n e.symm e.target) (e₁ : OpenPartialHomeomorph M Z)
    (e₂ : OpenPartialHomeomorph N Z) (hagree hinj) (h₁ : ContMDiffOn J I n e₁.symm e₁.target)
    (h₂ : ContMDiffOn J I n e₂.symm e₂.target) :
    letI := chartedSpace (H := H) e
    ContMDiffOn J I n (partialHomeomorph (e := e) e₁ e₂ hagree hinj).symm
      (partialHomeomorph (e := e) e₁ e₂ hagree hinj).target := by
  let := chartedSpace (H := H) e
  intro z hz
  refine ContMDiffAt.contMDiffWithinAt ?_
  rw [partialHomeomorph_target] at hz
  rcases hz with hz | hz
  · have h : ContMDiffAt J I n (inl e ∘ e₁.symm) z :=
      ((isLocalDiffeomorph_inl he he').contMDiff _).comp z
        (h₁.contMDiffAt (e₁.open_target.mem_nhds hz))
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [e₁.open_target.mem_nhds hz] with z' hz'
    exact partialHomeomorph_symm_left e₁ e₂ hagree hinj hz'
  · have h : ContMDiffAt J I n (inr e ∘ e₂.symm) z :=
      ((isLocalDiffeomorph_inr he he').contMDiff _).comp z
        (h₂.contMDiffAt (e₂.open_target.mem_nhds hz))
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [e₂.open_target.mem_nhds hz] with z' hz'
    exact partialHomeomorph_symm_right e₁ e₂ hagree hinj hz'

end Smooth

end ExoticS4.OpenGlue
