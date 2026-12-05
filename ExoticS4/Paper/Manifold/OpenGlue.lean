/-
Gluing two spaces along a homeomorphism between open subsets.
-/
module

public import Mathlib
public import TauCeti.Geometry.Manifold.Gluing.Basic

/-!
# Gluing two manifolds along open subsets

Paper X builds the closed manifold `X = W ∪ (four caps T² × D²) = O ∪_Y Z` (X l.457-462) by
attaching pieces along collars "with smoothing of corners" (X l.523). We realize every such
attachment as a gluing of *open* manifolds along *open* subsets: each compact piece is replaced by
the union of its interior with an open collar, and the attaching map becomes a diffeomorphism
between open collars. No boundary and no corner appears.

This file is the generic step. For an open partial homeomorphism `e` from `M` to `N`, the space
`OpenGlue e` is the quotient of `M ⊕ N` identifying `x ∈ e.source` with `e x`.

## Main declarations

* `ExoticS4.OpenGlue e`, with the maps `OpenGlue.inl`, `OpenGlue.inr`.
* `OpenGlue.isOpenEmbedding_inl`, `OpenGlue.isOpenEmbedding_inr`, `OpenGlue.inl_eq_inr_iff`,
  `OpenGlue.range_inl_union_range_inr`: the two pieces are open subspaces covering the glued
  space, meeting exactly along the glued subsets.
* `OpenGlue.t2Space`: the glued space is Hausdorff when the graph of `e` is closed in `M × N`.
* `OpenGlue.compactSpace`: it is compact when it is covered by the images of two compact sets.
* `OpenGlue.chartedSpace`, `OpenGlue.isManifold`: if `M`, `N` are `C^n` manifolds and `e` and its
  inverse are `C^n`, the glued space is a `C^n` manifold in which `inl` and `inr` are `C^n` local
  diffeomorphisms (`OpenGlue.isLocalDiffeomorph_inl`, `OpenGlue.isLocalDiffeomorph_inr`).

The smooth structure comes from `TauCeti.chartedSpaceOfIsOpenEmbedding`.
-/

@[expose] public section

open Set Topology Function
open scoped Manifold ContDiff

namespace ExoticS4

universe u

variable {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]

namespace OpenGlue

/-- The relation on `M ⊕ N` identifying `x ∈ e.source` with `e x`. -/
def Rel (e : OpenPartialHomeomorph M N) : M ⊕ N → M ⊕ N → Prop
  | .inl x, .inl x' => x = x'
  | .inr y, .inr y' => y = y'
  | .inl x, .inr y => x ∈ e.source ∧ e x = y
  | .inr y, .inl x => x ∈ e.source ∧ e x = y

theorem rel_equivalence (e : OpenPartialHomeomorph M N) : Equivalence (Rel e) where
  refl a := by cases a <;> rfl
  symm {a b} h := by
    cases a <;> cases b
    · exact h.symm
    · exact h
    · exact h
    · exact h.symm
  trans {a b c} h h' := by
    rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c <;>
      simp only [Rel] at h h' ⊢
    · exact h.trans h'
    · exact h ▸ h'
    · exact e.injOn h.1 h'.1 (h.2.trans h'.2.symm)
    · exact ⟨h.1, h.2.trans h'⟩
    · exact h' ▸ h
    · exact h.2.symm.trans h'.2
    · exact ⟨h'.1, h'.2.trans h.symm⟩
    · exact h.trans h'

/-- The setoid of the gluing. -/
def setoid (e : OpenPartialHomeomorph M N) : Setoid (M ⊕ N) := ⟨Rel e, rel_equivalence e⟩

end OpenGlue

/-- The space obtained from `M ⊕ N` by identifying each `x ∈ e.source` with `e x ∈ e.target`. -/
def OpenGlue (e : OpenPartialHomeomorph M N) : Type u := Quotient (OpenGlue.setoid e)

namespace OpenGlue

variable (e : OpenPartialHomeomorph M N)

instance : TopologicalSpace (OpenGlue e) := inferInstanceAs (TopologicalSpace (Quotient _))

/-- The quotient map. -/
def mk : M ⊕ N → OpenGlue e := Quotient.mk _

/-- The inclusion of the first piece. -/
def inl (x : M) : OpenGlue e := mk e (.inl x)

/-- The inclusion of the second piece. -/
def inr (y : N) : OpenGlue e := mk e (.inr y)

variable {e}

theorem mk_eq_mk_iff {a b : M ⊕ N} : mk e a = mk e b ↔ Rel e a b :=
  Quotient.eq (r := setoid e)

theorem mk_surjective : Surjective (mk e) := Quotient.mk_surjective

theorem continuous_mk : Continuous (mk e) := continuous_quotient_mk'

theorem isQuotientMap_mk : IsQuotientMap (mk e) := isQuotientMap_quotient_mk'

@[simp]
theorem inl_eq_inl_iff {x x' : M} : inl e x = inl e x' ↔ x = x' := mk_eq_mk_iff

@[simp]
theorem inr_eq_inr_iff {y y' : N} : inr e y = inr e y' ↔ y = y' := mk_eq_mk_iff

/-- The two pieces meet exactly along the glued subsets. -/
theorem inl_eq_inr_iff {x : M} {y : N} : inl e x = inr e y ↔ x ∈ e.source ∧ e x = y :=
  mk_eq_mk_iff

theorem inr_eq_inl_iff {x : M} {y : N} : inr e y = inl e x ↔ x ∈ e.source ∧ e x = y :=
  mk_eq_mk_iff

theorem inl_eq_inr {x : M} (hx : x ∈ e.source) : inl e x = inr e (e x) :=
  inl_eq_inr_iff.2 ⟨hx, rfl⟩

theorem inr_eq_inl {y : N} (hy : y ∈ e.target) : inr e y = inl e (e.symm y) :=
  inr_eq_inl_iff.2 ⟨e.map_target hy, e.right_inv hy⟩

theorem inl_injective : Injective (inl e) := fun _ _ ↦ inl_eq_inl_iff.1

theorem inr_injective : Injective (inr e) := fun _ _ ↦ inr_eq_inr_iff.1

theorem continuous_inl : Continuous (inl e) := continuous_mk.comp _root_.continuous_inl

theorem continuous_inr : Continuous (inr e) := continuous_mk.comp _root_.continuous_inr

theorem range_inl_union_range_inr : range (inl e) ∪ range (inr e) = univ := by
  refine eq_univ_of_forall fun p ↦ ?_
  obtain ⟨a | a, rfl⟩ := mk_surjective p
  · exact .inl ⟨a, rfl⟩
  · exact .inr ⟨a, rfl⟩

theorem range_inl_inter_range_inr : range (inl e) ∩ range (inr e) = inl e '' e.source := by
  ext p
  constructor
  · rintro ⟨⟨x, rfl⟩, y, hy⟩
    exact ⟨x, (inr_eq_inl_iff.1 hy).1, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, rfl⟩, e x, (inl_eq_inr hx).symm⟩

theorem inl_preimage_range_inr : inl e ⁻¹' range (inr e) = e.source := by
  ext x
  constructor
  · rintro ⟨y, hy⟩
    exact (inr_eq_inl_iff.1 hy).1
  · exact fun hx ↦ ⟨e x, (inl_eq_inr hx).symm⟩

theorem inr_preimage_range_inl : inr e ⁻¹' range (inl e) = e.target := by
  ext y
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨hx', rfl⟩ := inl_eq_inr_iff.1 hx
    exact e.map_source hx'
  · exact fun hy ↦ ⟨e.symm y, (inr_eq_inl hy).symm⟩

/-- The quotient map of the gluing is open. -/
theorem isOpenMap_mk : IsOpenMap (mk e) := by
  intro U hU
  rw [← isQuotientMap_mk.isOpen_preimage, isOpen_sum_iff]
  have hl : IsOpen (Sum.inl ⁻¹' U : Set M) := hU.preimage _root_.continuous_inl
  have hr : IsOpen (Sum.inr ⁻¹' U : Set N) := hU.preimage _root_.continuous_inr
  constructor
  · convert hl.union (e.isOpen_inter_preimage hr) using 1
    ext x
    simp only [mem_preimage, mem_image, mem_union, mem_inter_iff]
    constructor
    · rintro ⟨a | a, ha, h⟩
      · exact .inl (by rwa [← inl_eq_inl_iff.1 h])
      · obtain ⟨hx, rfl⟩ := inr_eq_inl_iff.1 h
        exact .inr ⟨hx, ha⟩
    · rintro (h | ⟨hx, h⟩)
      · exact ⟨_, h, rfl⟩
      · exact ⟨_, h, (inl_eq_inr hx).symm⟩
  · convert hr.union (e.symm.isOpen_inter_preimage hl) using 1
    ext y
    simp only [mem_preimage, mem_image, mem_union, mem_inter_iff]
    constructor
    · rintro ⟨a | a, ha, h⟩
      · obtain ⟨hx, rfl⟩ := inl_eq_inr_iff.1 h
        exact .inr ⟨e.map_source hx, by rwa [e.left_inv hx]⟩
      · exact .inl (by rwa [← inr_eq_inr_iff.1 h])
    · rintro (h | ⟨hy, h⟩)
      · exact ⟨_, h, rfl⟩
      · exact ⟨_, h, (inr_eq_inl hy).symm⟩

theorem isOpenEmbedding_inl : IsOpenEmbedding (inl e) :=
  .of_continuous_injective_isOpenMap continuous_inl inl_injective
    (isOpenMap_mk.comp isOpenMap_inl)

theorem isOpenEmbedding_inr : IsOpenEmbedding (inr e) :=
  .of_continuous_injective_isOpenMap continuous_inr inr_injective
    (isOpenMap_mk.comp isOpenMap_inr)

/-- The graph of the gluing map, as a subset of `M × N`. -/
def graph (e : OpenPartialHomeomorph M N) : Set (M × N) := {p | p.1 ∈ e.source ∧ e p.1 = p.2}

/-- The glued space is Hausdorff as soon as the graph of the gluing map is closed in `M × N`:
no sequence in the glued region may converge on both sides to points that are not glued. -/
theorem t2Space [T2Space M] [T2Space N] (h : IsClosed (graph e)) : T2Space (OpenGlue e) := by
  refine ⟨fun p q hpq ↦ ?_⟩
  obtain ⟨a, rfl⟩ := mk_surjective p
  obtain ⟨b, rfl⟩ := mk_surjective q
  have key : ∀ (x : M) (y : N), inl e x ≠ inr e y →
      ∃ u v, IsOpen u ∧ IsOpen v ∧ inl e x ∈ u ∧ inr e y ∈ v ∧ Disjoint u v := by
    intro x y hxy
    have hmem : (x, y) ∈ (graph e)ᶜ := fun hg ↦ hxy (inl_eq_inr_iff.2 hg)
    obtain ⟨u, v, hu, hv, hxu, hyv, huv⟩ := isOpen_prod_iff.1 h.isOpen_compl x y hmem
    refine ⟨inl e '' u, inr e '' v, isOpenEmbedding_inl.isOpenMap u hu,
      isOpenEmbedding_inr.isOpenMap v hv, mem_image_of_mem _ hxu, mem_image_of_mem _ hyv, ?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨x', hx', rfl⟩ ⟨y', hy', h'⟩
    exact huv (mk_mem_prod hx' hy') (inr_eq_inl_iff.1 h')
  rcases a with x | y <;> rcases b with x' | y'
  · obtain ⟨u, v, hu, hv, hxu, hyv, huv⟩ := t2_separation (fun h ↦ hpq (congrArg (inl e) h))
    exact ⟨inl e '' u, inl e '' v, isOpenEmbedding_inl.isOpenMap u hu,
      isOpenEmbedding_inl.isOpenMap v hv, mem_image_of_mem _ hxu, mem_image_of_mem _ hyv,
      (disjoint_image_iff inl_injective).2 huv⟩
  · exact key x y' hpq
  · obtain ⟨u, v, hu, hv, hxu, hyv, huv⟩ := key x' y hpq.symm
    exact ⟨v, u, hv, hu, hyv, hxu, huv.symm⟩
  · obtain ⟨u, v, hu, hv, hxu, hyv, huv⟩ := t2_separation (fun h ↦ hpq (congrArg (inr e) h))
    exact ⟨inr e '' u, inr e '' v, isOpenEmbedding_inr.isOpenMap u hu,
      isOpenEmbedding_inr.isOpenMap v hv, mem_image_of_mem _ hxu, mem_image_of_mem _ hyv,
      (disjoint_image_iff inr_injective).2 huv⟩

/-- The glued space is compact when it is covered by the images of a compact subset of each
piece. -/
theorem compactSpace {K : Set M} {L : Set N} (hK : IsCompact K) (hL : IsCompact L)
    (h : inl e '' K ∪ inr e '' L = univ) : CompactSpace (OpenGlue e) :=
  ⟨h ▸ (hK.image continuous_inl).union (hL.image continuous_inr)⟩

/-! ### The smooth structure -/

section Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]

/-- The two pieces of the gluing, as a family indexed by `Bool` (`false` is `M`). -/
abbrev Piece (M N : Type u) : Bool → Type u
  | false => M
  | true => N

instance pieceTopologicalSpace : ∀ b, TopologicalSpace (Piece M N b)
  | false => inferInstanceAs (TopologicalSpace M)
  | true => inferInstanceAs (TopologicalSpace N)

instance pieceChartedSpace [ChartedSpace H M] [ChartedSpace H N] :
    ∀ b, ChartedSpace H (Piece M N b)
  | false => inferInstanceAs (ChartedSpace H M)
  | true => inferInstanceAs (ChartedSpace H N)

instance pieceIsManifold [ChartedSpace H M] [ChartedSpace H N] (I : ModelWithCorners 𝕜 E H)
    (n : ℕ∞ω) [IsManifold I n M] [IsManifold I n N] : ∀ b, IsManifold I n (Piece M N b)
  | false => inferInstanceAs (IsManifold I n M)
  | true => inferInstanceAs (IsManifold I n N)

/-- The inclusions of the two pieces, as a family indexed by `Bool`. -/
def incl (e : OpenPartialHomeomorph M N) : ∀ b, Piece M N b → OpenGlue e
  | false => inl e
  | true => inr e

theorem isOpenEmbedding_incl : ∀ b, IsOpenEmbedding (incl e b)
  | false => isOpenEmbedding_inl
  | true => isOpenEmbedding_inr

theorem incl_cover (p : OpenGlue e) : ∃ b y, incl e b y = p := by
  obtain ⟨a | a, rfl⟩ := mk_surjective p
  · exact ⟨false, a, rfl⟩
  · exact ⟨true, a, rfl⟩

variable [ChartedSpace H M] [ChartedSpace H N]

/-- The atlas on the glued space transported from the two pieces. -/
@[instance_reducible]
noncomputable def chartedSpace (e : OpenPartialHomeomorph M N) : ChartedSpace H (OpenGlue e) :=
  TauCeti.chartedSpaceOfIsOpenEmbedding (isOpenEmbedding_incl (e := e)) incl_cover

variable {I : ModelWithCorners 𝕜 E H} {n : ℕ∞ω}

/-- The transition maps between the two pieces are `C^n`. -/
theorem incl_deck (he : ContMDiffOn I I n e e.source)
    (he' : ContMDiffOn I I n e.symm e.target) :
    ∀ (j k : Bool) (x : Piece M N j) (y : Piece M N k), incl e j x = incl e k y →
      ∃ T : Piece M N j → Piece M N k, ContMDiffAt I I n T x ∧ incl e k ∘ T =ᶠ[𝓝 x] incl e j
  | false, false, x, y, _ => ⟨id, contMDiffAt_id, .rfl⟩
  | true, true, x, y, _ => ⟨id, contMDiffAt_id, .rfl⟩
  | false, true, x, y, h => by
    have hx : x ∈ e.source := (inl_eq_inr_iff.1 h).1
    refine ⟨e, he.contMDiffAt (e.open_source.mem_nhds hx), ?_⟩
    filter_upwards [e.open_source.mem_nhds hx] with z hz
    exact (inl_eq_inr hz).symm
  | true, false, x, y, h => by
    have hx : x ∈ e.target := by
      obtain ⟨hy, rfl⟩ := inr_eq_inl_iff.1 h
      exact e.map_source hy
    refine ⟨e.symm, he'.contMDiffAt (e.open_target.mem_nhds hx), ?_⟩
    filter_upwards [e.open_target.mem_nhds hx] with z hz
    exact (inr_eq_inl hz).symm

/-- Two `C^n` manifolds glued along a `C^n` diffeomorphism between open subsets form a `C^n`
manifold. -/
theorem isManifold [IsManifold I n M] [IsManifold I n N] (he : ContMDiffOn I I n e e.source)
    (he' : ContMDiffOn I I n e.symm e.target) :
    letI := chartedSpace (H := H) e
    IsManifold I n (OpenGlue e) :=
  TauCeti.isManifold_chartedSpaceOfIsOpenEmbedding (isOpenEmbedding_incl (e := e)) incl_cover
    (incl_deck he he')

/-- The first piece is included in the glued manifold by a `C^n` local diffeomorphism. -/
theorem isLocalDiffeomorph_inl [IsManifold I n M] [IsManifold I n N]
    (he : ContMDiffOn I I n e e.source) (he' : ContMDiffOn I I n e.symm e.target) :
    letI := chartedSpace (H := H) e
    IsLocalDiffeomorph I I n (inl e) :=
  TauCeti.isLocalDiffeomorph_chartedSpaceOfIsOpenEmbedding (isOpenEmbedding_incl (e := e))
    incl_cover (incl_deck he he') false

/-- The second piece is included in the glued manifold by a `C^n` local diffeomorphism. -/
theorem isLocalDiffeomorph_inr [IsManifold I n M] [IsManifold I n N]
    (he : ContMDiffOn I I n e e.source) (he' : ContMDiffOn I I n e.symm e.target) :
    letI := chartedSpace (H := H) e
    IsLocalDiffeomorph I I n (inr e) :=
  TauCeti.isLocalDiffeomorph_chartedSpaceOfIsOpenEmbedding (isOpenEmbedding_incl (e := e))
    incl_cover (incl_deck he he') true

end Manifold

end OpenGlue

end ExoticS4
