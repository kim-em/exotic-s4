/-
Paper X, Section 7: Propositions 7.2 and 7.3 as statements on a dg category.
-/
module

public import ExoticS4.Lib.Homological.Cohomology
public import ExoticS4.Lib.Homological.DGCat.Basic

/-!
# The heart: Propositions X:7.2 and X:7.3 as hypotheses

The page estimate of Section 11 of X uses the surface categories only through two
propositions of Section 7. This file states the parts of them that concern the bigraded
morphism complexes, for an arbitrary dg category with a family of objects. Nothing here is
specific to Khovanov homology, and none of the structures is constructed here: they are the
named hypotheses.

* `DGCat.PlanarBounds C gen`: **Proposition 7.2(1)** (X 3942–3944). "Between planar generators,
  including annular powers in a fixed sector, Hom is supported in `h ≤ 0` and `δ ≥ 0`. On
  `δ = 0` it is concentrated at `q = 0`."
* `DGCat.SimpleLabels C L`: **Proposition 7.2(2)** (X 3945–3951). "Between pure labels, Hom is
  supported in `δ ≥ 0`, with `q = 0` on that boundary. […] A product of irreducible labels has
  scalar endomorphisms in bidegree `(0, 0)`. Two distinct such labels have zero Hom in that
  bidegree, also across different systems of axes." The family `L` is indexed by all products
  of irreducible labels, on all systems of axes at once.
* `DGCat.InHeart L X`: the object `X` lies in the heart whose simples are the `L μ`, read on
  morphism complexes: maps from a simple to `X` and from `X` to a simple are in `δ ≥ 0`. For a
  bounded heart of finite length this is membership (X 4202–4203).
* `DGCat.ExactStacking C L stack`: **Proposition 7.3, first paragraph** (X 4202–4205). "Stacking
  on either side by a planar generator is exact on it": every stack of a simple is in the
  heart. The stacks are given on objects.

Proved from the hypotheses:

* `GComplex.Hδ_zero_eq_Hdeg`: with the boundary condition, `H_δ^0 = H^{0,0}`.
* `PlanarBounds.eq_bot_of_q_neg`, `PlanarBounds.Hδ_zero`: planar generators have Hom in
  `q ≥ 0`, and `H_δ^0 = H^{0,0}`.
* `SimpleLabels.Hδ_zero`, `SimpleLabels.exists_smul_id`: the endomorphisms of `δ = 0` of a
  simple are the multiples of the identity class.
* `SimpleLabels.Hδ_zero_eq_bot`, `SimpleLabels.cohGE_one`: distinct simples have Hom in
  `δ ≥ 1`. This is the form used for the first page of a trace (X 5855–5860):
  `SimpleLabels.reduced_le_unitSpan` says a class of `δ ≤ 0` between simples is a multiple of
  an identity, so reduced morphisms have `δ ≥ 1`.
* `SimpleLabels.inHeart`: the simples are in the heart.

`Heart/FirstPage.lean` builds the `PageTrace.FirstPageData` of
`PageEstimate/FirstPage.lean` from `SimpleLabels` and `InHeart`.
-/

@[expose] public section

namespace ExoticS4

variable {k : Type} [CommRing k]

/-- If the classes of `δ = 0` are concentrated at `q = 0`, then `H_δ^0 = H^{0,0}`. -/
theorem GComplex.Hδ_zero_eq_Hdeg (A : GComplex k)
    (hb : ∀ h q : ℤ, h + q = 0 → q ≠ 0 → A.Hdeg h q = ⊥) : A.Hδ 0 = A.Hdeg 0 0 := by
  refine le_antisymm (iSup_le fun h => ?_) (A.Hdeg_le_Hδ (zero_add 0))
  by_cases h0 : h = 0
  · subst h0; exact le_of_eq (by rw [sub_zero])
  · rw [hb h (0 - h) (by omega) (by omega)]; exact bot_le

/-- A class of bidegree `(h, q)` with `h + q < n` vanishes when the cohomology is in
`δ ≥ n`. -/
theorem GComplex.CohGE.Hdeg_eq_bot {A : GComplex k} {n : ℤ} (hA : A.CohGE n) {h q : ℤ}
    (hlt : h + q < n) : A.Hdeg h q = ⊥ :=
  le_bot_iff.mp ((A.Hdeg_le_Hδ rfl).trans (le_of_eq (hA _ hlt)))

namespace DGCat

variable (C : DGCat k)

/-- **Proposition 7.2(1)** (X 3942–3944): "Between planar generators, including annular powers
in a fixed sector, Hom is supported in `h ≤ 0` and `δ ≥ 0`. On `δ = 0` it is concentrated at
`q = 0`." -/
structure PlanarBounds {γ : Type} (gen : γ → C.Obj) : Prop where
  /-- Support in `h ≤ 0`. -/
  upper : ∀ a b, (C.Hom (gen a) (gen b)).CohHLE 0
  /-- Support in `δ ≥ 0`. -/
  lower : ∀ a b, (C.Hom (gen a) (gen b)).CohGE 0
  /-- On `δ = 0`, concentration at `q = 0`. -/
  boundary : ∀ a b (h q : ℤ), h + q = 0 → q ≠ 0 → (C.Hom (gen a) (gen b)).Hdeg h q = ⊥

/-- **Proposition 7.2(2)** (X 3945–3951), for the family `L` of all products of irreducible
labels on all systems of axes: "Between pure labels, Hom is supported in `δ ≥ 0`, with `q = 0`
on that boundary. […] A product of irreducible labels has scalar endomorphisms in bidegree
`(0, 0)`. Two distinct such labels have zero Hom in that bidegree, also across different
systems of axes." -/
structure SimpleLabels {ι : Type} (L : ι → C.Obj) : Prop where
  /-- Support in `δ ≥ 0`. -/
  lower : ∀ μ ν, (C.Hom (L μ) (L ν)).CohGE 0
  /-- On `δ = 0`, concentration at `q = 0`. -/
  boundary : ∀ μ ν (h q : ℤ), h + q = 0 → q ≠ 0 → (C.Hom (L μ) (L ν)).Hdeg h q = ⊥
  /-- Scalar endomorphisms in bidegree `(0, 0)`. -/
  scalar : ∀ μ, (C.Hom (L μ) (L μ)).Hdeg 0 0 =
    Submodule.span k {(C.Hom (L μ) (L μ)).cls (C.id (L μ)) (C.id_closed (L μ))}
  /-- A label is not zero. -/
  id_ne_zero : ∀ μ, (C.Hom (L μ) (L μ)).cls (C.id (L μ)) (C.id_closed (L μ)) ≠ 0
  /-- Distinct labels have zero Hom in bidegree `(0, 0)`. -/
  orthogonal : ∀ μ ν, μ ≠ ν → (C.Hom (L μ) (L ν)).Hdeg 0 0 = ⊥

/-- Membership in the heart with simples `L`, read on morphism complexes (X 4202–4203): maps
from a simple and maps to a simple are in `δ ≥ 0`. -/
structure InHeart {ι : Type} (L : ι → C.Obj) (X : C.Obj) : Prop where
  /-- `X` is in `δ ≥ 0`. -/
  from_simple : ∀ μ, (C.Hom (L μ) X).CohGE 0
  /-- `X` is in `δ ≤ 0`. -/
  to_simple : ∀ μ, (C.Hom X (L μ)).CohGE 0

/-- **Proposition 7.3, first paragraph** (X 4202–4205): "The internal shifts of the products
of irreducible axis labels form the simples of a bounded finite-length heart for the grading
`δ`. […] Stacking on either side by a planar generator is exact on it". The objects
`stack g μ` are the stacks, on either side, of the simple `L μ` by the planar generator `g`. -/
structure ExactStacking {ι γ : Type} (L : ι → C.Obj) (stack : γ → ι → C.Obj) : Prop where
  /-- Proposition 7.2(2). -/
  simples : C.SimpleLabels L
  /-- A stack of a simple is in the heart. -/
  stack_inHeart : ∀ g μ, C.InHeart L (stack g μ)

variable {C}

namespace PlanarBounds

variable {γ : Type} {gen : γ → C.Obj} (P : C.PlanarBounds gen)
include P

/-- Between planar generators the classes of `δ = 0` have bidegree `(0, 0)`. -/
theorem Hδ_zero (a b : γ) : (C.Hom (gen a) (gen b)).Hδ 0 = (C.Hom (gen a) (gen b)).Hdeg 0 0 :=
  GComplex.Hδ_zero_eq_Hdeg _ (P.boundary a b)

/-- Between planar generators, Hom is supported in `q ≥ 0`. -/
theorem eq_bot_of_q_neg (a b : γ) {h q : ℤ} (hq : q < 0) :
    (C.Hom (gen a) (gen b)).Hdeg h q = ⊥ := by
  by_cases hh : 0 < h
  · exact P.upper a b h q hh
  · exact (P.lower a b).Hdeg_eq_bot (by omega)

end PlanarBounds

namespace SimpleLabels

variable {ι : Type} {L : ι → C.Obj} (S : C.SimpleLabels L)
include S

/-- The endomorphisms of `δ = 0` of a simple are spanned by the identity. -/
theorem Hδ_zero (μ : ι) : (C.Hom (L μ) (L μ)).Hδ 0 =
    Submodule.span k {(C.Hom (L μ) (L μ)).cls (C.id (L μ)) (C.id_closed (L μ))} :=
  (GComplex.Hδ_zero_eq_Hdeg _ (S.boundary μ μ)).trans (S.scalar μ)

/-- An endomorphism class of `δ = 0` of a simple is a multiple of the identity class. -/
theorem exists_smul_id (μ : ι) {ξ : (C.Hom (L μ) (L μ)).H}
    (hξ : ξ ∈ (C.Hom (L μ) (L μ)).Hδ 0) :
    ∃ c : k, c • (C.Hom (L μ) (L μ)).cls (C.id (L μ)) (C.id_closed (L μ)) = ξ := by
  rw [S.Hδ_zero μ] at hξ
  exact Submodule.mem_span_singleton.mp hξ

/-- Distinct simples have no morphism classes of `δ = 0`. -/
theorem Hδ_zero_eq_bot {μ ν : ι} (hne : μ ≠ ν) : (C.Hom (L μ) (L ν)).Hδ 0 = ⊥ :=
  (GComplex.Hδ_zero_eq_Hdeg _ (S.boundary μ ν)).trans (S.orthogonal μ ν hne)

/-- Distinct simples have Hom in `δ ≥ 1`. -/
theorem cohGE_one {μ ν : ι} (hne : μ ≠ ν) : (C.Hom (L μ) (L ν)).CohGE 1 := by
  intro m hm
  by_cases h0 : m = 0
  · subst h0; exact S.Hδ_zero_eq_bot hne
  · exact S.lower μ ν m (by omega)

/-- The simples are in the heart. -/
theorem inHeart (μ : ι) : C.InHeart L (L μ) :=
  ⟨fun ν => S.lower ν μ, fun ν => S.lower μ ν⟩

end SimpleLabels

/-- The span of the identity class, in the morphisms between two simples: zero unless the
simples are equal. -/
def unitSpan (C : DGCat k) {ι : Type} (L : ι → C.Obj) (μ ν : ι) :
    Submodule k (C.Hom (L μ) (L ν)).H :=
  Submodule.span k {ξ | ∃ _ : μ = ν,
    HEq ξ ((C.Hom (L μ) (L μ)).cls (C.id (L μ)) (C.id_closed (L μ)))}

/-- A class of `δ ≤ 0` between simples is a multiple of an identity: the reduced morphisms
between simples are in `δ ≥ 1` (X 3947–3951, as used at X 5855–5860). -/
theorem SimpleLabels.reduced_le_unitSpan {ι : Type} {L : ι → C.Obj} (S : C.SimpleLabels L)
    (μ ν : ι) {d : ℤ} (hd : d ≤ 0) : (C.Hom (L μ) (L ν)).Hδ d ≤ C.unitSpan L μ ν := by
  by_cases h0 : d = 0
  · subst h0
    by_cases hne : μ = ν
    · subst hne
      rw [S.Hδ_zero μ]
      exact Submodule.span_mono (Set.singleton_subset_iff.mpr ⟨rfl, HEq.rfl⟩)
    · rw [S.Hδ_zero_eq_bot hne]; exact bot_le
  · rw [S.lower μ ν d (by omega)]; exact bot_le

end DGCat

end ExoticS4
