/-
Expansion of vertices by finite direct sums, for the R3 cube (F l.1272–1283).
-/
module

public import ExoticS4.Lib.Gl2.Tangle.Cx

/-!
# Expanding vertices of a finite complex

A family of explicit isomorphisms from the vertices to finite sums gives a chain
isomorphism after conjugating the differential. This performs whole-complex delooping;
it does not cancel any differential or choose an admitted homotopy equivalence.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

universe v u

namespace ExoticS4.Gl2.Tangle

open CategoryTheory

variable {A : Type u} [Category.{v} A] [Preadditive A]

namespace Cx

variable (K : Cx A) (Y : K.X.ι → Mat_ A)
  (e : ∀ i, (Mat_.embedding A).obj (K.X.X i) ≅ Y i)

/-- The expanded summands, retaining their original vertex as the first index. -/
def expandedX : Mat_ A :=
  ⟨Σ i, (Y i).ι, fun p => (Y p.1).X p.2⟩

open Classical in
/-- The block-diagonal forward matrix of the chosen vertex isomorphisms. -/
def expansionHom : K.X ⟶ expandedX K Y := fun i p =>
  if h : i = p.1 then eqToHom (congrArg K.X.X h) ≫ (e p.1).hom PUnit.unit p.2 else 0

open Classical in
/-- The block-diagonal backward matrix of the chosen vertex isomorphisms. -/
def expansionInv : expandedX K Y ⟶ K.X := fun p i =>
  if h : p.1 = i then (e p.1).inv p.2 PUnit.unit ≫ eqToHom (congrArg K.X.X h) else 0

/-- Forward followed by backward is the original identity matrix. -/
theorem expansion_hom_inv : expansionHom K Y e ≫ expansionInv K Y e = 𝟙 K.X := by
  classical
  ext i j
  change (∑ p : (expandedX K Y).ι, expansionHom K Y e i p ≫ expansionInv K Y e p j) = _
  simp only [expandedX, Fintype.sum_sigma, expansionHom, expansionInv, dite_comp,
    comp_dite, Limits.zero_comp, Limits.comp_zero]
  simp only [Finset.sum_dite_irrel, Finset.sum_const_zero, Finset.mem_univ,
    Finset.sum_dite_eq', ite_true]
  by_cases h : i = j
  · subst j
    simp only [dite_true, eqToHom_refl, Category.id_comp, Category.comp_id, Mat_.id_apply_self]
    simpa [Mat_.comp_apply, Mat_.embedding] using
      congrArg (fun f => f PUnit.unit PUnit.unit) (e i).hom_inv_id
  · simp [h, Mat_.id_apply_of_ne K.X i j h]

/-- Backward followed by forward is the identity on all expanded summands. -/
theorem expansion_inv_hom : expansionInv K Y e ≫ expansionHom K Y e =
    𝟙 (expandedX K Y) := by
  classical
  refine Mat_.hom_ext _ _ fun ⟨i, a⟩ ⟨j, b⟩ => ?_
  simp only [Mat_.comp_apply, expansionInv, expansionHom, dite_comp, comp_dite,
    Limits.zero_comp, Limits.comp_zero]
  simp only [Finset.sum_dite_eq', Finset.mem_univ, ite_true]
  by_cases h : i = j
  · subst j
    simp only [dite_true, eqToHom_refl, Category.comp_id, Category.id_comp]
    simpa [Mat_.comp_apply, Mat_.embedding, Mat_.id_apply, expandedX] using
      congrArg (fun f => f a b) (e i).inv_hom_id
  · simp [h, expandedX]

/-- The chosen vertex isomorphisms, as one isomorphism of additive envelopes. -/
def expansionIso : K.X ≅ expandedX K Y :=
  ⟨expansionHom K Y e, expansionInv K Y e,
    expansion_hom_inv K Y e, expansion_inv_hom K Y e⟩

/-- The forward expansion preserves homological degree. -/
theorem expansionHom_deg :
    IsHomog K.deg (fun p : (expandedX K Y).ι => K.deg p.1) 0 (expansionHom K Y e) := by
  classical
  intro i p h
  by_cases hip : i = p.1
  · simp [hip]
  · exact (h (by simp [expansionHom, hip])).elim

/-- The inverse expansion preserves homological degree. -/
theorem expansionInv_deg :
    IsHomog (fun p : (expandedX K Y).ι => K.deg p.1) K.deg 0 (expansionInv K Y e) := by
  classical
  intro p i h
  by_cases hip : p.1 = i
  · simp [hip]
  · exact (h (by simp [expansionInv, hip])).elim

/-- Replace every vertex by the chosen finite sum. The differential is transported
through the displayed matrices, including all existing tensor-product signs. -/
def expand : Cx A where
  X := expandedX K Y
  deg p := K.deg p.1
  d := (expansionIso K Y e).inv ≫ K.d ≫ (expansionIso K Y e).hom
  d_deg := by
    simpa [expansionIso] using ((expansionInv_deg K Y e).comp K.d_deg).comp (expansionHom_deg K Y e)
  d_comp_d := by
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Category.assoc K.d, K.d_comp_d, Limits.zero_comp, Limits.comp_zero]

/-- The explicit chain isomorphism implementing the whole-complex expansion. -/
def expandIso : K ≅ expand K Y e where
  hom :=
    { f := (expansionIso K Y e).hom
      deg := by simpa [expansionIso, expand] using expansionHom_deg K Y e
      comm := by simp [expand] }
  inv :=
    { f := (expansionIso K Y e).inv
      deg := by simpa [expansionIso, expand] using expansionInv_deg K Y e
      comm := by simp [expand, Category.assoc] }
  hom_inv_id := Hom.ext (expansionIso K Y e).hom_inv_id
  inv_hom_id := Hom.ext (expansionIso K Y e).inv_hom_id

/-- Each expanded differential entry is the original entry between the chosen
inclusion and projection components; no additional sign is introduced. -/
theorem expand_d_apply (p q : (expandedX K Y).ι) :
    (expand K Y e).d p q =
      (e p.1).inv p.2 PUnit.unit ≫ K.d p.1 q.1 ≫ (e q.1).hom PUnit.unit q.2 := by
  classical
  simp [expand, expansionIso, Mat_.comp_apply, expansionHom, expansionInv,
    dite_comp, comp_dite]

/-- Expansion does not introduce an edge between originally disconnected vertices. -/
theorem expand_d_eq_zero (p q : (expandedX K Y).ι) (h : K.d p.1 q.1 = 0) :
    (expand K Y e).d p q = 0 := by
  simp only [expand_d_apply, h, Limits.comp_zero, Limits.zero_comp]

end Cx
end ExoticS4.Gl2.Tangle
