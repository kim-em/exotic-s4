module

public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Monad.Adjunction

/-!
# The tagged counit resolution

X l.7860–7876 compares the counit resolution of the annular placement with its
translate. A simplicial operator copies each position an ordered number of times,
possibly zero. This file checks transport of the tag through every such block
in a strict categorical model. In a category of complexes the components are
chain maps. The geometric construction of the gluing transformation is separate.
-/

@[expose] public section

namespace ExoticS4.Spikes.CounitPrism

open CategoryTheory

universe v u
variable {C : Type u} [Category.{v} C] (G : Comonad C)

section Mates

variable {U : Type*} [Category* U] {L : U ⥤ C} {R : C ⥤ U} (adj : L ⊣ R) (φ : L ≅ L)

/-- Gluing on the left adjoint and its inverse mate preserve evaluation
(X l.7862–7870). -/
theorem mate_counit (X : C) :
    ((conjugateEquiv adj adj φ.inv ◫ φ.hom).app X) ≫ adj.counit.app X = adj.counit.app X := by
  rw [NatTrans.hcomp_app, Category.assoc, conjugateEquiv_counit, Iso.hom_inv_id_app_assoc]

/-- The tagged unit inserted into the counit resolution agrees with the original
unit when both copies have the same tag (X l.7863–7871, 7903–7907). -/
theorem mate_unit (X : U) :
    adj.unit.app X ≫ (φ.hom ◫ conjugateEquiv adj adj φ.inv).app X = adj.unit.app X := by
  rw [NatTrans.hcomp_app, ← Category.assoc, unit_conjugateEquiv, Category.assoc,
    ← R.map_comp, Iso.inv_hom_id_app, R.map_id]
  exact Category.comp_id _

/-- Splitting commutes with the gluing tag on both copies (X l.7863–7871). -/
theorem mate_delta (X : C) :
    let ψ := conjugateEquiv adj adj φ.inv
    let α := ψ ◫ φ.hom
    α.app X ≫ L.map (adj.unit.app (R.obj X)) =
      L.map (adj.unit.app (R.obj X)) ≫ α.app (L.obj (R.obj X)) ≫ L.map (R.map (α.app X)) := by
  simp only [NatTrans.hcomp_app]
  erw [Category.assoc, Category.assoc (φ.hom.app _),
    φ.hom.naturality_assoc (adj.unit.app (R.obj X))]
  apply congrArg (φ.hom.app (R.obj X) ≫ ·)
  simp only [← L.map_comp]
  apply congrArg L.map
  rw [R.map_comp, ← Category.assoc _ (R.map _), ← NatTrans.hcomp_app,
    ← Category.assoc, mate_unit]
  exact adj.unit.naturality _

/-- The automorphism of the counit comonad induced by gluing the placement and
the inverse mate on its right adjoint (X l.7862–7865). -/
def gluingTag : adj.toComonad ≅ adj.toComonad :=
  ComonadIso.mk (NatIso.hcomp (conjugateIsoEquiv adj adj φ.symm) φ)
    (mate_counit adj φ) (mate_delta adj φ)

end Mates

/-- Target of one slot after making `n` copies, including deletion (X l.7867–7874). -/
def copies : ℕ → C ⥤ C
  | 0 => 𝟭 C
  | n + 1 => copies n ⋙ G.toFunctor

/-- Delete a slot with the counit or split it repeatedly with the comultiplication
(X l.7868–7873). The last redundant counit cancels by the counit law. -/
def split : (n : ℕ) → G.toFunctor ⟶ copies G n
  | 0 => G.ε
  | n + 1 => G.δ ≫ (split n ◫ 𝟙 G.toFunctor)

/-- Apply the same tag on all copies in one block (X l.7871–7874). -/
def tags (α : G ⟶ G) : (n : ℕ) → copies G n ⟶ copies G n
  | 0 => 𝟙 _
  | n + 1 => tags α n ◫ α.toNatTrans

private theorem tag_delta (α : G ⟶ G) :
    α.toNatTrans ≫ G.δ = G.δ ≫ (α.toNatTrans ◫ α.toNatTrans) :=
  NatTrans.ext (funext fun X => (α.app_δ X).trans
    (congrArg (G.δ.app X ≫ ·) (NatTrans.hcomp_app _ _ X).symm))

/-- The two orders of splitting a slot and applying its tag agree at every
multiplicity, including a deleted slot (X l.7867–7874). -/
theorem tag_split (α : G ⟶ G) : ∀ n,
    α.toNatTrans ≫ split G n = split G n ≫ tags G α n
  | 0 => NatTrans.ext (funext fun X => (α.app_ε X).trans (Category.comp_id _).symm)
  | n + 1 => by
    change α.toNatTrans ≫ (G.δ ≫ _) = (G.δ ≫ _) ≫ (tags G α n ◫ α.toNatTrans)
    rw [← Category.assoc, tag_delta, Category.assoc, Category.assoc, ← NatTrans.exchange,
      ← NatTrans.exchange, tag_split α n, Category.comp_id, Category.id_comp]

/-- Compose the endofunctors at an ordered list of slots. The empty list
represents the augmentation (X l.7864–7874). -/
def word {ι : Type*} (F : ι → C ⥤ C) : List ι → C ⥤ C
  | [] => 𝟭 C
  | i :: is => word F is ⋙ F i

/-- Apply a list of transformations to all the slots (X l.7867–7874). -/
def wordMap {ι : Type*} {F H : ι → C ⥤ C} (t : ∀ i, F i ⟶ H i) :
    (is : List ι) → word F is ⟶ word H is
  | [] => 𝟙 _
  | i :: is => wordMap t is ◫ t i

private theorem wordMap_comp {ι : Type*} {F H K : ι → C ⥤ C}
    (t : ∀ i, F i ⟶ H i) (s : ∀ i, H i ⟶ K i) : ∀ is,
    wordMap t is ≫ wordMap s is = wordMap (fun i => t i ≫ s i) is
  | [] => Category.id_comp _
  | i :: is => (NatTrans.exchange (wordMap t is) (wordMap s is) (t i) (s i)).symm.trans
      (congrArg (· ◫ (t i ≫ s i)) (wordMap_comp t s is))

/-- Every order map of a counit bar replaces each slot by a block of copies.
For the prism of X l.7866–7876, use the identity or the gluing comonad map for
each tag and use the cardinality of its ordered fiber for the multiplicity. -/
theorem prism_naturality {ι : Type*} (α : ι → (G ⟶ G)) (m : ι → ℕ) (is : List ι) :
    wordMap (fun i => (α i).toNatTrans) is ≫ wordMap (fun i => split G (m i)) is =
      wordMap (fun i => split G (m i)) is ≫ wordMap (fun i => tags G (α i) (m i)) is := by
  simp only [wordMap_comp, tag_split]

end ExoticS4.Spikes.CounitPrism
