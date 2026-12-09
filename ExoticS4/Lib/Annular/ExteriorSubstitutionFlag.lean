module

public import Mathlib.Algebra.Homology.HomotopyCofiber

/-!
# Evaluating a directed change of exterior chart

F 354–368. The smaller disks can be inserted into a common aperture. For
this part of the exterior diagram the two coefficient complexes need not
be equivalent. In the one-arrow simplicial replacement the two evaluations
and their specified homotopy determine a map to an independent complex.
-/

@[expose] public noncomputable section

namespace ExoticS4.Annular.ExteriorFlag

open CategoryTheory CategoryTheory.Limits HomologicalComplex

variable {V : Type*} [Category V] [Abelian V]
  {A B F : ChainComplex V ℕ} (fold : A ⟶ B)

/-- Oriented boundary of the suspended split chart. The split vertex has
coefficient one and the joint vertex the negative substitution (F 354–368). -/
abbrev boundary := biprod.lift (𝟙 A) (-fold)

/-- Normalized replacement of the directed single substitution (F 354–368). -/
abbrev flag := homotopyCofiber (boundary fold)

variable (a : A ⟶ F) (b : B ⟶ F) (H : Homotopy a (fold ≫ b))

/-- Evaluate the two models in the supplied target and their edge by the
specified homotopy on every parameter chain (F 354–368, 498–505). -/
def realize : flag fold ⟶ F :=
  homotopyCofiber.desc _ (biprod.desc a b)
    ((Homotopy.ofEq (by simp only [boundary, biprod.lift_desc, Category.id_comp,
      Preadditive.neg_comp, sub_eq_add_neg])).trans (Homotopy.equivSubZero H))

/-- The two inclusions retain the two independent vertex evaluations
(F 354–368). -/
theorem vertices :
    (biprod.inl ≫ homotopyCofiber.inr (boundary fold)) ≫ realize fold a b H = a ∧
    (biprod.inr ≫ homotopyCofiber.inr (boundary fold)) ≫ realize fold a b H = b := by
  simp only [realize, Category.assoc, homotopyCofiber.inr_desc, biprod.inl_desc, biprod.inr_desc,
    and_self]

/-- Every oriented merger edge in the target has the prescribed operator,
also on swept configurations of positive dimension (F 354–368, 498–505). -/
theorem edge (i : ℕ) :
    homotopyCofiber.inlX (boundary fold) i (i+1) rfl ≫ (realize fold a b H).f (i+1) =
      H.hom i (i+1) := by
  simp only [realize, homotopyCofiber.inlX_desc_f, Homotopy.trans_hom, Homotopy.ofEq_hom,
    Pi.zero_apply, zero_add]
  rfl

/-- If the folded collision vanishes, its original split evaluation has the
edge as primitive after evaluation. The singular differential of the input
is part of this homotopy (F 354–368, 498–505). -/
def collision {Z : ChainComplex V ℕ} (z : Z ⟶ A) (hz : z ≫ fold = 0) :
    Homotopy (z ≫ a) 0 :=
  (H.compLeft z).trans (Homotopy.ofEq ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ b) hz).trans zero_comp)))

end ExoticS4.Annular.ExteriorFlag
