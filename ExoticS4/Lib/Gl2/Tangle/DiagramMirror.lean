/- The mirror image of a diagram (F l.1272–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.Symmetry
public import ExoticS4.Lib.Gl2.Tangle.Movie.Recut

/-!
# The mirror image of a diagram

The mirror image exchanges positive and negative crossings and keeps the oriented smoothings. Its
complex is the dual of the complex of the diagram. No signs are needed, because a degree and its
negative have the same parity.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ExoticS4.Gl2.Tangle
open CategoryTheory Equiv FoamCat MovieTool

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} {C C' : Type}

/-- Exchange the positive and negative crossings. -/
def Diagram.mirror {C : Type} : Diagram P k C → Diagram P k C
  | .flat X => .flat (dualObj X)
  | .positive X a b h => .negative ⟨X.E, X.web.surgery a b, -X.shift⟩ a b h
  | .negative X a b h => .positive ⟨X.E, X.web.surgery a b, -X.shift⟩ a b h
  | .tensor D E => .tensor D.mirror E.mirror
  | .reglue θ D => .reglue θ D.mirror
  | .close f D => .close f D.mirror

variable [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- Equal matrices commute with equalities of webs on the same arcs. -/
theorem identify_square {E E' : Type} [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E']
    {W V : Web C E} {W' V' : Web C E'} {n m n' m' : ℤ}
    (f : (⟨E, W, n⟩ : FoamCat P k C) ⟶ ⟨E', W', n'⟩)
    (g : (⟨E, V, m⟩ : FoamCat P k C) ⟶ ⟨E', V', m'⟩)
    (h : (⟨E, W, n⟩ : FoamCat P k C) = ⟨E, V, m⟩)
    (h' : (⟨E', W', n'⟩ : FoamCat P k C) = ⟨E', V', m'⟩) (hv : f.val = g.val) :
    f ≫ eqToHom h' = eqToHom h ≫ g := by
  cases h
  cases h'
  rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]
  exact Subtype.ext hv

/-- Closing commutes with duality. -/
def dualClose (f : C' ↪ C) (K : Cx (FoamCat P k C)) :
    CubeRecut (dualCx ((Cx.map (reindex f)).obj K)) ((Cx.map (reindex f)).obj (dualCx K)) where
  vertex := Equiv.refl _
  term _ := .identity _
  degree _ := rfl
  edge i j := (Category.comp_id _).trans
    ((dualMap_reindex f (K.d j i)).trans (Category.id_comp _).symm)

/-- The sign of the tensor differential is unchanged by duality. -/
theorem dual_sgn (K : Cx (FoamCat P k C)) (i j : K.X.ι) :
    dualMap (K.sgn j i) = (dualCx K).sgn i j := by
  have h : dualMap ((𝟙 K.X : K.X ⟶ K.X) j i) =
      (𝟙 (dualCx K).X : (dualCx K).X ⟶ (dualCx K).X) i j :=
    congrFun₂ (Cx.dualMatrix_id dualFunctor K.X) i j
  by_cases hij : i = j
  · subst hij
    have hd : (dualCx K).deg i = -K.deg i := rfl
    rw [Cx.sgn, Cx.sgn, hd, Int.negOnePow_neg, ← h]
    rcases Int.units_eq_one_or (K.deg i).negOnePow with g | g
    · rw [g, one_smul, one_smul]
    · rw [g, Units.neg_smul, Units.neg_smul, one_smul, one_smul]
      exact Subtype.ext (Matrix.transpose_neg _)
  · have h₁ : K.sgn j i = 0 := by
      rw [Cx.sgn, Mat_.id_apply_of_ne _ _ _ (Ne.symm hij), smul_zero]
    have h₂ : (dualCx K).sgn i j = 0 :=
      (congrArg (((dualCx K).deg i).negOnePow • ·)
        (Mat_.id_apply_of_ne (dualCx K).X i j hij)).trans (smul_zero _)
    rw [h₁, h₂]
    exact Subtype.ext Matrix.transpose_zero

/-- Disjoint unions commute with duality. -/
def dualTensor (K : Cx (FoamCat P k C)) (L : Cx (FoamCat P k C')) :
    CubeRecut (dualCx (tensor.tensor K L)) (tensor.tensor (dualCx K) (dualCx L)) where
  vertex := Equiv.refl _
  term i := .identify (dualObj_tensorObj (K.X.X i.1) (L.X.X i.2))
  degree i := (neg_add (K.deg i.1) (L.deg i.2)).symm
  edge i j := by
    refine identify_square _ _ (dualObj_tensorObj (K.X.X i.1) (L.X.X i.2))
      (dualObj_tensorObj (K.X.X j.1) (L.X.X j.2)) ?_
    have h : dualMap ((𝟙 L.X : L.X ⟶ L.X) j.2 i.2) =
        (𝟙 (dualCx L).X : (dualCx L).X ⟶ (dualCx L).X) i.2 j.2 :=
      congrFun₂ (Cx.dualMatrix_id dualFunctor L.X) i.2 j.2
    change (tensorHom (dualMap (K.d j.1 i.1)) (dualMap ((𝟙 L.X : L.X ⟶ L.X) j.2 i.2))).val +
      (tensorHom (dualMap (K.sgn j.1 i.1)) (dualMap (L.d j.2 i.2))).val = _
    rw [h, dual_sgn]
    rfl

theorem dualPositive_obj (X : FoamCat P k C) {a b : X.E} (h : a ≠ b) (i : Bool) :
    (dualCx (X.posCrossing h)).X.X i =
      (negCrossing (⟨X.E, X.web.surgery a b, -X.shift⟩ : FoamCat P k C) h).X.X (!i) := by
  cases i
  · change (⟨X.E, X.web, -(X.shift + -1)⟩ : FoamCat P k C) =
      ⟨X.E, (X.web.surgery a b).surgery a b, -X.shift + 1⟩
    rw [Web.surgery_surgery, neg_add, neg_neg]
  · change (⟨X.E, X.web.surgery a b, -(X.shift + -1 + 1)⟩ : FoamCat P k C) =
      ⟨X.E, X.web.surgery a b, -X.shift⟩
    rw [neg_add_cancel_right]

/-- The dual of a positive crossing is the negative crossing. -/
def dualPositive (X : FoamCat P k C) {a b : X.E} (h : a ≠ b) :
    CubeRecut (dualCx (X.posCrossing h))
      (negCrossing (⟨X.E, X.web.surgery a b, -X.shift⟩ : FoamCat P k C) h) where
  vertex := Equiv.boolNot
  term i := .identify (dualPositive_obj X h i)
  degree i := by cases i <;> rfl
  edge := by
    rintro (_ | _) (_ | _)
    · exact identify_square _ _ (dualPositive_obj X h false) (dualPositive_obj X h false)
        Matrix.transpose_zero
    · exact identify_square _ _ (dualPositive_obj X h false) (dualPositive_obj X h true)
        Matrix.transpose_zero
    · exact identify_square _ _ (dualPositive_obj X h true) (dualPositive_obj X h false)
        ((Matrix.diagonal_transpose _).trans (Web.surgery_saddleMat P X.web a b).symm)
    · exact identify_square _ _ (dualPositive_obj X h true) (dualPositive_obj X h true)
        Matrix.transpose_zero

theorem dualNegative_obj (X : FoamCat P k C) {a b : X.E} (h : a ≠ b) (i : Bool) :
    (dualCx (X.negCrossing h)).X.X i =
      (posCrossing (⟨X.E, X.web.surgery a b, -X.shift⟩ : FoamCat P k C) h).X.X (!i) := by
  cases i
  · change (⟨X.E, X.web, -X.shift⟩ : FoamCat P k C) =
      ⟨X.E, (X.web.surgery a b).surgery a b, -X.shift + -1 + 1⟩
    rw [Web.surgery_surgery, neg_add_cancel_right]
  · change (⟨X.E, X.web.surgery a b, -(X.shift + 1)⟩ : FoamCat P k C) =
      ⟨X.E, X.web.surgery a b, -X.shift + -1⟩
    rw [neg_add]

/-- The dual of a negative crossing is the positive crossing. -/
def dualNegative (X : FoamCat P k C) {a b : X.E} (h : a ≠ b) :
    CubeRecut (dualCx (X.negCrossing h))
      (posCrossing (⟨X.E, X.web.surgery a b, -X.shift⟩ : FoamCat P k C) h) where
  vertex := Equiv.boolNot
  term i := .identify (dualNegative_obj X h i)
  degree i := by cases i <;> rfl
  edge := by
    rintro (_ | _) (_ | _)
    · exact identify_square _ _ (dualNegative_obj X h false) (dualNegative_obj X h false)
        Matrix.transpose_zero
    · exact identify_square _ _ (dualNegative_obj X h false) (dualNegative_obj X h true)
        Matrix.transpose_zero
    · exact identify_square _ _ (dualNegative_obj X h true) (dualNegative_obj X h false)
        ((Matrix.diagonal_transpose _).trans (Web.surgery_saddleMat P X.web a b).symm)
    · exact identify_square _ _ (dualNegative_obj X h true) (dualNegative_obj X h true)
        Matrix.transpose_zero

/-- A web without crossings. -/
def dualFlat (X : FoamCat P k C) :
    CubeRecut (dualCx (Cx.single X 0)) (Cx.single (dualObj X) 0) where
  vertex := Equiv.refl _
  term _ := .identity _
  degree _ := rfl
  edge i j := by
    have h : (dualCx (Cx.single X 0)).d i j = (Cx.single (dualObj X) 0).d i j :=
      Subtype.ext Matrix.transpose_zero
    exact (Category.comp_id _).trans (h.trans (Category.id_comp _).symm)

/-- Tensor products of isomorphisms. -/
def tensorCxIso {K K' : Cx (FoamCat P k C)} {L L' : Cx (FoamCat P k C')} (e : K ≅ K')
    (f : L ≅ L') : tensor.tensor K L ≅ tensor.tensor K' L' where
  hom := tensor.tensorMap e.hom f.hom
  inv := tensor.tensorMap e.inv f.inv
  hom_inv_id := by
    rw [← Pairing.tensorMap_comp, e.hom_inv_id, f.hom_inv_id, Pairing.tensorMap_id]
  inv_hom_id := by
    rw [← Pairing.tensorMap_comp, e.inv_hom_id, f.inv_hom_id, Pairing.tensorMap_id]

/-- The complex of the mirror image is the dual of the complex of the diagram. -/
def Diagram.mirrorIso {C : Type} : (D : Diagram P k C) → (dualCx D.complex ≅ D.mirror.complex)
  | .flat X => (dualFlat X).iso
  | .positive X _ _ h => (dualPositive X h).iso
  | .negative X _ _ h => (dualNegative X h).iso
  | .tensor D E => (dualTensor D.complex E.complex).iso ≪≫ tensorCxIso D.mirrorIso E.mirrorIso
  | .reglue θ D => (Cx.map (FoamCat.reglue θ)).mapIso D.mirrorIso
  | .close f D => (dualClose f D.complex).iso ≪≫ (Cx.map (FoamCat.reindex f)).mapIso D.mirrorIso

/-- The mirror image of a chain map, in the opposite direction. -/
def Diagram.mirrorMap {D E : Diagram P k C} (φ : D.complex ⟶ E.complex) :
    E.mirror.complex ⟶ D.mirror.complex :=
  E.mirrorIso.inv ≫ Cx.dualHom dualFunctor φ ≫ D.mirrorIso.hom

/-- The mirror image of a homotopy equivalence, in the same direction. -/
def Diagram.mirrorEquiv {D E : Diagram P k C} (e : Cx.HEquiv D.complex E.complex) :
    Cx.HEquiv D.mirror.complex E.mirror.complex :=
  (Cx.HEquiv.ofIso D.mirrorIso.symm).trans
    ((e.dual dualFunctor).symm.trans (Cx.HEquiv.ofIso E.mirrorIso))

end ExoticS4.Gl2.Tangle
