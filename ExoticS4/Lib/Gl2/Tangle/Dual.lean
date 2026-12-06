/- Algebraic foam duality, with F's quantum convention (F l.1200, 1272–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Reflection
public import ExoticS4.Lib.Gl2.Tangle.Planar
public import Mathlib.CategoryTheory.Preadditive.Opposite

/-!
# The contravariant dual of a shaded foam

Transpose preserves intrinsic foam degree, so the stored quantum shift must be
negated. This is an additive functor from the opposite category, over the same
coefficient lattice. It is algebraic duality; identifying a reflected blue diagram
with it still requires the oriented geometric template of blueprint-movies §6.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ExoticS4.Gl2.Tangle.FoamCat
open CategoryTheory Opposite
variable {R : Type} [CommRing R] [Invertible (2 : R)]
  {k : Type} [CommRing k] [Algebra k R] {P : Pigments R} {C : Type}

/-- Keep the shaded web and negate its quantum shift. -/
def dualObj (X : FoamCat P k C) : FoamCat P k C :=
  { X with shift := -X.shift }

/-- Transpose a foam, with the quantum shifts required by its intrinsic degree. -/
def dualMap {X Y : FoamCat P k C} (f : X ⟶ Y) : dualObj Y ⟶ dualObj X :=
  homMk f.val.transpose (f.property.transpose.of_eq (by dsimp [dualObj]; omega))

/-- Duality retains every coefficient, with source and target exchanged. -/
theorem dualMap_val {X Y : FoamCat P k C} (f : X ⟶ Y) :
    (dualMap f).val = f.val.transpose := rfl

/-- There is no sign in foam duality. In particular, +1 remains +1. -/
theorem dualMap_smul {X Y : FoamCat P k C} (a : k) (f : X ⟶ Y) :
    dualMap (a • f) = a • dualMap f := Subtype.ext rfl

/-- The actual state cylinder is fixed under transposition. -/
@[simp] theorem dualMap_id (X : FoamCat P k C) :
    dualMap (𝟙 X) = 𝟙 (dualObj X) :=
  Subtype.ext (Matrix.diagonal_transpose _)

/-- Duality reverses the order of composition. -/
@[simp] theorem dualMap_comp {X Y Z : FoamCat P k C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    dualMap (f ≫ g) = dualMap g ≫ dualMap f :=
  Subtype.ext (Matrix.transpose_mul _ _)

/-- Duality is a linear bijection of the actual generated Hom lattices, without
extending coefficients or discarding quantum degree. -/
def dualHomEquiv (X Y : FoamCat P k C) :
    (X ⟶ Y) ≃ₗ[k] (dualObj Y ⟶ dualObj X) where
  toFun := dualMap
  invFun f := homMk f.val.transpose (f.property.transpose.of_eq (by
    dsimp [dualObj] at *
    omega))
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

/-- Closing cuts commutes with duality on the actual generated foam maps.
The source and target state projectors agree by boundary-colour support. -/
theorem dualMap_reindex {D : Type} (f : D ↪ C) {X Y : FoamCat P k C} (φ : X ⟶ Y) :
    dualMap ((reindex f).map φ) = (reindex f).map (dualMap φ) := by
  exact Subtype.ext (by
    simpa only [dualMap, dualObj, reindex, homMk_val, Web.proj, Matrix.transpose_mul,
      Matrix.diagonal_transpose] using
      (φ.property.transpose.supported.reindex_proj_mul f).symm)

/-- Incoming-end regluing commutes with transposition without any sign. -/
theorem dualMap_reglue (θ : Equiv.Perm C) {X Y : FoamCat P k C} (φ : X ⟶ Y) :
    dualMap ((reglue θ).map φ) = (reglue θ).map (dualMap φ) := Subtype.ext rfl

omit [Invertible (2 : R)] [CommRing k] [Algebra k R] in
/-- Disjoint-union quantum shifts negate additively. -/
theorem dualObj_tensorObj {D : Type} (X : FoamCat P k C) (Y : FoamCat P k D) :
    dualObj (tensorObj X Y) = tensorObj (dualObj X) (dualObj Y) := by
  simp only [dualObj, tensorObj, neg_add]

/-- At foam level the transpose of a disjoint union has exactly the same entries.
Complex tensor signs are a separate homological convention. -/
theorem dualMap_tensorHom_val {D : Type} {X X' : FoamCat P k C} {Y Y' : FoamCat P k D}
    (φ : X ⟶ X') (ψ : Y ⟶ Y') :
    (dualMap (tensorHom φ ψ)).val = (tensorHom (dualMap φ) (dualMap ψ)).val := rfl

/-- Foam duality as a contravariant functor. -/
def dualFunctor : (FoamCat P k C)ᵒᵖ ⥤ FoamCat P k C where
  obj X := dualObj X.unop
  map f := dualMap f.unop
  map_id X := dualMap_id X.unop
  map_comp f g := dualMap_comp g.unop f.unop

instance : (dualFunctor (P := P) (k := k) (C := C)).Additive where
  map_add := Subtype.ext rfl

end ExoticS4.Gl2.Tangle.FoamCat
