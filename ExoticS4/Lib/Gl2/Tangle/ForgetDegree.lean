/-
A faithful matrix target for homogeneous foam calculations (F l.1196-1200).
-/
module

public import ExoticS4.Lib.Gl2.Tangle.Shift

/-! # Forgetting the homogeneous foam lattice

This auxiliary category retains boundary support but forgets the degree and
the generated-lattice condition. It is used only to check equalities of generic
foam matrices. It makes no assertion about the lattice or reduction modulo T.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle

open CategoryTheory Web

variable {R : Type} [CommRing R] [Invertible (2 : R)]
  {k : Type} [CommRing k] [Algebra k R] {P : Pigments R} {C : Type}

/-- An auxiliary copy of the object type with unrestricted supported matrices. -/
def SupportedCat (P : Pigments R) (k : Type) (C : Type) := FoamCat P k C

namespace SupportedCat

instance (X : SupportedCat P k C) : Fintype X.E := X.fintype

instance (X : SupportedCat P k C) : DecidableEq X.E := X.decEq

/-- Boundary-supported matrices, without a degree restriction. -/
def homSub (X Y : SupportedCat P k C) :
    Submodule k (Matrix (X.E → Bool) (Y.E → Bool) R) where
  carrier := {M | Supported X.web Y.web M}
  zero_mem' := supported_zero _ _
  add_mem' := Supported.add
  smul_mem' := fun r _ h => h.smul r

instance : Category (SupportedCat P k C) where
  Hom X Y := homSub X Y
  id X := ⟨X.web.proj, supported_proj _⟩
  comp f g := ⟨f.val ⬝ g.val, f.property.mul g.property⟩
  id_comp f := Subtype.ext f.property.proj_mul
  comp_id f := Subtype.ext f.property.mul_proj
  assoc _f _g _h := Subtype.ext (Matrix.mul_assoc _ _ _)

instance : Preadditive (SupportedCat P k C) where
  homGroup X Y := inferInstanceAs (AddCommGroup (homSub X Y))
  add_comp _ _ _ f f' g := Subtype.ext (Matrix.add_mul f.val f'.val g.val)
  comp_add _ _ _ f g g' := Subtype.ext (Matrix.mul_add f.val g.val g'.val)

instance : Linear k (SupportedCat P k C) where
  homModule X Y := inferInstanceAs (Module k (homSub X Y))
  smul_comp _ _ _ r f g := Subtype.ext (Matrix.smul_mul r f.val g.val)
  comp_smul _ _ _ f r g := Subtype.ext (Matrix.mul_smul f.val r g.val)

omit [Invertible (2 : R)] in
/-- Composition retains ordinary matrix multiplication. -/
theorem comp_val {X Y Z : SupportedCat P k C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).val = f.val ⬝ g.val := rfl

omit [Invertible (2 : R)] in
/-- Erasing support commutes with finite sums. -/
theorem sum_val {X Y : SupportedCat P k C} {ι : Type} (s : Finset ι)
    (f : ι → (X ⟶ Y)) : (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val :=
  map_sum (homSub X Y).subtype f s

end SupportedCat

namespace FoamCat

/-- Erase quantum shifts and the lattice condition, retaining the actual matrices. -/
def forgetDegree : FoamCat P k C ⥤ SupportedCat P k C where
  obj X := { X with shift := 0 }
  map f := ⟨f.val, f.property.supported⟩
  map_id _ := rfl
  map_comp _ _ := rfl

instance : forgetDegree (P := P) (k := k) (C := C) |>.Additive where
  map_add := rfl

instance : forgetDegree (P := P) (k := k) (C := C) |>.Linear k where
  map_smul := fun _ _ => rfl

/-- The underlying finite complex of supported matrices. -/
def forgetCx (K : Cx (FoamCat P k C)) : Cx (SupportedCat P k C) :=
  (Cx.map forgetDegree).obj K

/-- Every quantum summand has the same faithful matrix target. -/
def matrixForget (K L : Cx (FoamCat P k C)) (q : ℤ) :
    (homComplexQ K L q).V →ₗ[k] (forgetCx K).X ⟶ (forgetCx L).X :=
  Cx.matrixMap (k := k) forgetDegree K ((shiftCx q).obj L)

/-- Entrywise erasure retains the matrix entries. -/
theorem matrixForget_apply_val (K L : Cx (FoamCat P k C)) (q : ℤ)
    (f : (homComplexQ K L q).V) (i : K.X.ι) (j : L.X.ι) :
    (matrixForget K L q f i j).val = (f i j).val := rfl

/-- Erasure of a foam matrix is injective in each specified quantum degree. -/
theorem matrixForget_injective (K L : Cx (FoamCat P k C)) (q : ℤ) :
    Function.Injective (matrixForget K L q) :=
  fun _ _ h => funext fun i => funext fun j =>
    Subtype.ext (congrArg (fun m : (forgetCx K).X.X i ⟶ (forgetCx L).X.X j => m.val)
      (congrFun (congrFun h i) j))

/-- Parity is preserved by erasure. -/
theorem matrixForget_sign (K L : Cx (FoamCat P k C)) (q : ℤ)
    (f : (homComplexQ K L q).V) :
    matrixForget K L q ((homComplexQ K L q).sgn f) =
      Cx.matrixSign (k := k) (forgetCx K) (forgetCx L) (matrixForget K L q f) :=
  Cx.matrixMap_sign forgetDegree K ((shiftCx q).obj L) f

/-- The commutator is preserved by erasure. -/
theorem matrixForget_d (K L : Cx (FoamCat P k C)) (q : ℤ)
    (f : (homComplexQ K L q).V) :
    matrixForget K L q ((homComplexQ K L q).d f) =
      Cx.homDifferential (k := k) (forgetCx K) (forgetCx L) (matrixForget K L q f) :=
  Cx.matrixMap_differential forgetDegree K ((shiftCx q).obj L) f

end FoamCat

end ExoticS4.Gl2.Tangle
