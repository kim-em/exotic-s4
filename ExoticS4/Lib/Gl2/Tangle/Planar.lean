/-
Planar operations on the category of webs and cobordisms: disjoint union and gluing of ends
(paper F, Section 2.2, l.1181-1200; Route S node K.1 of `blueprint/blueprint-F.md`).
-/
module

public import ExoticS4.Lib.Gl2.Tangle.Foam
public import ExoticS4.Lib.Gl2.Tangle.Cx

/-!
# Planar operations on webs and cobordisms

A planar arc diagram is a composite of three operations on webs:

* disjoint union, a functor of two variables `FoamCat.tensor`;
* permuting the incoming ends, a functor `FoamCat.reglue θ`;
* gluing the outgoing end `c` to the incoming end `c` for the labels `c` outside the range of
  an embedding `f`, a functor `FoamCat.reindex f`.

Each is `k`-linear and strictly functorial. Functoriality of the disjoint union is the
interchange law of Bar-Natan's canopolis; in the colouring model it is `Web.tmul_mul_tmul`. There
is no sign: all cobordisms have homological degree zero. The Koszul sign `(-1)^{h h'}` of
F l.1283 appears in the tensor product of complexes, `ExoticS4.Lib.Gl2.Tangle.CxTensor`.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle

open Equiv CategoryTheory

variable {C C' C₁ C₂ : Type} {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

namespace Web

variable {E E' : Type} [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E']

theorem reindex_proj_mul_proj (W : Web C E) (f : C' ↪ C) :
    (W.reindex f).proj ⬝ W.proj = ((W.reindex f).proj : Matrix _ _ R) := by
  rw [proj, proj, Matrix.diagonal_mul_diagonal]
  congr 1
  funext σ
  rw [chi_mul_chi]
  exact chi_congr ⟨fun h => h.1, fun h => ⟨h, ((reindex_adm f).1 h).1⟩⟩

end Web

open scoped Web

namespace FoamCat

/-- Gluing ends, as a functor. -/
def reindex (f : C' ↪ C) : FoamCat P k C ⥤ FoamCat P k C' where
  obj X := ⟨X.E, X.web.reindex f, X.shift⟩
  map {X Y} φ := ⟨(X.web.reindex f).proj ⬝ φ.val, φ.property.reindex f⟩
  map_id X := Subtype.ext (Web.reindex_proj_mul_proj X.web f)
  map_comp {X Y Z} φ ψ := Subtype.ext <| by
    change (X.web.reindex f).proj ⬝ (φ.val ⬝ ψ.val) =
      ((X.web.reindex f).proj ⬝ φ.val) ⬝ ((Y.web.reindex f).proj ⬝ ψ.val)
    have h := (φ.property.supported.reindex f).mul_proj
    rw [← Matrix.mul_assoc ((X.web.reindex f).proj ⬝ φ.val), h]
    exact (Matrix.mul_assoc _ _ _).symm

instance (f : C' ↪ C) : (reindex (P := P) (k := k) f).Additive where
  map_add {X _ φ ψ} := Subtype.ext (Matrix.mul_add (X.web.reindex f).proj φ.val ψ.val)

/-- Permuting the incoming ends, as a functor. -/
def reglue (θ : Perm C) : FoamCat P k C ⥤ FoamCat P k C where
  obj X := ⟨X.E, X.web.reglue θ, X.shift⟩
  map {_ _} φ := ⟨φ.val, φ.property.reglue θ⟩
  map_id X := Subtype.ext (Web.reglue_proj X.web θ).symm
  map_comp _ _ := rfl

instance (θ : Perm C) : (reglue (P := P) (k := k) θ).Additive where
  map_add := rfl

/-- The disjoint union of two webs with shifts. -/
def tensorObj (X : FoamCat P k C₁) (Y : FoamCat P k C₂) : FoamCat P k (C₁ ⊕ C₂) :=
  ⟨X.E ⊕ Y.E, X.web.tensor Y.web, X.shift + Y.shift⟩

/-- The disjoint union of two cobordisms. -/
def tensorHom {X X' : FoamCat P k C₁} {Y Y' : FoamCat P k C₂} (φ : X ⟶ X') (ψ : Y ⟶ Y') :
    tensorObj X Y ⟶ tensorObj X' Y' :=
  ⟨Web.tmul φ.val ψ.val, (φ.property.tmul ψ.property).of_eq (by
    change _ = (X'.shift + Y'.shift) - (X.shift + Y.shift)
    ring)⟩

/-- The disjoint union as a biadditive functor of two variables. -/
def tensor : Pairing (FoamCat P k C₁) (FoamCat P k C₂) (FoamCat P k (C₁ ⊕ C₂)) where
  obj := tensorObj
  map := tensorHom
  map_id X Y := Subtype.ext (Web.tmul_proj X.web Y.web)
  map_comp φ φ' ψ ψ' := Subtype.ext (Web.tmul_mul_tmul φ.val ψ.val φ'.val ψ'.val).symm
  map_add_left φ φ' ψ := Subtype.ext (Web.add_tmul φ.val φ'.val ψ.val)
  map_add_right φ ψ ψ' := Subtype.ext (Web.tmul_add φ.val ψ.val ψ'.val)

end FoamCat

end ExoticS4.Gl2.Tangle
