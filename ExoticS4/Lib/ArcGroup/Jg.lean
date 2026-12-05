/-
The group functor `J^g` of paper X, Theorem 7.1.
-/
module

public import ExoticS4.Lib.ArcGroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.FunctorOfPoints

/-!
# The arc group `J^g` with constant determinant

X Theorem 7.1 (X lines 3883-3884) introduces

  `J^g(A) = {g ∈ GL₂(A[[u]]) : det g ∈ Aˣ}`,

the group whose graded representations are the perverse heart of the unlifted annular category in
all signed windings; winding is the character of the constant scalar torus, and the winding-zero
component is `Rep_gr PGL₂[[u]]`.

We define `J^g` as a group functor `CommAlgCat k ⥤ GrpCat` on matrices. It is the subfunctor of
the positive loop group of `GL₂` (`TauCeti.HopfAlgebra.positiveLoopGroup k 𝒪(GL₂)`, identified
with matrices by `TauCeti.GeneralLinear.pointsMulEquiv`) cut out by the condition that the
determinant is a constant arc; equivalently the fibre product `L⁺GL₂ ×_{L⁺𝔾ₘ} 𝔾ₘ`, an affine
group scheme. Its coordinate Hopf algebra is not constructed here.

## Main definitions

* `ExoticS4.ArcGroup.constDetSubgroup A`: the subgroup `J^g(A)` of `GL₂(A⟦X⟧)`.
* `ExoticS4.ArcGroup.Jg k`: the group functor `J^g`.
* `ExoticS4.ArcGroup.scalarTorus`: the constant scalar torus `Aˣ → J^g(A)`.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory Matrix PowerSeries

namespace ExoticS4.ArcGroup

/-- `J^g(A) = {g ∈ GL₂(A⟦X⟧) : det g ∈ Aˣ}` (X line 3884): the invertible matrices of arcs whose
determinant is a constant unit. -/
def constDetSubgroup (A : Type*) [CommRing A] : Subgroup (GL (Fin 2) A⟦X⟧) :=
  (Units.map (C : A →+* A⟦X⟧).toMonoidHom).range.comap GeneralLinearGroup.det

lemma mem_constDetSubgroup {A : Type*} [CommRing A] {g : GL (Fin 2) A⟦X⟧} :
    g ∈ constDetSubgroup A ↔ ∃ a : Aˣ, C (a : A) = (g : Matrix (Fin 2) (Fin 2) A⟦X⟧).det := by
  simp [constDetSubgroup, Units.ext_iff]

/-- A coefficient map `A → B` carries `J^g(A)` into `J^g(B)`. -/
lemma map_mem_constDetSubgroup {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    {g : GL (Fin 2) A⟦X⟧} (hg : g ∈ constDetSubgroup A) :
    GeneralLinearGroup.map (PowerSeries.map φ) g ∈ constDetSubgroup B := by
  obtain ⟨a, ha⟩ := mem_constDetSubgroup.mp hg
  refine mem_constDetSubgroup.mpr ⟨Units.map φ a, ?_⟩
  have := congr(PowerSeries.map φ $ha)
  simpa [RingHom.map_det] using this

/-- The group functor `J^g` of X Theorem 7.1: `A ↦ {g ∈ GL₂(A⟦X⟧) : det g ∈ Aˣ}`. -/
def Jg (k : Type u) [CommRing k] : CommAlgCat.{u} k ⥤ GrpCat.{u} where
  obj A := GrpCat.of (constDetSubgroup A)
  map {A B} φ := GrpCat.ofHom
    (((GeneralLinearGroup.map (PowerSeries.map φ.hom.toRingHom)).comp
      (constDetSubgroup A).subtype).codRestrict (constDetSubgroup B)
        fun g => map_mem_constDetSubgroup _ g.property)
  map_id A := by
    ext g : 3
    simp only [GrpCat.hom_ofHom, MonoidHom.codRestrict_apply, MonoidHom.comp_apply,
      Subgroup.subtype_apply, GrpCat.hom_id, MonoidHom.id_apply, CommAlgCat.hom_id]
    refine Matrix.GeneralLinearGroup.ext fun i j => PowerSeries.ext fun n => ?_
    simp [GeneralLinearGroup.map_apply]
  map_comp φ ψ := by
    ext g : 3
    simp only [GrpCat.hom_ofHom, MonoidHom.codRestrict_apply, MonoidHom.comp_apply,
      Subgroup.subtype_apply, GrpCat.hom_comp, CommAlgCat.hom_comp]
    refine Matrix.GeneralLinearGroup.ext fun i j => PowerSeries.ext fun n => ?_
    simp [GeneralLinearGroup.map_apply]

/-- The constant scalar torus `𝔾ₘ → J^g`, `a ↦ a · 1`. Winding is its character
(X Theorem 7.1). -/
def scalarTorus (A : Type*) [CommRing A] : Aˣ →* constDetSubgroup A :=
  ((GeneralLinearGroup.scalar (Fin 2)).comp (Units.map (C : A →+* A⟦X⟧).toMonoidHom)).codRestrict
    (constDetSubgroup A) fun a => by
      refine mem_constDetSubgroup.mpr ⟨a ^ 2, ?_⟩
      simp

end ExoticS4.ArcGroup
