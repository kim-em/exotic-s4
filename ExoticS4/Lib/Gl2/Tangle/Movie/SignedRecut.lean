/- Recuts with signs on the resolutions (F l.1272–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.Recut

/-!
# Changing the signs of a cube

Multiplying each resolution by a sign conjugates the differential and gives an isomorphic
complex. A recut to the complex with changed signs is therefore a chain isomorphism. This is
the form of the exchanges in which the Koszul sign appears.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle
open CategoryTheory

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k]
  [Algebra k R] [Invertible (2 : R)] {C : Type}

namespace Cx

/-- The diagonal matrix of signs on a family of webs. -/
def signs (X : Mat_ (FoamCat P k C)) (ε : X.ι → ℤˣ) : X ⟶ X := fun i j => ε i • (𝟙 X : X ⟶ X) i j

theorem signs_comp {X Y : Mat_ (FoamCat P k C)} (ε : X.ι → ℤˣ) (f : X ⟶ Y) (i : X.ι) (j : Y.ι) :
    (signs X ε ≫ f) i j = ε i • f i j := by
  have h := congrFun₂ (Category.id_comp f) i j
  rw [Mat_.comp_apply] at h ⊢
  simp only [signs, Units.smul_def, Preadditive.zsmul_comp, ← Finset.smul_sum]
  rw [h]

theorem comp_signs {X Y : Mat_ (FoamCat P k C)} (ε : Y.ι → ℤˣ) (f : X ⟶ Y) (i : X.ι) (j : Y.ι) :
    (f ≫ signs Y ε) i j = ε j • f i j := by
  classical
  rw [Mat_.comp_apply, Finset.sum_eq_single j]
  · simp [signs, Units.smul_def, Mat_.id_apply_self]
  · intro t _ ht
    simp [signs, Mat_.id_apply_of_ne _ _ _ ht]
  · simp

theorem signs_signs (X : Mat_ (FoamCat P k C)) (ε : X.ι → ℤˣ) : signs X ε ≫ signs X ε = 𝟙 X := by
  refine Mat_.hom_ext _ _ fun i j => ?_
  rw [signs_comp]
  simp only [signs, smul_smul, Int.units_mul_self, one_smul]

/-- Conjugate the differential by a sign on each resolution. -/
def changeSigns (K : Cx (FoamCat P k C)) (ε : K.X.ι → ℤˣ) : Cx (FoamCat P k C) where
  X := K.X
  deg := K.deg
  d := signs K.X ε ≫ K.d ≫ signs K.X ε
  d_deg i j h := K.d_deg i j fun h0 => h (by rw [signs_comp, comp_signs, h0, smul_zero, smul_zero])
  d_comp_d := by
    have h : signs K.X ε ≫ signs K.X ε ≫ K.d ≫ signs K.X ε = K.d ≫ signs K.X ε := by
      rw [← Category.assoc, signs_signs, Category.id_comp]
    rw [Category.assoc, Category.assoc, h, ← Category.assoc K.d, K.d_comp_d, Limits.zero_comp,
      Limits.comp_zero]

theorem changeSigns_d (K : Cx (FoamCat P k C)) (ε : K.X.ι → ℤˣ) (i j : K.X.ι) :
    (K.changeSigns ε).d i j = (ε i * ε j) • K.d i j := by
  change (signs K.X ε ≫ K.d ≫ signs K.X ε) i j = _
  rw [signs_comp, comp_signs, smul_smul]

/-- Sign matrices preserve the homological degree. -/
theorem signs_deg (K : Cx (FoamCat P k C)) (ε : K.X.ι → ℤˣ) :
    IsHomog K.deg K.deg 0 (signs K.X ε) := by
  intro i j h
  by_cases hij : i = j
  · rw [hij, add_zero]
  · exact (h (by rw [signs, Mat_.id_apply_of_ne _ _ _ hij, smul_zero])).elim

/-- Changing signs gives an isomorphic complex. -/
def changeSignsIso (K : Cx (FoamCat P k C)) (ε : K.X.ι → ℤˣ) : K.changeSigns ε ≅ K where
  hom := ⟨signs K.X ε, signs_deg K ε, by
    change (signs K.X ε ≫ K.d ≫ signs K.X ε) ≫ signs K.X ε = _
    rw [Category.assoc, Category.assoc, signs_signs, Category.comp_id]
    rfl⟩
  inv := ⟨signs K.X ε, signs_deg K ε, by
    change _ = signs K.X ε ≫ signs K.X ε ≫ K.d ≫ signs K.X ε
    rw [← Category.assoc (signs K.X ε), signs_signs, Category.id_comp]
    rfl⟩
  hom_inv_id := Cx.hom_ext (signs_signs K.X ε)
  inv_hom_id := Cx.hom_ext (signs_signs K.X ε)

end Cx
end ExoticS4.Gl2.Tangle
