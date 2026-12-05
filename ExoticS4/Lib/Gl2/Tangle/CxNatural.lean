/-
Natural transformations on finite complexes, used for MWW Lemma 3.9.
-/
module

public import ExoticS4.Lib.Gl2.Tangle.Cx

/-!
# Natural operations on finite complexes

An additive natural transformation acts diagonally on the cube indices of a finite
complex. Its naturality with the differential makes this a chain map. This supplies
the passage from boundary-dot naturality for foams to actual movie chain maps in
MWW arXiv:1907.12194, Lemma 3.9 (`k7-mww.txt`, lines 524–533).
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Gl2.Tangle.Cx

open CategoryTheory

variable {A B : Type*} [Category A] [Category B] [Preadditive A] [Preadditive B]
  {F G : A ⥤ B} [F.Additive] [G.Additive]

open scoped Classical in
/-- The diagonal action of a natural transformation on a finite family. -/
def natTransMatrix (η : F ⟶ G) (M : Mat_ A) : F.mapMat_.obj M ⟶ G.mapMat_.obj M :=
  fun i j => if h : i = j then η.app (M.X i) ≫ G.map (eqToHom (congrArg M.X h)) else 0

open scoped Classical in
/-- Multiplying on the right by the diagonal transformation applies it to each target. -/
theorem comp_natTransMatrix (η : F ⟶ G) {M N : Mat_ A} (f : M ⟶ N)
    (i : M.ι) (j : N.ι) :
    (F.mapMat_.map f ≫ natTransMatrix η N) i j = F.map (f i j) ≫ η.app (N.X j) := by
  simp [Mat_.comp_apply, natTransMatrix, comp_dite]

open scoped Classical in
/-- Multiplying on the left applies the transformation to each source. -/
theorem natTransMatrix_comp (η : F ⟶ G) {M N : Mat_ A} (f : M ⟶ N)
    (i : M.ι) (j : N.ι) :
    (natTransMatrix η M ≫ G.mapMat_.map f) i j = η.app (M.X i) ≫ G.map (f i j) := by
  simp [Mat_.comp_apply, natTransMatrix, dite_comp]

/-- Naturality holds for every matrix, including differentials and homotopies. -/
theorem natTransMatrix_naturality (η : F ⟶ G) {M N : Mat_ A} (f : M ⟶ N) :
    F.mapMat_.map f ≫ natTransMatrix η N = natTransMatrix η M ≫ G.mapMat_.map f :=
  funext fun i => funext fun j =>
    (comp_natTransMatrix η f i j).trans
      ((η.naturality (f i j)).trans (natTransMatrix_comp η f i j).symm)

/-- The diagonal action preserves every homological degree. -/
theorem natTransMatrix_deg (η : F ⟶ G) (M : Mat_ A) (d : M.ι → ℤ) :
    IsHomog (M := F.mapMat_.obj M) (N := G.mapMat_.obj M) d d 0
      (natTransMatrix η M) :=
  fun i j h => (congrArg d (Classical.byContradiction fun hij =>
    h (by simp [natTransMatrix, hij]))).symm.trans (add_zero _).symm

/-- A natural transformation induces natural chain maps on all finite complexes. -/
def mapNatTrans (η : F ⟶ G) : Cx.map F ⟶ Cx.map G where
  app K :=
    { f := natTransMatrix η K.X
      deg := natTransMatrix_deg η K.X K.deg
      comm := natTransMatrix_naturality η K.d }
  naturality := fun {_K _L} φ => Cx.hom_ext (natTransMatrix_naturality η φ.f)

end ExoticS4.Gl2.Tangle.Cx
