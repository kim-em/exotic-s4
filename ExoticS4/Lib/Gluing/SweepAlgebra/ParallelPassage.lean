module

public import ExoticS4.Lib.Gluing.SweepAlgebra.ParallelCurvature
public import ExoticS4.Lib.Gl2.Tangle.ForgetDegree

/-!
# Ordered passage on the two parallel foam resolutions

The supported matrix category lets us compare the ordinary and reverse
entries in common resolution coordinates. Each entry of the curved
differential comes from its indicated homogeneous foam lattice in
`ParallelCurvature`. The passage has the actual cylinder on each resolution,
with the regularization of F l.1741–1745.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle.FoamCat

open CategoryTheory CategoryTheory.Limits

variable {R k : Type} [CommRing R] [Invertible (2 : R)] [CommRing k] [Algebra k R]
  {P : Pigments R}

/-- The common order of resolutions, with the oriented smoothing first
(F l.1641–1645). -/
abbrev parallelFamily : Mat_ (SupportedCat P k Bool) :=
  ⟨Bool, fun b => forgetDegree.obj (parallelResolution b)⟩

/-- Read a homogeneous saddle in the common resolution coordinates. -/
def parallelSaddleEntry (b : Bool) :
    (parallelFamily (P := P) (k := k)).X b ⟶ (parallelFamily (P := P) (k := k)).X (!b) :=
  forgetDegree.map (X := parallelResolution b) (Y := shiftObj (parallelResolution (!b)) 1)
    (parallelSaddle b)

/-- Both signed crossing matrices after reading their homogeneous entries in
the common resolution coordinates (F l.1641–1651). -/
def parallelMatrix (negative : Bool) (z : k) :
    parallelFamily (P := P) (k := k) ⟶ parallelFamily :=
  match negative with
  | false => fun i j => match i, j with
      | true, false => parallelSaddleEntry true
      | false, true => (-z) • parallelSaddleEntry false
      | _, _ => 0
  | true => fun i j => match i, j with
      | false, true => parallelSaddleEntry false
      | true, false => (-z) • parallelSaddleEntry true
      | _, _ => 0

/-- The two nonzero matrix slots carry the actual homogeneous differential
and perturbation from the shifted crossing. -/
theorem parallelMatrix_entries (negative : Bool) (z : k) :
    ((parallelMatrix (P := P) negative z (!negative) negative).val =
      (parallelDifferential (P := P) (k := k) negative).val) ∧
    ((parallelMatrix (P := P) negative z negative (!negative)).val =
      (parallelPerturbation (P := P) negative z 0).val) := by
  cases negative <;> exact ⟨rfl, congrArg (· • _) (zero_sub z).symm⟩

/-- The diagonal passage entries are scalars times actual resolution
cylinders (F l.1741–1745). -/
def parallelPassageDiag (through turnback : k) :
    parallelFamily (P := P) (k := k) ⟶ parallelFamily :=
  fun i j => match i, j with
    | false, false => through • 𝟙 _
    | true, true => turnback • 𝟙 _
    | _, _ => 0

/-- The writhe-decreasing passage cleared by `z`, with phase `-1`
on the turnback and coefficient `z` on the through smoothing. -/
abbrev parallelCleared (z : k) : parallelFamily (P := P) (k := k) ⟶ parallelFamily :=
  parallelPassageDiag z (-1)

/-- The writhe-increasing passage is regular, with coefficient `-z`
on the turnback and phase `+1` on the through smoothing. -/
abbrev parallelIncreasing (z : k) : parallelFamily (P := P) (k := k) ⟶ parallelFamily :=
  parallelPassageDiag 1 (-z)

/-- Composition through the two smoothing indices (F l.1641–1651). -/
theorem parallel_comp_apply (f g : parallelFamily (P := P) (k := k) ⟶ parallelFamily)
    (i j : Bool) :
    (f ≫ g) i j = f i true ≫ g true j + f i false ≫ g false j :=
  Fintype.sum_bool (fun b : Bool => f i b ≫ g b j)

/-- The cleared and regular passages intertwine the two actual crossing
matrices before inversion (F l.1734–1745). -/
theorem parallel_passage (z : k) :
    parallelMatrix (P := P) false z ≫ parallelCleared z =
      parallelCleared z ≫ parallelMatrix true z ∧
    parallelMatrix (P := P) true z ≫ parallelIncreasing z =
      parallelIncreasing z ≫ parallelMatrix false z := by
  constructor <;> apply Mat_.hom_ext <;> intro i j <;>
    rw [parallel_comp_apply, parallel_comp_apply] <;> cases i <;> cases j <;>
    simp only [parallelMatrix, parallelCleared, parallelIncreasing, parallelPassageDiag,
      comp_zero, zero_comp, add_zero, zero_add, Linear.comp_smul, Linear.smul_comp,
      Category.comp_id, Category.id_comp, smul_zero, smul_smul, one_smul, mul_neg, neg_mul, mul_one,
      one_mul, neg_neg]

/-- Both round trips have the same factor `z` on both resolution cylinders.
After inversion this factor recovers the inverse passage (F l.1741–1745). -/
theorem parallel_passage_roundTrip (z : k) :
    parallelCleared (P := P) z ≫ parallelIncreasing z = parallelPassageDiag z z ∧
      parallelIncreasing (P := P) z ≫ parallelCleared z = parallelPassageDiag z z := by
  constructor <;> apply Mat_.hom_ext <;> intro i j <;> rw [parallel_comp_apply] <;>
    cases i <;> cases j <;>
    simp only [parallelCleared, parallelIncreasing, parallelPassageDiag, comp_zero,
      add_zero, zero_add, Linear.comp_smul, Category.comp_id, smul_zero, smul_smul,
      mul_neg, neg_mul, mul_one, one_mul, neg_neg]

/-- At coincidence the regular passages use complementary smoothing
cylinders, with the two chart phases of F l.1743–1745. -/
theorem parallel_passage_at_zero :
    parallelCleared (P := P) (0 : k) false false = 0 ∧
      parallelCleared (P := P) (0 : k) true true = (-1 : k) • 𝟙 _ ∧
      parallelIncreasing (P := P) (0 : k) false false = 𝟙 _ ∧
      parallelIncreasing (P := P) (0 : k) true true = 0 := by
  simp only [parallelCleared, parallelIncreasing, parallelPassageDiag, zero_smul, one_smul,
    neg_zero, and_self]

end ExoticS4.Gl2.Tangle.FoamCat
