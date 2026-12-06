/- Finite shifts and cones in the category of foam complexes, F lines 2596–2601. -/
module

public import ExoticS4.Lib.Gl2.Tangle.CxDG

/-!
# Cone matrices for finite complexes

Regrading a complex multiplies its differential by the parity of the shift.
The cone uses the actual sum of the shifted source and target and the
given arrow as its off-diagonal differential. Its block maps are homogeneous
matrices in the commutator Hom complexes.
-/

public noncomputable section

namespace ExoticS4.Gl2.Tangle.Cx

open CategoryTheory CategoryTheory.Limits

variable {A : Type*} [Category.{0} A] [Preadditive A]

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Homological shift with the cohomological convention
`(X[n])^i = X^(i+n)`. -/
@[expose, reducible] def hShift (X : Cx A) (n : ℤ) : Cx A where
  X := X.X
  deg i := X.deg i - n
  d := (Int.negOnePow n : ℤ) • X.d
  d_deg := by
    intro i j hij
    have h := X.d_deg i j (fun hz => hij (by
      change (Int.negOnePow n : ℤ) • X.d i j = 0
      rw [hz, smul_zero]))
    change X.deg j - n = X.deg i - n + 1
    omega
  d_comp_d := by
    simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul, X.d_comp_d, smul_zero]

private def sumMat (M N : Mat_ A) : Mat_ A :=
  ⟨M.ι ⊕ N.ι, Sum.elim M.X N.X⟩

private def sumInl (M N : Mat_ A) : M ⟶ sumMat M N :=
  fun i j => match j with
    | .inl j => (𝟙 M) i j
    | .inr _ => 0

private def sumInr (M N : Mat_ A) : N ⟶ sumMat M N :=
  fun i j => match j with
    | .inl _ => 0
    | .inr j => (𝟙 N) i j

private def sumFst (M N : Mat_ A) : sumMat M N ⟶ M :=
  fun i j => match i with
    | .inl i => (𝟙 M) i j
    | .inr _ => 0

private def sumSnd (M N : Mat_ A) : sumMat M N ⟶ N :=
  fun i j => match i with
    | .inl _ => 0
    | .inr i => (𝟙 N) i j

@[reassoc (attr := simp)]
private theorem sumInl_fst (M N : Mat_ A) : sumInl M N ≫ sumFst M N = 𝟙 M := by
  ext i j
  change (∑ t : M.ι ⊕ N.ι, sumInl M N i t ≫ sumFst M N t j) = _
  rw [Fintype.sum_sum_type]
  simpa only [sumInl, sumFst, zero_comp, Finset.sum_const_zero, add_zero, ← Mat_.comp_apply] using
    congrFun (congrFun (Category.id_comp (𝟙 M)) i) j

@[reassoc (attr := simp)]
private theorem sumInr_snd (M N : Mat_ A) : sumInr M N ≫ sumSnd M N = 𝟙 N := by
  ext i j
  change (∑ t : M.ι ⊕ N.ι, sumInr M N i t ≫ sumSnd M N t j) = _
  rw [Fintype.sum_sum_type]
  simpa only [sumInr, sumSnd, zero_comp, Finset.sum_const_zero, zero_add, ← Mat_.comp_apply] using
    congrFun (congrFun (Category.id_comp (𝟙 N)) i) j

@[reassoc (attr := simp)]
private theorem sumInl_snd (M N : Mat_ A) : sumInl M N ≫ sumSnd M N = 0 := by
  ext i j
  change (∑ t : M.ι ⊕ N.ι, sumInl M N i t ≫ sumSnd M N t j) = 0
  simp only [Fintype.sum_sum_type, sumInl, sumSnd, zero_comp, comp_zero,
    Finset.sum_const_zero, add_zero]

@[reassoc (attr := simp)]
private theorem sumInr_fst (M N : Mat_ A) : sumInr M N ≫ sumFst M N = 0 := by
  ext i j
  change (∑ t : M.ι ⊕ N.ι, sumInr M N i t ≫ sumFst M N t j) = 0
  simp only [Fintype.sum_sum_type, sumInr, sumFst, zero_comp, comp_zero,
    Finset.sum_const_zero, add_zero]

private theorem sum_split (M N : Mat_ A) :
    sumFst M N ≫ sumInl M N + sumSnd M N ≫ sumInr M N = 𝟙 (sumMat M N) := by
  classical
  ext i j
  have eM (i j : M.ι) : (𝟙 (sumMat M N)) (.inl i) (.inl j) = (𝟙 M) i j := by
    by_cases h : i = j
    · subst j
      simp only [Mat_.id_apply_self, sumMat, Sum.elim_inl]
    · rw [Mat_.id_apply_of_ne _ _ _ (fun e => h (Sum.inl_injective e)),
        Mat_.id_apply_of_ne _ _ _ h]
  have eN (i j : N.ι) : (𝟙 (sumMat M N)) (.inr i) (.inr j) = (𝟙 N) i j := by
    by_cases h : i = j
    · subst j
      simp only [Mat_.id_apply_self, sumMat, Sum.elim_inr]
    · rw [Mat_.id_apply_of_ne _ _ _ (fun e => h (Sum.inr_injective e)),
        Mat_.id_apply_of_ne _ _ _ h]
  cases i <;> cases j <;>
    simp only [Mat_.add_apply, Mat_.comp_apply, sumFst, sumSnd, sumInl, sumInr, zero_comp,
      comp_zero, Finset.sum_const_zero, zero_add, add_zero, eM, eN] <;>
    first
    | exact congrFun (congrFun (Category.id_comp (𝟙 M)) _) _
    | exact congrFun (congrFun (Category.id_comp (𝟙 N)) _) _
    | symm; apply Mat_.id_apply_of_ne; simp

private theorem sumInl_deg (X Y : Cx A) :
    IsHomog X.deg (Sum.elim X.deg Y.deg) 0 (sumInl X.X Y.X) := by
  intro i j
  cases j with
  | inl j => exact IsHomog.id (dM := X.deg) i j
  | inr j => exact fun h => (h rfl).elim

private theorem sumInr_deg (X Y : Cx A) :
    IsHomog Y.deg (Sum.elim X.deg Y.deg) 0 (sumInr X.X Y.X) := by
  intro i j
  cases j with
  | inl j => exact fun h => (h rfl).elim
  | inr j => exact IsHomog.id (dM := Y.deg) i j

private theorem sumFst_deg (X Y : Cx A) :
    IsHomog (Sum.elim X.deg Y.deg) X.deg 0 (sumFst X.X Y.X) := by
  intro i j
  cases i with
  | inl i => exact IsHomog.id (dM := X.deg) i j
  | inr i => exact fun h => (h rfl).elim

private theorem sumSnd_deg (X Y : Cx A) :
    IsHomog (Sum.elim X.deg Y.deg) Y.deg 0 (sumSnd X.X Y.X) := by
  intro i j
  cases i with
  | inl i => exact fun h => (h rfl).elim
  | inr i => exact IsHomog.id (dM := Y.deg) i j

variable {X Y : Cx A}

private theorem cone_arrow_deg (f : X ⟶ Y) : IsHomog (X.hShift 1).deg Y.deg 1 f.f := by
  intro i j hij
  have h := f.deg i j hij
  change Y.deg j = (X.deg i - 1) + 1
  omega

private theorem hShift_one_d (X : Cx A) : (X.hShift 1).d = -X.d := by
  simp [hShift]

private def coneD (f : X ⟶ Y) : sumMat X.X Y.X ⟶ sumMat X.X Y.X :=
  sumFst X.X Y.X ≫ (X.hShift 1).d ≫ sumInl X.X Y.X +
    sumSnd X.X Y.X ≫ Y.d ≫ sumInr X.X Y.X + sumFst X.X Y.X ≫ f.f ≫ sumInr X.X Y.X

private theorem coneD_sq (f : X ⟶ Y) : coneD f ≫ coneD f = 0 := by
  simp only [coneD, Preadditive.add_comp, Preadditive.comp_add, Category.assoc, sumInl_fst_assoc,
    sumInl_snd_assoc, sumInr_fst_assoc, sumInr_snd_assoc, zero_comp, comp_zero, zero_add, add_zero]
  rw [← Category.assoc (X.hShift 1).d (X.hShift 1).d, (X.hShift 1).d_comp_d,
    ← Category.assoc Y.d Y.d, Y.d_comp_d]
  simp only [Int.negOnePow_one, Units.val_neg, Units.val_one, neg_smul, one_smul,
    Preadditive.neg_comp, Preadditive.comp_neg, zero_comp, comp_zero, zero_add]
  rw [← Category.assoc X.d f.f, f.comm, Category.assoc, add_neg_cancel]

/-- The finite mapping cone of an actual chain map. The matrix order is the
shifted source followed by the target. -/
def cone (f : X ⟶ Y) : Cx A where
  X := sumMat X.X Y.X
  deg := Sum.elim (X.hShift 1).deg Y.deg
  d := coneD f
  d_deg :=
    ((sumFst_deg (X.hShift 1) Y).comp ((X.hShift 1).d_deg.comp
      (sumInl_deg (X.hShift 1) Y))).add
        ((sumSnd_deg (X.hShift 1) Y).comp (Y.d_deg.comp (sumInr_deg (X.hShift 1) Y))) |>.add
          ((sumFst_deg (X.hShift 1) Y).comp ((cone_arrow_deg f).comp
            (sumInr_deg (X.hShift 1) Y)))
  d_comp_d := coneD_sq f

/-! ### Homogeneous block maps -/

/-- The graded inclusion of the shifted source. -/
def coneInclSource (f : X ⟶ Y) : (X.hShift 1).X ⟶ (cone f).X := sumInl X.X Y.X

/-- The graded inclusion of the target. -/
def coneInclTarget (f : X ⟶ Y) : Y.X ⟶ (cone f).X := sumInr X.X Y.X

/-- The graded projection to the shifted source. -/
def coneProjSource (f : X ⟶ Y) : (cone f).X ⟶ (X.hShift 1).X := sumFst X.X Y.X

/-- The graded projection to the target. -/
def coneProjTarget (f : X ⟶ Y) : (cone f).X ⟶ Y.X := sumSnd X.X Y.X

theorem coneInclSource_deg (f : X ⟶ Y) : IsHomog (X.hShift 1).deg (cone f).deg 0
    (coneInclSource f) := sumInl_deg (X.hShift 1) Y

theorem coneInclTarget_deg (f : X ⟶ Y) : IsHomog Y.deg (cone f).deg 0
    (coneInclTarget f) := sumInr_deg (X.hShift 1) Y

theorem coneProjSource_deg (f : X ⟶ Y) : IsHomog (cone f).deg (X.hShift 1).deg 0
    (coneProjSource f) := sumFst_deg (X.hShift 1) Y

theorem coneProjTarget_deg (f : X ⟶ Y) : IsHomog (cone f).deg Y.deg 0
    (coneProjTarget f) := sumSnd_deg (X.hShift 1) Y

/-- The underlying matrix of the arrow has degree one out of the shifted source. -/
theorem coneArrow_deg (f : X ⟶ Y) : IsHomog (X.hShift 1).deg Y.deg 1 f.f :=
  cone_arrow_deg f

theorem coneInclSource_projSource (f : X ⟶ Y) :
    coneInclSource f ≫ coneProjSource f = 𝟙 (X.hShift 1).X := sumInl_fst X.X Y.X

theorem coneInclTarget_projTarget (f : X ⟶ Y) :
    coneInclTarget f ≫ coneProjTarget f = 𝟙 Y.X := sumInr_snd X.X Y.X

theorem coneInclTarget_projSource (f : X ⟶ Y) :
    coneInclTarget f ≫ coneProjSource f = 0 := sumInr_fst X.X Y.X

theorem cone_split (f : X ⟶ Y) :
    coneProjSource f ≫ coneInclSource f + coneProjTarget f ≫ coneInclTarget f = 𝟙 (cone f).X :=
  sum_split X.X Y.X

/-- From the unshifted complex to its shift, the identity matrix has degree `-n`. -/
theorem hShift_to_deg (X : Cx A) (n : ℤ) : IsHomog X.deg (X.hShift n).deg (-n) (𝟙 X.X) := by
  intro i j hij
  have h := IsHomog.id (dM := X.deg) i j hij
  change X.deg j - n = X.deg i + -n
  omega

/-- From the shift back to the unshifted complex, the identity matrix has degree `n`. -/
theorem hShift_from_deg (X : Cx A) (n : ℤ) : IsHomog (X.hShift n).deg X.deg n (𝟙 X.X) := by
  intro i j hij
  have h := IsHomog.id (dM := X.deg) i j hij
  change X.deg j = X.deg i - n + n
  omega

variable {k : Type} [CommRing k] [Linear k A]

/-- The nonclosed inclusion sees the cone arrow with positive sign. -/
theorem coneInclSource_d (f : X ⟶ Y) :
    homDifferential (k := k) (X.hShift 1) (cone f) (coneInclSource f) =
      f.f ≫ coneInclTarget f := by
  rw [homDifferential_apply, matrixSign_of_homog (coneInclSource_deg f)]
  simp only [Int.negOnePow_zero, Units.val_one, one_smul]
  change sumInl X.X Y.X ≫ coneD f - (X.hShift 1).d ≫ sumInl X.X Y.X = _
  simp only [coneD, Preadditive.comp_add, sumInl_fst_assoc, sumInl_snd_assoc, zero_comp,
    add_zero, add_sub_cancel_left, coneInclTarget]

theorem coneInclTarget_d (f : X ⟶ Y) :
    homDifferential (k := k) Y (cone f) (coneInclTarget f) = 0 := by
  rw [homDifferential_apply, matrixSign_of_homog (coneInclTarget_deg f)]
  simp only [Int.negOnePow_zero, Units.val_one, one_smul]
  change sumInr X.X Y.X ≫ coneD f - Y.d ≫ sumInr X.X Y.X = _
  simp only [coneD, Preadditive.comp_add, sumInr_fst_assoc, sumInr_snd_assoc, zero_comp,
    zero_add, add_zero, sub_self]

theorem coneProjSource_d (f : X ⟶ Y) :
    homDifferential (k := k) (cone f) (X.hShift 1) (coneProjSource f) = 0 := by
  rw [homDifferential_apply, matrixSign_of_homog (coneProjSource_deg f)]
  simp only [Int.negOnePow_zero, Units.val_one, one_smul]
  change sumFst X.X Y.X ≫ (X.hShift 1).d - coneD f ≫ sumFst X.X Y.X = _
  simp only [coneD, Preadditive.add_comp, Category.assoc, sumInl_fst, sumInr_fst,
    Category.comp_id, comp_zero, add_zero, sub_self]

/-- The nonclosed projection sees the cone arrow with negative sign. -/
theorem coneProjTarget_d (f : X ⟶ Y) :
    homDifferential (k := k) (cone f) Y (coneProjTarget f) = -(coneProjSource f ≫ f.f) := by
  rw [homDifferential_apply, matrixSign_of_homog (coneProjTarget_deg f)]
  simp only [Int.negOnePow_zero, Units.val_one, one_smul]
  change sumSnd X.X Y.X ≫ Y.d - coneD f ≫ sumSnd X.X Y.X = _
  simp only [coneD, Preadditive.add_comp, Category.assoc, sumInl_snd, sumInr_snd,
    Category.comp_id, comp_zero, zero_add, sub_add_cancel_left, coneProjSource]

theorem coneArrow_d (f : X ⟶ Y) :
    homDifferential (k := k) (X.hShift 1) Y f.f = 0 := by
  rw [homDifferential_apply, matrixSign_of_homog (coneArrow_deg f), hShift_one_d]
  simp only [Int.negOnePow_one, Units.val_neg, Units.val_one, neg_smul, one_smul,
    Preadditive.neg_comp, Preadditive.comp_neg, neg_neg, f.comm, sub_self]

theorem hShift_to_d (X : Cx A) (n : ℤ) :
    homDifferential (k := k) X (X.hShift n) (𝟙 X.X) = 0 := by
  rw [homDifferential_apply, matrixSign_of_homog (hShift_to_deg X n)]
  simp only [Category.id_comp, hShift, Int.negOnePow_neg, Preadditive.comp_zsmul,
    Category.comp_id, sub_self]

theorem hShift_from_d (X : Cx A) (n : ℤ) :
    homDifferential (k := k) (X.hShift n) X (𝟙 X.X) = 0 := by
  rw [homDifferential_apply, matrixSign_of_homog (hShift_from_deg X n)]
  simp only [Category.id_comp, hShift, Preadditive.comp_zsmul, Category.comp_id,
    GComplex.negOnePow_smul_smul, sub_self]

end ExoticS4.Gl2.Tangle.Cx
