module

public import ExoticS4.Paper.Handles.MatchedArcs
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The exterior Jacobian test for the nine handle matches

The four polygon coordinates give the first four pivots. The last five pivots
are the three free-pair traces (product trace first) and the second trace of
each framed pair (X l.6113–6156).
-/

@[expose] public noncomputable section

namespace ExoticS4.Handles.MatchedArcs

open MvPolynomial

variable {k : Type*} [CommRing k]

/-- Order of the matching rows in the selected square minor (X l.6147–6150). -/
def pivotRow (i : Fin 9) : Fin 9 := ![0, 1, 3, 4, 8, 6, 7, 5, 2] i

/-- Order of the ambient coordinates in the selected square minor (X l.6147–6150). -/
def pivotCoordinate (i : Fin 9) : Coordinate :=
  ![.inr 0, .inr 1, .inr 2, .inr 3, .inl .ab45, .inl .a45, .inl .b45,
    .inl .b12, .inl .b03] i

/-- The indicated minor of the actual nine squared matching equations (X l.6147–6156). -/
def pivotJacobian (a : ActiveData k) : Matrix (Fin 9) (Fin 9) (MvPolynomial Coordinate k) :=
  fun i j => pderiv (pivotCoordinate j) (equation a (pivotRow i))

private abbrev subtractPivot (J : Matrix (Fin 9) (Fin 9) (MvPolynomial Coordinate k))
    (i j : Fin 9) :=
  J.updateRow i (J i + (-1 : MvPolynomial Coordinate k) • J j)

private def reducedJacobian (a : ActiveData k) :
    Matrix (Fin 9) (Fin 9) (MvPolynomial Coordinate k) :=
  let J := pivotJacobian a
  let J := subtractPivot J 4 3
  let J := subtractPivot J 5 2
  let J := subtractPivot J 6 0
  let J := subtractPivot J 7 1
  subtractPivot J 8 0

private theorem reducedJacobian_det (a : ActiveData k) :
    (reducedJacobian a).det = (pivotJacobian a).det := by
  simp (disch := decide) only [reducedJacobian, subtractPivot, Matrix.det_updateRow_add_smul_self]

private theorem pderiv_two (i : Coordinate) :
    pderiv i (2 : MvPolynomial Coordinate k) = 0 :=
  (pderiv i).map_natCast 2

private theorem pderiv_four (i : Coordinate) :
    pderiv i (4 : MvPolynomial Coordinate k) = 0 :=
  (pderiv i).map_natCast 4

private theorem reducedJacobian_upper (a : ActiveData k) :
    (reducedJacobian a).IsUpperTriangular := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [reducedJacobian, subtractPivot, Matrix.updateRow_apply,
    pivotJacobian, pivotCoordinate, pivotRow, equation, matchPolygon, squaredReading, signedReading,
    longitudeCommutator, freeCommutator, polygon, handle, pderiv_two, pderiv_four]

/-- The longitude commutator on the framed bar 03 (X l.6124–6126). -/
abbrev longitude03 (a : ActiveData k) : MvPolynomial Coordinate k :=
  longitudeCommutator (handle .a03) (handle .b03) a.c03 a.h03

/-- The longitude commutator on the framed bar 12 (X l.6124–6126). -/
abbrev longitude12 (a : ActiveData k) : MvPolynomial Coordinate k :=
  longitudeCommutator (handle .a12) (handle .b12) a.c12 a.h12

/-- The commutator on the free-pair bar 45 (X l.6127–6129). -/
abbrev commutator45 : MvPolynomial Coordinate k :=
  freeCommutator (handle .a45) (handle .b45) (handle .ab45)

/-- Polynomial expression for the minor, prior to imposing matching (X l.6124–6156). -/
def pivotDet (a : ActiveData k) : MvPolynomial Coordinate k :=
  2 ^ 5 * handle .a45 * handle .b45 * commutator45 * longitude12 a * longitude03 a *
    C a.h03 * C a.h12 *
    (2 * handle .b03 - C a.c03 * handle .a03) *
    (2 * handle .b12 - C a.c12 * handle .a12) *
    (2 * handle .ab45 - handle .a45 * handle .b45)

private def pivotDiagonal (a : ActiveData k) (i : Fin 9) : MvPolynomial Coordinate k :=
  ![-1, -1, -1, -1, 2 * commutator45 * (2 * handle .ab45 - handle .a45 * handle .b45),
    2 * handle .a45, 2 * handle .b45,
    2 * longitude12 a * C a.h12 * (2 * handle .b12 - C a.c12 * handle .a12),
    2 * longitude03 a * C a.h03 * (2 * handle .b03 - C a.c03 * handle .a03)] i

private theorem reducedJacobian_diagonal (a : ActiveData k) (i : Fin 9) :
    reducedJacobian a i i = pivotDiagonal a i := by
  fin_cases i <;> simp [reducedJacobian, subtractPivot, Matrix.updateRow_apply,
    pivotJacobian, pivotCoordinate, pivotRow, equation, matchPolygon, squaredReading, signedReading,
    pivotDiagonal, longitudeCommutator, freeCommutator, polygon, handle, pderiv_two,
    pderiv_four] <;> ring

/-- Symbolic determinant calculation for the actual matching polynomials (X l.6147–6156). -/
theorem pivotJacobian_det (a : ActiveData k) : (pivotJacobian a).det = pivotDet a := by
  rw [← reducedJacobian_det, Matrix.det_of_isUpperTriangular (reducedJacobian_upper a)]
  simp only [reducedJacobian_diagonal, Fin.prod_univ_succ, Fin.prod_univ_zero, pivotDiagonal,
    Matrix.cons_val_zero, Matrix.cons_val_succ, pivotDet]
  ring

/-- The square of a second-trace pivot in four squared trace readings (X l.6105–6109).
The arguments are the squared traces of the two elements, their product and their
inverse product. -/
def secondTracePivotSquare (a b ab abInv : k) : k :=
  4 * b + ab * a - 2 * (a * b + ab - abInv)

/-- The square of a product-trace pivot in the same four exterior readings
(X l.6105–6109, 6129). -/
def productTracePivotSquare (a b ab abInv : k) : k :=
  4 * ab + a * b - 2 * (a * b + ab - abInv)

theorem secondTracePivotSquare_of_traces (a b ab : k) :
    secondTracePivotSquare (a ^ 2) (b ^ 2) (ab ^ 2) ((a * b - ab) ^ 2) =
      (2 * b - ab * a) ^ 2 := by
  unfold secondTracePivotSquare
  ring

theorem productTracePivotSquare_of_traces (a b ab : k) :
    productTracePivotSquare (a ^ 2) (b ^ 2) (ab ^ 2) ((a * b - ab) ^ 2) =
      (2 * ab - a * b) ^ 2 := by
  unfold productTracePivotSquare
  ring

/-- The minor squared, expressed only in squared readings from the exterior and the
fixed longitude coefficients (X l.6105–6109, 6174–6177). -/
def exteriorMinorTest (a : ActiveData k) : MvPolynomial Coordinate k :=
  let x := handle .a03
  let y := handle .b03
  let X₁ := handle .a12
  let Y := handle .b12
  let u := handle .a45
  let v := handle .b45
  let z := handle .ab45
  let c := C a.c03
  let C₁ := C a.c12
  2 ^ 10 * C a.h03 ^ 2 * C a.h12 ^ 2 * u ^ 2 * v ^ 2 *
    commutator45 ^ 2 * longitude12 a ^ 2 * longitude03 a ^ 2 *
    secondTracePivotSquare (x ^ 2) (y ^ 2) (c ^ 2) ((x * y - c) ^ 2) *
    secondTracePivotSquare (X₁ ^ 2) (Y ^ 2) (C₁ ^ 2) ((X₁ * Y - C₁) ^ 2) *
    productTracePivotSquare (u ^ 2) (v ^ 2) (z ^ 2) ((u * v - z) ^ 2)

theorem exteriorMinorTest_eq (a : ActiveData k) :
    exteriorMinorTest a = (pivotJacobian a).det ^ 2 := by
  rw [pivotJacobian_det]
  simp only [exteriorMinorTest, secondTracePivotSquare_of_traces,
    productTracePivotSquare_of_traces, pivotDet]
  ring

/-- The selected Jacobian is invertible in any extension or further localization where
the ordinary squared exterior reading is inverted (X l.6147–6156, 6174–6177). -/
theorem pivotJacobian_isUnit {R : Type*} [CommRing R] (a : ActiveData k)
    (f : MvPolynomial Coordinate k →+* R) (hf : IsUnit (f (exteriorMinorTest a))) :
    IsUnit (f.mapMatrix (pivotJacobian a)) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  rw [exteriorMinorTest_eq, map_pow, f.map_det] at hf
  exact (isUnit_pow_succ_iff (n := 1)).mp hf

/-- The nine full rows are linearly independent on the ordinary open, including at
every field-valued point (X l.6147–6156). -/
theorem rankNine {R : Type*} [CommRing R] (a : ActiveData k)
    (f : MvPolynomial Coordinate k →+* R) (hf : IsUnit (f (exteriorMinorTest a))) :
    LinearIndependent R (fun (i : Fin 9) (v : Coordinate) =>
      f (pderiv v (equation a (pivotRow i)))) := by
  let select : (Coordinate → R) →ₗ[R] (Fin 9 → R) :=
    { toFun := fun g => g ∘ pivotCoordinate
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact LinearIndependent.of_comp select
    (Matrix.linearIndependent_rows_of_isUnit (pivotJacobian_isUnit a f hf))

/-- Add the squared minor to the ordinary exterior tests (X l.6174–6177). -/
def jacobianTests (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k)) :
    Set (MvPolynomial Coordinate k) :=
  insert (exteriorMinorTest a) tests

/-- Evaluate ordinary functions in the constant term of the universal arc
(X l.6088–6089). -/
def constantReading (P : ArcPresentation k Coordinate) :
    MvPolynomial Coordinate k →+* P.Ring :=
  PowerSeries.constantCoeff.comp
    ((PowerSeries.map (Ideal.Quotient.mkₐ k (Ideal.span P.relations)).toRingHom).comp
      (aeval P.series).toRingHom)

private theorem constantReading_eq (P : ArcPresentation k Coordinate)
    (p : MvPolynomial Coordinate k) : constantReading P p = P.read p 0 := by
  simp only [constantReading, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_map, ArcPresentation.read, ArcPresentation.coeff]

/-- The chosen minor is invertible on both matched arc rings with this ordinary test
(X l.6152–6163, 6174–6177). -/
theorem matchedArc_pivotJacobian_isUnit (a : ActiveData k)
    (tests : Set (MvPolynomial Coordinate k)) (final : Bool) :
    IsUnit ((constantReading (presentation a (jacobianTests a tests) final)).mapMatrix
      (pivotJacobian a)) := by
  apply pivotJacobian_isUnit
  rw [constantReading_eq]
  exact (presentation a (jacobianTests a tests) final).ordinary_unit
    ⟨exteriorMinorTest a, Or.inl (Set.mem_insert _ _)⟩

end ExoticS4.Handles.MatchedArcs
