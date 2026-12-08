import ExoticS4.Paper.Handles.MatchedArcs
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The Jacobian of the nine matches for three free pairs

Lemma X:10.1 counts dimensions on the order-zero matching locus: three handles contribute
three equations each in an ambient scheme of dimension `3 + 3 + 3 + 4 = 13`, and the
Jacobian of the nine equations has rank nine along their zero locus (X 6147–6156). For the
knot bars this is `ExoticS4.Handles.MatchedArcs.rankNine`.

Here all three handle bars are product bars `S¹ × Σ₁,₁ × I` (X 624–632), as in the sphere
`X_prod` of `blueprint/spikes/X-product-bar.md`. Each bar has the three trace coordinates
`(tr a, tr b, tr ab)` of its free pair, and its external circle reads the commutator
trace. The ambient dimension is again `13`, with no framing coordinates and no fixed knot
data, and the nine squared matches have Jacobian of rank nine wherever the three
quantities `2 zᵢ - (product of the two generator traces)` are nonzero, together with the
five traces that are squared in the selected rows (`rankNine`). The four free coordinates
left over are the traces `x, y, X, Y` of the pairs in bars `03` and `12`.
-/

noncomputable section

namespace ExoticS4.Spikes.ProductBar.Jacobian

open MvPolynomial
open ExoticS4.Handles.MatchedArcs (matchPolygon)

/-- The trace coordinates of the three free pairs: the two generators and their product. -/
inductive HandleCoordinate
  | a03 | b03 | z03 | a12 | b12 | z12 | a45 | b45 | z45
  deriving DecidableEq

/-- The ambient coordinates: nine handle traces and four polygon coordinates. -/
abbrev Coordinate := HandleCoordinate ⊕ Fin 4

variable {k : Type*} [CommRing k]

/-- The squared-trace variable of a polygon (X 6076–6081). -/
def polygon (j : Fin 4) : MvPolynomial Coordinate k := X (.inr j)

/-- The coordinate function of a handle trace. -/
def handle (v : HandleCoordinate) : MvPolynomial Coordinate k := X (.inl v)

/-- The commutator trace in the three free-pair coordinates (X 1125–1145). -/
def freeCommutator (a b ab : MvPolynomial Coordinate k) : MvPolynomial Coordinate k :=
  a ^ 2 + b ^ 2 + ab ^ 2 - a * b * ab - 2

/-- The external reading of bar `03`. -/
abbrev commutator03 : MvPolynomial Coordinate k :=
  freeCommutator (handle .a03) (handle .b03) (handle .z03)

/-- The external reading of bar `12`. -/
abbrev commutator12 : MvPolynomial Coordinate k :=
  freeCommutator (handle .a12) (handle .b12) (handle .z12)

/-- The external reading of bar `45`. -/
abbrev commutator45 : MvPolynomial Coordinate k :=
  freeCommutator (handle .a45) (handle .b45) (handle .z45)

/-- The nine handle readings in the order of X Table 2: two self circles and the external
circle of each of the bars `03`, `12`, `45`. -/
abbrev signedReading (i : Fin 9) : MvPolynomial Coordinate k :=
  ![handle .a03, handle .b03, commutator03, handle .a12, handle .b12, commutator12,
    handle .a45, handle .b45, commutator45] i

/-- The nine squared matching equations, against the polygons of X (2.3). -/
def equation (i : Fin 9) : MvPolynomial Coordinate k :=
  signedReading i ^ 2 - polygon (matchPolygon (Fin.castLE (by decide : 9 ≤ 11) i))

/-- Order of the matching rows in the selected square minor. -/
def pivotRow (i : Fin 9) : Fin 9 := ![0, 1, 3, 4, 2, 5, 8, 6, 7] i

/-- Order of the ambient coordinates in the selected square minor: the four polygons, the
three product traces, and the two generator traces of bar `45`. -/
def pivotCoordinate (i : Fin 9) : Coordinate :=
  ![.inr 0, .inr 1, .inr 2, .inr 3, .inl .z03, .inl .z12, .inl .z45, .inl .a45, .inl .b45] i

/-- The selected minor of the Jacobian of the nine matching equations. -/
def pivotJacobian : Matrix (Fin 9) (Fin 9) (MvPolynomial Coordinate k) :=
  fun i j => pderiv (pivotCoordinate j) (equation (pivotRow i))

private abbrev subtractPivot (J : Matrix (Fin 9) (Fin 9) (MvPolynomial Coordinate k))
    (i j : Fin 9) :=
  J.updateRow i (J i + (-1 : MvPolynomial Coordinate k) • J j)

private def reducedJacobian : Matrix (Fin 9) (Fin 9) (MvPolynomial Coordinate k) :=
  let J := pivotJacobian
  let J := subtractPivot J 4 0
  let J := subtractPivot J 5 1
  let J := subtractPivot J 6 3
  let J := subtractPivot J 7 2
  subtractPivot J 8 0

private theorem reducedJacobian_det :
    (reducedJacobian (k := k)).det = (pivotJacobian (k := k)).det := by
  simp (disch := decide) only [reducedJacobian, subtractPivot, Matrix.det_updateRow_add_smul_self]

private theorem pderiv_two (i : Coordinate) :
    pderiv i (2 : MvPolynomial Coordinate k) = 0 :=
  (pderiv i).map_natCast 2

private theorem reducedJacobian_upper : (reducedJacobian (k := k)).IsUpperTriangular := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [reducedJacobian, subtractPivot, Matrix.updateRow_apply,
    pivotJacobian, pivotCoordinate, pivotRow, equation, matchPolygon,
    freeCommutator, polygon, handle, pderiv_two]

/-- The value of the selected minor. -/
def pivotDet : MvPolynomial Coordinate k :=
  2 ^ 5 * handle .a45 * handle .b45 * commutator03 * commutator12 * commutator45 *
    (2 * handle .z03 - handle .a03 * handle .b03) *
    (2 * handle .z12 - handle .a12 * handle .b12) *
    (2 * handle .z45 - handle .a45 * handle .b45)

private def pivotDiagonal (i : Fin 9) : MvPolynomial Coordinate k :=
  ![-1, -1, -1, -1,
    2 * commutator03 * (2 * handle .z03 - handle .a03 * handle .b03),
    2 * commutator12 * (2 * handle .z12 - handle .a12 * handle .b12),
    2 * commutator45 * (2 * handle .z45 - handle .a45 * handle .b45),
    2 * handle .a45, 2 * handle .b45] i

private theorem reducedJacobian_diagonal (i : Fin 9) :
    reducedJacobian (k := k) i i = pivotDiagonal i := by
  fin_cases i <;> simp [reducedJacobian, subtractPivot, Matrix.updateRow_apply,
    pivotJacobian, pivotCoordinate, pivotRow, equation, matchPolygon,
    pivotDiagonal, freeCommutator, polygon, handle, pderiv_two] <;> ring

/-- The selected minor of the Jacobian of the nine matches of three free pairs. -/
theorem pivotJacobian_det : (pivotJacobian (k := k)).det = pivotDet := by
  rw [← reducedJacobian_det, Matrix.det_of_isUpperTriangular reducedJacobian_upper]
  simp only [reducedJacobian_diagonal, Fin.prod_univ_succ, Fin.prod_univ_zero, pivotDiagonal,
    Matrix.cons_val_zero, Matrix.cons_val_succ, pivotDet]
  ring

/-- The selected minor is invertible wherever its eight factors are. -/
theorem pivotJacobian_isUnit {R : Type*} [CommRing R] (f : MvPolynomial Coordinate k →+* R)
    (hf : IsUnit (f pivotDet)) : IsUnit (f.mapMatrix (pivotJacobian (k := k))) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  rwa [← RingHom.map_det, pivotJacobian_det]

/-- **Lemma X:10.1 for three free pairs**, the rank statement (X 6147–6156): the nine
matching equations of three product bars have linearly independent differentials at every
point where `2`, the traces `tr a₄₅`, `tr b₄₅`, the three external traces and the three
quantities `2 zᵢ - (product of the two generator traces)` are invertible. -/
theorem rankNine {R : Type*} [CommRing R] (f : MvPolynomial Coordinate k →+* R)
    (hf : IsUnit (f pivotDet)) :
    LinearIndependent R (fun (i : Fin 9) (v : Coordinate) =>
      f (pderiv v (equation (pivotRow i)))) := by
  let select : (Coordinate → R) →ₗ[R] (Fin 9 → R) :=
    { toFun := fun g => g ∘ pivotCoordinate
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact LinearIndependent.of_comp select
    (Matrix.linearIndependent_rows_of_isUnit (pivotJacobian_isUnit f hf))

/-- At a point over a field the hypothesis of `rankNine` is the nonvanishing of the eight
quantities, in characteristic different from two. -/
theorem isUnit_pivotDet {K : Type*} [Field K] (f : MvPolynomial Coordinate k →+* K)
    (h2 : (2 : K) ≠ 0) (ha : f (handle .a45) ≠ 0) (hb : f (handle .b45) ≠ 0)
    (h03 : f commutator03 ≠ 0) (h12 : f commutator12 ≠ 0) (h45 : f commutator45 ≠ 0)
    (d03 : f (2 * handle .z03 - handle .a03 * handle .b03) ≠ 0)
    (d12 : f (2 * handle .z12 - handle .a12 * handle .b12) ≠ 0)
    (d45 : f (2 * handle .z45 - handle .a45 * handle .b45) ≠ 0) :
    IsUnit (f pivotDet) := by
  rw [isUnit_iff_ne_zero, pivotDet]
  simp only [map_mul, map_pow, map_ofNat]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (mul_ne_zero (pow_ne_zero _ h2) ha) hb) h03) h12) h45) d03) d12) d45

end ExoticS4.Spikes.ProductBar.Jacobian
