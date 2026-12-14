module

public import ExoticS4.Paper.Handles.MatchedArcEquiv

/-!
# The signed branch of the order-zero matching equations

The prescribed determinant-one lifts in X 6113–6129 select a branch of the squared
matching equations. On the corresponding localization the four polygon equations
retain their squared coordinates and the other five matches are signed.
-/

public noncomputable section

namespace ExoticS4.Handles.MatchedArcs

open MvPolynomial

variable {k : Type} [CommRing k]

private def polygonRow (j : Fin 4) : Fin 9 := Fin.castAdd 5 j

private def branchRow (i : Fin 5) : Fin 9 := Fin.natAdd 4 i

-- In pivot order the comparisons are W with Y, u with X, v with x, M with y, L with x.
private def comparisonPolygon (i : Fin 5) : Fin 4 := ![3, 2, 0, 1, 0] i

private abbrev branchTrace (a : ActiveData k) (i : Fin 5) :=
  signedReading a (pivotRow (branchRow i))

private abbrev polygonTrace (a : ActiveData k) (i : Fin 5) :=
  signedReading a (pivotRow (polygonRow (comparisonPolygon i)))

/-- The five sums whose invertibility selects the prescribed lifts (X l.6113–6129). -/
def signSum (a : ActiveData k) (i : Fin 5) : MvPolynomial Coordinate k :=
  branchTrace a i + polygonTrace a i

/-- Adjoin the five sign tests to the ordinary tests of the affine presentation
(X l.6113–6129). -/
def signedTests (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k)) :
    Set (MvPolynomial Coordinate k) :=
  tests ∪ Set.range (signSum a)

/-- The nine equations with four squared polygon coordinates and five signed matches
(X l.6111–6129). -/
def signedEquation (a : ActiveData k) (i : Fin 9) : MvPolynomial Coordinate k :=
  Fin.addCases (fun j : Fin 4 => equation a (pivotRow (polygonRow j)))
    (fun j : Fin 5 => branchTrace a j - polygonTrace a j) i

private theorem squaredEquation_sub (a : ActiveData k) (i : Fin 5) :
    equation a (pivotRow (branchRow i)) -
        equation a (pivotRow (polygonRow (comparisonPolygon i))) =
      signSum a i * (branchTrace a i - polygonTrace a i) := by
  fin_cases i <;> simp [equation, squaredReading, signSum, branchRow, polygonRow,
    comparisonPolygon, pivotRow, matchPolygon, branchTrace, polygonTrace] <;> ring

private theorem map_equation_iff {R : Type*} [CommRing R]
    (a : ActiveData k) (f : MvPolynomial Coordinate k →+* R)
    (hunit : ∀ i, IsUnit (f (signSum a i))) :
    (∀ i, f (equation a (pivotRow i)) = 0) ↔ (∀ i, f (signedEquation a i) = 0) := by
  constructor
  · intro h i
    refine Fin.addCases (m := 4) (n := 5) (fun j => ?_) (fun j => ?_) i
    · simpa only [signedEquation, polygonRow, Fin.addCases_left] using h (polygonRow j)
    · have hj := congrArg f (squaredEquation_sub a j)
      rw [map_sub, h, h, sub_zero, map_mul] at hj
      simpa only [signedEquation, branchRow, Fin.addCases_right] using
        (hunit j).mul_left_cancel (hj.symm.trans (mul_zero _).symm)
  · intro h i
    refine Fin.addCases (m := 4) (n := 5) (fun j => ?_) (fun j => ?_) i
    · simpa only [signedEquation, polygonRow, Fin.addCases_left] using h (polygonRow j)
    · have hj := congrArg f (squaredEquation_sub a j)
      have hpolygon : f (equation a (pivotRow (polygonRow (comparisonPolygon j)))) = 0 := by
        simpa only [polygonRow, signedEquation, Fin.addCases_left] using h (polygonRow
          (comparisonPolygon j))
      have hbranch : f (branchTrace a j - polygonTrace a j) = 0 := by
        simpa only [branchRow, signedEquation, Fin.addCases_right] using h (branchRow j)
      simpa only [map_sub, hpolygon, sub_zero, map_mul, hbranch, mul_zero, branchRow] using hj

/-- The localized matching ideal on the chosen branch, in the original coordinates
(X l.6111–6129). -/
def signedIdeal (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k)) :
    Ideal (AmbientZero tests) :=
  Ideal.span (Set.range fun i => ambientZeroMap tests (signedEquation a i))

private theorem orderZero_ideal_eq_signed (a : ActiveData k)
    (tests : Set (MvPolynomial Coordinate k)) :
    Ideal.span (Set.range (eqZero a (signedTests a tests))) =
      signedIdeal a (signedTests a tests) := by
  let S := signedTests a tests
  have units (i : Fin 5) : IsUnit (ambientZeroMap S (signSum a i)) :=
    ambientZeroMap_ordinary_unit S ⟨_, Or.inl (Or.inr ⟨i, rfl⟩)⟩
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    let f := (Ideal.Quotient.mk (signedIdeal a S)).comp (ambientZeroMap S).toRingHom
    have hs : ∀ j, f (signedEquation a j) = 0 := fun j =>
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self j))
    have hu (j : Fin 5) : IsUnit (f (signSum a j)) :=
      (units j).map (Ideal.Quotient.mk (signedIdeal a S))
    have he := map_equation_iff (R := AmbientZero S ⧸ signedIdeal a S) a f hu
    exact he.mpr hs i
  · apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    let f := (Ideal.Quotient.mk (Ideal.span (Set.range (eqZero a S)))).comp
      (ambientZeroMap S).toRingHom
    have hs : ∀ j, f (equation a (pivotRow j)) = 0 := fun j =>
      ambientToOrderZero_eqZero a S j
    have hu (j : Fin 5) : IsUnit (f (signSum a j)) :=
      (units j).map (Ideal.Quotient.mk (Ideal.span (Set.range (eqZero a S))))
    have he := map_equation_iff (R := OrderZeroRing a S) a f hu
    exact he.mp hs i

/-- Inverting the five sums identifies the squared quotient with the signed quotient
by the identity on ambient coordinates and denominator inverses (X l.6113–6129). -/
def orderZeroSignedEquiv (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k)) :
    OrderZeroRing a (signedTests a tests) ≃ₐ[k]
      AmbientZero (signedTests a tests) ⧸ signedIdeal a (signedTests a tests) :=
  Ideal.quotientEquivAlgOfEq k (orderZero_ideal_eq_signed a tests)

end ExoticS4.Handles.MatchedArcs
