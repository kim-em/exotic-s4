module

public import ExoticS4.Paper.Handles.MatchedSignedBranch

/-!
# Maps of localized order-zero matching quotients

A map out of the existing order-zero ring is determined by the coordinate images.
The ordinary denominator inverses are forced by the localization equations
(X 6130–6143, 6147–6159).
-/

@[expose] public noncomputable section

namespace ExoticS4.Handles.MatchedArcs

open MvPolynomial

variable {k : Type} [CommRing k] {R : Type} [CommRing R] [Algebra k R]

private def ambientPolynomialLift (tests : Set (MvPolynomial Coordinate k))
    (f : MvPolynomial Coordinate k →ₐ[k] R) :
    MvPolynomial (OrdZeroVar tests) k →ₐ[k] R :=
  aeval (Sum.elim (fun i => f (X i)) (fun d : ordinary tests => Ring.inverse (f d.val)))

private theorem ambientPolynomialLift_rename (tests : Set (MvPolynomial Coordinate k))
    (f : MvPolynomial Coordinate k →ₐ[k] R) :
    (ambientPolynomialLift tests f).comp (rename Sum.inl) = f := by
  ext c : 1
  simp [ambientPolynomialLift]

/-- Extend the coordinate evaluation by the inverses of its ordinary denominators
(X l.6130–6143). -/
@[no_expose] def ambientZeroLift (tests : Set (MvPolynomial Coordinate k))
    (f : MvPolynomial Coordinate k →ₐ[k] R) (hf : ∀ d : ordinary tests, IsUnit (f d.val)) :
    AmbientZero tests →ₐ[k] R :=
  Ideal.Quotient.liftₐ _ (ambientPolynomialLift tests f) fun p hp => by
    have h : Ideal.span (ordZeroLocRelations tests) ≤
        RingHom.ker (ambientPolynomialLift tests f).toRingHom := by
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨d, rfl⟩
      have hm := AlgHom.congr_fun (ambientPolynomialLift_rename tests f) d.val
      simp only [AlgHom.comp_apply] at hm
      have hinv : ambientPolynomialLift tests f (X (.inr d)) = Ring.inverse (f d.val) := by
        rw [ambientPolynomialLift, aeval_X]
        rfl
      have hrel : ambientPolynomialLift tests f
          (rename Sum.inl d.val * X (.inr d) - 1) = 0 := by
        rw [map_sub, map_mul, map_one, hm, hinv]
        exact sub_eq_zero.mpr (Ring.mul_inverse_cancel _ (hf d))
      exact hrel
    exact h hp

/-- The extension agrees with the coordinate evaluation (X l.6130–6143). -/
@[simp] theorem ambientZeroLift_map (tests : Set (MvPolynomial Coordinate k))
    (f : MvPolynomial Coordinate k →ₐ[k] R) (hf : ∀ d : ordinary tests, IsUnit (f d.val))
    (p : MvPolynomial Coordinate k) :
    ambientZeroLift tests f hf (ambientZeroMap tests p) = f p := by
  change ambientPolynomialLift tests f (rename Sum.inl p) = f p
  exact AlgHom.congr_fun (ambientPolynomialLift_rename tests f) p

/-- The polynomial map into the existing order-zero quotient (X l.6147–6159). -/
def orderZeroMap (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k)) :
    MvPolynomial Coordinate k →ₐ[k] OrderZeroRing a tests :=
  (ambientToOrderZero a tests).comp (ambientZeroMap tests)

/-- Coordinate evaluations killing the nine matches induce maps from the existing
order-zero ring (X l.6147–6159). -/
@[no_expose] def orderZeroLift (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    (f : MvPolynomial Coordinate k →ₐ[k] R) (hf : ∀ d : ordinary tests, IsUnit (f d.val))
    (he : ∀ i, f (equation a i) = 0) : OrderZeroRing a tests →ₐ[k] R :=
  Ideal.Quotient.liftₐ _ (ambientZeroLift tests f hf) fun p hp => by
    have h : Ideal.span (Set.range (eqZero a tests)) ≤
        RingHom.ker (ambientZeroLift tests f hf).toRingHom := by
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      change ambientZeroLift tests f hf (ambientZeroMap tests (equation a (pivotRow i))) = 0
      rw [ambientZeroLift_map, he]
    exact h hp

/-- The induced map agrees with the polynomial evaluation (X l.6147–6159). -/
@[simp] theorem orderZeroLift_map (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    (f : MvPolynomial Coordinate k →ₐ[k] R) (hf : ∀ d : ordinary tests, IsUnit (f d.val))
    (he : ∀ i, f (equation a i) = 0) (p : MvPolynomial Coordinate k) :
    orderZeroLift a tests f hf he (orderZeroMap a tests p) = f p := by
  change ambientZeroLift tests f hf (ambientZeroMap tests p) = f p
  exact ambientZeroLift_map tests f hf p

/-- Inverting the ordinary tests makes them units in the order-zero quotient
(X l.6130–6143). -/
theorem orderZeroMap_isUnit (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    (d : ordinary tests) : IsUnit (orderZeroMap a tests d.val) :=
  (ambientZeroMap_ordinary_unit tests d).map (ambientToOrderZero a tests)

/-- Two algebra maps from the order-zero ring agree if they agree on the affine
coordinates (X l.6130–6143). -/
theorem orderZeroHom_ext (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    (f g : OrderZeroRing a tests →ₐ[k] R)
    (h : ∀ c, f (orderZeroMap a tests (X c)) = g (orderZeroMap a tests (X c))) : f = g := by
  have hpoly : f.comp (orderZeroMap a tests) = g.comp (orderZeroMap a tests) := by
    ext c : 1
    exact h c
  apply Ideal.Quotient.algHom_ext
  apply Ideal.Quotient.algHom_ext
  ext c : 1
  rcases c with c | d
  · simpa only [orderZeroMap, ambientZeroMap, ambientToOrderZero, AlgHom.comp_apply,
      rename_X] using h c
  · change f (ambientToOrderZero a tests (ambientZeroInv tests d)) =
      g (ambientToOrderZero a tests (ambientZeroInv tests d))
    have hd := AlgHom.congr_fun hpoly d.val
    change f (orderZeroMap a tests d.val) = g (orderZeroMap a tests d.val) at hd
    have hi (u : OrderZeroRing a tests →ₐ[k] R) :
        u (orderZeroMap a tests d.val) * u (ambientToOrderZero a tests (ambientZeroInv tests d)) =
          1 := by
      rw [← map_mul u, orderZeroMap, AlgHom.comp_apply, ← map_mul,
        ambientZeroMap_mul_inv, map_one, map_one]
    exact ((orderZeroMap_isUnit a tests d).map f).mul_left_cancel
      ((hi f).trans (by rw [hd, hi g]))

end ExoticS4.Handles.MatchedArcs
