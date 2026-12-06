module

public import ExoticS4.Paper.Characters.PeripheralSpecialization
import TauCeti.RingTheory.FiniteType.PointSeparation

/-!
# Simultaneous torsion word traces on two fixed knots

Specialize the four peripheral coordinates to the ground field in the prescribed open.
Its second pair serves temporarily as constant parameters in the open on the first knot.
The first torsion point found in that open then supplies constants for the second
specialization. The two word orders can be chosen distinct.
-/

@[expose] public section

namespace ExoticS4.Characters.DoubleTwist

local notation "SL₂" => Matrix.SpecialLinearGroup (Fin 2)

namespace PeripheralRepresentation

variable {K : Type*} [Field K] {n m : ℤ}

/-- The word has eigenvalues of order `p` and its `p`-th power is the identity. -/
def HasPeriodicWord (x : PeripheralRepresentation K n m) (p : ℕ) : Prop :=
  ∃ ζ : K, IsPrimitiveRoot ζ p ∧ SL2.tr (w x.u x.v) = ζ + ζ⁻¹ ∧ w x.u x.v ^ p = 1

/-- The knot word itself has the prime order of its eigenvalue. -/
theorem HasPeriodicWord.orderOf_eq {x : PeripheralRepresentation K n m} {p : ℕ} (hp : p.Prime)
    (hx : x.HasPeriodicWord p) : orderOf (w x.u x.v) = p := by
  obtain ⟨ζ, hζ, hw, hpow⟩ := hx
  rcases (Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one hpow) with h | h
  · rw [orderOf_eq_one_iff.mp h, SL2.tr_one] at hw
    have hnz := two_add_add_inv_ne_four (hζ.ne_zero hp.ne_zero) (hζ.ne_one hp.one_lt)
    exact (hnz (by linear_combination -hw)).elim
  · exact h

private theorem swapped_word_pow_eq_one (u v : SL₂ K) {a : ℕ} (h : w u v ^ a = 1) :
    w v u ^ a = 1 := by
  let c := (v * u⁻¹) ^ 2
  have hw : w v u = c⁻¹ * (w u v)⁻¹ * c := by
    simp only [c, w, pow_two]
    group
  calc
    w v u ^ a = c⁻¹ * ((w u v)⁻¹) ^ a * c := by
      rw [hw]
      simpa only [inv_inv] using (conj_pow (a := c⁻¹) (b := (w u v)⁻¹) (i := a))
    _ = 1 := by rw [inv_pow, h]; simp

/-- At congruent twist exponents, the same periodic matrices give the same peripheral
point. This preserves the longitude quotient for the chosen power as well as the relator. -/
theorem HasPeriodicWord.exists_congruent_twist {x : PeripheralRepresentation K n m}
    {a : ℕ} (hx : x.HasPeriodicWord a) {n' : ℤ} (he : n' ≡ n [ZMOD a]) :
    ∃ y : PeripheralRepresentation K n' m, y.u = x.u ∧ y.v = x.v ∧ y.h = x.h ∧
      y.point = x.point ∧ y.HasPeriodicWord a := by
  obtain ⟨ζ, hζ, ht, hpow⟩ := hx
  have hu := SL2.zpow_eq_zpow_of_modEq hpow he
  have hv := SL2.zpow_eq_zpow_of_modEq (swapped_word_pow_eq_one x.u x.v hpow) he
  let y : PeripheralRepresentation K n' m :=
    ⟨x.u, x.v, x.h, x.equalTrace, by rw [hu]; exact x.relator,
      x.irreducible, by rw [hu, hv]; exact x.quotient, x.nonzero⟩
  exact ⟨y, rfl, rfl, rfl, rfl, ⟨ζ, hζ, ht, hpow⟩⟩

end PeripheralRepresentation

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- Scalar extension commutes with a four-coordinate peripheral polynomial test. -/
theorem eval_four_map {k : Type*} [CommRing k]
    {A B : Type*} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    (φ : A →ₐ[k] B) (a b c d : A) (P : MvPolynomial (Fin 4) k) :
    φ (MvPolynomial.aeval ![a, b, c, d] P) = MvPolynomial.aeval ![φ a, φ b, φ c, φ d] P := by
  rw [MvPolynomial.comp_aeval_apply]
  have e : (fun i ↦ φ (![a, b, c, d] i)) = ![φ a, φ b, φ c, φ d] := by
    funext i
    fin_cases i <;> rfl
  rw [e]

private theorem temporary_point [IsAlgClosed k] (x y : K × K) (P : MvPolynomial (Fin 4) k)
    (hP : MvPolynomial.aeval ![x.1, y.1, x.2, y.2] P ≠ 0) :
    ∃ z : k × k,
      MvPolynomial.aeval ![x.1, algebraMap k K z.1, x.2, algebraMap k K z.2] P ≠ 0 ∧
      ∀ a : k × k, MvPolynomial.aeval ![a.1, z.1, a.2, z.2] P ≠ 0 →
        MvPolynomial.aeval ![algebraMap k K a.1, y.1, algebraMap k K a.2, y.2] P ≠ 0 := by
  let t : Fin 4 → K := ![x.1, y.1, x.2, y.2]
  let A := Algebra.adjoin k (Set.range t)
  have : Algebra.FiniteType k A := Algebra.FiniteType.adjoin_of_finite (Set.finite_range _)
  let b (i : Fin 4) : A := ⟨t i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  have H : MvPolynomial.aeval ![b 0, b 1, b 2, b 3] P ≠ 0 := by
    intro e
    have eq := congrArg A.val e
    rw [eval_four_map, map_zero] at eq
    exact hP eq
  obtain ⟨φ, hφ⟩ := TauCeti.exists_algHom_apply_ne_zero_of_ne_zero (k := k) (K := k) H
  rw [eval_four_map] at hφ
  have transfer (a b c d : A) (h : MvPolynomial.aeval ![φ a, φ b, φ c, φ d] P ≠ 0) :
      MvPolynomial.aeval ![A.val a, A.val b, A.val c, A.val d] P ≠ 0 := by
    rw [← eval_four_map] at h ⊢
    apply (map_ne_zero_iff A.val Subtype.val_injective).mpr
    exact fun e ↦ h (by rw [e, map_zero])
  refine ⟨(φ (b 1), φ (b 3)), ?_, fun a ha ↦ ?_⟩
  · exact transfer (b 0) (algebraMap k A (φ (b 1))) (b 2) (algebraMap k A (φ (b 3)))
      (by simpa using hφ)
  · exact transfer (algebraMap k A a.1) (b 1) (algebraMap k A a.2) (b 3)
      (by simpa using ha)

open MvPolynomial

private noncomputable def testAt (left : Bool) (x : k × k) (P : MvPolynomial (Fin 4) k) :
    MvPolynomial (Fin 4) k :=
  aeval (if left then ![X 2, C x.1, X 3, C x.2] else ![C x.1, X 2, C x.2, X 3]) P

private theorem eval_testAt (left : Bool) (x : k × k) (P : MvPolynomial (Fin 4) k)
    (v : Fin 4 → K) :
    aeval v (testAt left x P) = aeval (if left then
      ![v 2, algebraMap k K x.1, v 3, algebraMap k K x.2] else
      ![algebraMap k K x.1, v 2, algebraMap k K x.2, v 3]) P := by
  cases left <;> simp [testAt, eval_four_map]

private theorem specialize_one [CharZero k] [IsAlgClosed k] {n m : ℤ}
    (x : PeripheralRepresentation K n m) (hs : Transcendental k (SL2.tr (w x.u x.v)))
    (P : MvPolynomial (Fin 4) k) (hP : aeval (auxiliaryCoordinates x.u x.v x.h) P ≠ 0)
    (N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ max 2 N < p ∧ ∃ a : PeripheralRepresentation k n m,
      a.HasPeriodicWord p ∧ aeval (auxiliaryCoordinates a.u a.v a.h) P ≠ 0 := by
  classical
  obtain ⟨p, hp, hN, ζ, hζ, u, v, h, he, hr, hi, hq, hnz, hw, hw', ht⟩ :=
    exists_torsion_peripheral_representation x.u x.v x.h x.equalTrace x.relator x.irreducible
      hs x.quotient x.nonzero {P} (by simpa using hP) N
  exact ⟨p, hp, hN, ⟨u, v, h, he, hr, hi, hq, hnz⟩, ⟨ζ, hζ, hw, hw'⟩,
    ht _ (Finset.mem_singleton_self _)⟩

/-- **Joint auxiliary points for two fixed knots** (Proposition 3.3). If two representations
have transcendental word traces and jointly satisfy a polynomial open condition on
`(c, C, h, H')`, then two ground-field representations of the same knots satisfy it with both
words periodic, of distinct arbitrarily large prime orders. -/
theorem exists_joint_periodic_representations [CharZero k] [IsAlgClosed k]
    {n m n' m' : ℤ} (x : PeripheralRepresentation K n m) (y : PeripheralRepresentation K n' m')
    (hx : Transcendental k (SL2.tr (w x.u x.v))) (hy : Transcendental k (SL2.tr (w y.u y.v)))
    (P : MvPolynomial (Fin 4) k) (hP : aeval ![x.point.1, y.point.1, x.point.2, y.point.2] P ≠ 0)
    (N : ℕ) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ max 2 N < p ∧ p < q ∧
      ∃ (a : PeripheralRepresentation k n m) (b : PeripheralRepresentation k n' m'),
        a.HasPeriodicWord p ∧ b.HasPeriodicWord q ∧
        aeval ![a.point.1, b.point.1, a.point.2, b.point.2] P ≠ 0 := by
  obtain ⟨z, hxP, hyP⟩ := temporary_point x.point y.point P hP
  obtain ⟨p, hp, hN, a, ha, haP⟩ := specialize_one x hx (testAt true z P) (by
    rw [eval_testAt]; exact hxP) N
  rw [eval_testAt] at haP
  obtain ⟨q, hq, hpq, b, hb, hbP⟩ := specialize_one y hy (testAt false a.point P) (by
    rw [eval_testAt]; exact hyP a.point haP) p
  rw [eval_testAt] at hbP
  exact ⟨p, q, hp, hq, hN, by omega, a, b, ha, hb, hbP⟩

end ExoticS4.Characters.DoubleTwist
