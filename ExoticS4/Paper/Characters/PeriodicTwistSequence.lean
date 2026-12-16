import ExoticS4.Paper.Characters.PeriodicDegreeReduction
import ExoticS4.Paper.Characters.PrimePairFamily

/-!
# Interleaved prime twists through the common good reduction

In Proposition 3.3 the residue characteristic is fixed before the new twists are chosen.
Dirichlet's theorem supplies the two twist sequences with the required growing prime powers.
Congruence modulo the original word orders keeps both meridian matrices and the peripheral
coordinates fixed, over the ground field and over the same residue field.
-/

namespace ExoticS4.Characters.DoubleTwist

/-- The two original meridian matrices and the peripheral point still represent the new twist
`t` with the same longitude exponent and word period, on both sides of the given specialization. -/
def IsCommonRetwist {K F : Type*} [Field K] [Field F] {n m : ℤ}
    (A : Subalgebra ℤ K) (φ : A →+* F) (x : PeripheralRepresentation K n m)
    (y : PeripheralRepresentation F n m) (r : ℕ) (t : ℤ) : Prop :=
  ∃ (X : PeripheralRepresentation K t m) (Y : PeripheralRepresentation F t m),
    X.u = x.u ∧ X.v = x.v ∧ X.point = x.point ∧ X.HasPeriodicWord r ∧
    Y.u = y.u ∧ Y.v = y.v ∧ Y.point = y.point ∧ Y.HasPeriodicWord r ∧
    IsPeripheralReduction A φ X Y

/-- A congruence of twist exponents preserves the specialization of the two matrices and
longitude parameter using the same elements of the integral model. -/
theorem IsPeripheralReduction.congruent_twist {K F : Type*} [Field K] [Field F] {n m : ℤ}
    {A : Subalgebra ℤ K} {φ : A →+* F} {x : PeripheralRepresentation K n m}
    {y : PeripheralRepresentation F n m} (h : IsPeripheralReduction A φ x y)
    {r : ℕ} (hx : x.HasPeriodicWord r) (hy : y.HasPeriodicWord r) {t : ℤ}
    (ht : t ≡ n [ZMOD r]) : IsCommonRetwist A φ x y r t := by
  obtain ⟨X, hXu, hXv, hXh, hXp, hXr⟩ := hx.exists_congruent_twist ht
  obtain ⟨Y, hYu, hYv, hYh, hYp, hYr⟩ := hy.exists_congruent_twist ht
  obtain ⟨U, V, H, hu, hv, hh, hu', hv', hh'⟩ := h
  exact ⟨X, Y, hXu, hXv, hXp, hXr, hYu, hYv, hYp, hYr,
    U, V, H, hu.trans hXu.symm, hv.trans hXv.symm, hh.trans hXh.symm,
    hu'.trans hYu.symm, hv'.trans hYv.symm, hh'.trans hYh.symm⟩

/-- A common closed point of residue characteristic `ℓ` with a prime sequence through both
periodic auxiliary points. The signs `e, f` and the longitude exponents `m, m'` stay fixed.
At each index the new twists retain the original matrices, peripheral coordinates, word
periods, and common specialization. The minimum of the two `ℓ`-adic valuations tends to
infinity. -/
def HasPeriodicTwistSequence {K : Type} [Field K] {n m n' m' : ℤ}
    (x : PeripheralRepresentation K n m) (x' : PeripheralRepresentation K n' m')
    (p q r s : ℕ) (e f : ℤ) (T : Finset (MvPolynomial (Fin 4) ℤ)) (B : ℕ) : Prop :=
  ∃ (A : Subalgebra ℤ K) (_ : Algebra.FiniteType ℤ A) (I : Ideal A) (_hI : I.IsMaximal),
    letI := Ideal.Quotient.field I
    let ℓ := ringChar (A ⧸ I)
    Finite (A ⧸ I) ∧ max (max 6 B) (max r s) < ℓ ∧
      ∃ (y : PeripheralRepresentation (A ⧸ I) n m) (y' : PeripheralRepresentation (A ⧸ I) n' m'),
        IsPeripheralReduction A (Ideal.Quotient.mk I) x y ∧
        IsPeripheralReduction A (Ideal.Quotient.mk I) x' y' ∧
        y.HasPeriodicWord r ∧ y'.HasPeriodicWord s ∧
        (∀ P ∈ T, MvPolynomial.aeval ![y.point.1, y'.point.1, y.h, y'.h] P ≠ 0) ∧
        (∀ (L : Type) [Field L] [Algebra (A ⧸ I) L],
          HasDegree36Jacobian (y.map (algebraMap (A ⧸ I) L)).point
            (y'.map (algebraMap (A ⧸ I) L)).point) ∧
        ∃ S : PrimePairFamily ℓ r s p q,
          (∀ i, IsCommonRetwist A (Ideal.Quotient.mk I) x y r (e * (2 * (S.left i : ℤ))) ∧
            IsCommonRetwist A (Ideal.Quotient.mk I) x' y' s (f * (2 * (S.right i : ℤ)))) ∧
          Filter.Tendsto (fun i ↦ min (multiplicity ℓ ((S.left i - 1) / 2))
            (multiplicity ℓ ((S.right i - 1) / 2))) Filter.atTop Filter.atTop

/-- **Proposition 3.3, the sequence after the choice of place.** For reference primes
`p < q < r < s`, with `r,s` the auxiliary word periods, a common good reduction supplies the
two interleaved prime sequences. Each pair of signed exponents is congruent to its reference
pair and the two `ℓ`-parts grow at that same place. -/
theorem HasCommonDegree36Reduction.exists_periodic_twist_sequence {K : Type} [Field K]
    {e f m m' : ℤ} {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hpq : p < q) (hqr : q < r) (hrs : r < s)
    {x : PeripheralRepresentation K (e * (2 * (p : ℤ))) m}
    {x' : PeripheralRepresentation K (f * (2 * (q : ℤ))) m'}
    (hx : x.HasPeriodicWord r) (hx' : x'.HasPeriodicWord s)
    {T : Finset (MvPolynomial (Fin 4) ℤ)} {B : ℕ} (h : HasCommonDegree36Reduction x x' r s T B) :
    HasPeriodicTwistSequence x x' p q r s e f T B := by
  obtain ⟨A, hA, I, hI, hfin, hbound, y, y', hy, hy', hyr, hys, hT, hj⟩ := h
  let := Ideal.Quotient.field I
  let ℓ := ringChar (A ⧸ I)
  have hl : max (max 6 B) (max r s) < ℓ := hbound
  have : CharP (A ⧸ I) ℓ := ringChar.charP (A ⧸ I)
  have hℓ : ℓ.Prime := CharP.char_prime_of_ne_zero (A ⧸ I) (by omega : ℓ ≠ 0)
  have hℓr : ¬ ℓ ∣ r := fun hd ↦ (by omega : r < ℓ).not_ge (Nat.le_of_dvd hr.pos hd)
  have hℓs : ¬ ℓ ∣ s := fun hd ↦ (by omega : s < ℓ).not_ge (Nat.le_of_dvd hs.pos hd)
  have hpr : p.Coprime r := (Nat.coprime_primes hp hr).mpr (by omega)
  have hqs : q.Coprime s := (Nat.coprime_primes hq hs).mpr (by omega)
  let S : PrimePairFamily ℓ r s p q := PrimePairFamily.ofUnboundedPairs fun i N ↦ by
    obtain ⟨a, hNa, ha, hap, hla⟩ := exists_prime_congruent hr.ne_zero hℓ hℓr hpr i N
    obtain ⟨b, hab, hb, hbq, hlb⟩ := exists_prime_congruent hs.ne_zero hℓ hℓs hqs i a
    exact ⟨a, b, hNa, hab, ha, hb, hap, hbq, hla, hlb⟩
  exact ⟨A, hA, I, hI, hfin, hbound, y, y', hy, hy', hyr, hys, hT, hj, S,
    fun i ↦ ⟨hy.congruent_twist hx hyr (two_mul_modEq (S.period_left i) e),
      hy'.congruent_twist hx' hys (two_mul_modEq (S.period_right i) f)⟩,
    S.tendsto_min_twist_valuation hℓ (hℓ.odd_of_ne_two (by omega))⟩

/-- **Periodic prime-twist sequences in a prescribed open.** Choose the two reference
knots, their word periods, and a common good reduction with independent lower bounds.
The interleaved twists use the sign and longitude power of their respective reference
knot at every index. Both auxiliary peripheral points persist in characteristic zero and
at that same finite residue field. -/
theorem exists_periodic_prime_twist_sequence (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
    (N B L : ℕ) (sign power : ℕ → ℤ) (hsign : ∀ p, sign p = 1 ∨ sign p = -1)
    (hpower : ∀ p : ℕ, p.Prime → 5 ≤ p → power p ≠ 0)
    (T : Finset (MvPolynomial (Fin 4) ℤ)) (hT : ∀ P ∈ T, P ≠ 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N ≤ p ∧ 5 ≤ p ∧ p < q ∧
      ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ max q B < r ∧ r < s ∧
        ∃ (x : PeripheralRepresentation k (sign p * (2 * (p : ℤ))) (power p))
          (x' : PeripheralRepresentation k (sign q * (2 * (q : ℤ))) (power q)),
          x.HasPeriodicWord r ∧ x'.HasPeriodicWord s ∧ HasDegree36Jacobian x.point x'.point ∧
          (∀ P ∈ T, MvPolynomial.aeval ![x.point.1, x'.point.1, x.h, x'.h] P ≠ 0) ∧
          HasPeriodicTwistSequence x x' p q r s (sign p) (sign q) T L := by
  let twist (p : ℕ) := sign p * (2 * (p : ℤ))
  have htwist (p : ℕ) : twist p = 2 * p ∨ twist p = -(2 * p) := by
    rcases hsign p with he | he <;> simp [twist, he]
  obtain ⟨p, q, hp, hq, hN, hp5, hpq, r, s, hr, hs, hqr, hrs, x, x', hx, hx', hj, ht, hred⟩ :=
    exists_periodic_prime_knots_with_degree36_reduction k N B L twist power T hT htwist hpower
  exact ⟨p, q, hp, hq, hN, hp5, hpq, r, s, hr, hs, hqr, hrs, x, x', hx, hx', hj, ht,
    hred.exists_periodic_twist_sequence hp hq hr hs hpq (by omega) hrs hx hx'⟩

end ExoticS4.Characters.DoubleTwist
