import ExoticS4.Paper.Characters.Descent
import ExoticS4.Paper.Characters.PeriodicReduction

/-!
# Preserving degree 36 at a common good reduction

The descended open condition on the quartic is defined by a polynomial over the
integers. Include this polynomial among the tests at the two periodic points and choose
the residue characteristic larger than six.
-/

namespace ExoticS4.Characters.DoubleTwist

/-- A common closed point where the two matrices and longitude parameters reduce, the
two word periods survive, the chosen integral peripheral tests stay nonzero, and the
matching Jacobian has degree 36 over every extension of the residue field. -/
def HasCommonDegree36Reduction {K : Type} [Field K] {n m n' m' : ℤ}
    (x : PeripheralRepresentation K n m) (x' : PeripheralRepresentation K n' m')
    (r s : ℕ) (T : Finset (MvPolynomial (Fin 4) ℤ)) (B : ℕ) : Prop :=
  ∃ (A : Subalgebra ℤ K) (_ : Algebra.FiniteType ℤ A) (I : Ideal A) (_hI : I.IsMaximal),
    letI := Ideal.Quotient.field I
    Finite (A ⧸ I) ∧ max (max 6 B) (max r s) < ringChar (A ⧸ I) ∧
      ∃ (y : PeripheralRepresentation (A ⧸ I) n m) (y' : PeripheralRepresentation (A ⧸ I) n' m'),
        IsPeripheralReduction A (Ideal.Quotient.mk I) x y ∧
        IsPeripheralReduction A (Ideal.Quotient.mk I) x' y' ∧
        y.HasPeriodicWord r ∧ y'.HasPeriodicWord s ∧
        (∀ P ∈ T, MvPolynomial.aeval ![y.point.1, y'.point.1, y.h, y'.h] P ≠ 0) ∧
        ∀ (L : Type) [Field L] [Algebra (A ⧸ I) L],
          HasDegree36Jacobian (y.map (algebraMap (A ⧸ I) L)).point
            (y'.map (algebraMap (A ⧸ I) L)).point

/-- A single integral certificate for the degree-36 locus works simultaneously with the
good-reduction conditions. If the two periodic points pass the certificate, their reductions
at a common finite-field point still have degree 36 for every meridian eigenvalue choice
over every field extension of the residue field, including its algebraic closure.
Additional integral tests and a lower bound on the residue characteristic may be prescribed. -/
theorem exists_degree36_reduction_test :
    ∃ R : MvPolynomial (Fin 4) ℤ, R ≠ 0 ∧
      ∀ {K : Type} [Field K] [CharZero K] {n m : Fin 2 → ℤ}
        (x : ∀ i, PeripheralRepresentation K (n i) (m i))
        (r : Fin 2 → ℕ) (_ : ∀ i, 2 < r i) (_ : ∀ i, (x i).HasPeriodicWord (r i))
        (T : Finset (MvPolynomial (Fin 4) ℤ))
        (_ : ∀ P ∈ T, MvPolynomial.aeval ![(x 0).point.1, (x 1).point.1, (x 0).h, (x 1).h] P ≠ 0)
        (_ : MvPolynomial.aeval ![(x 0).point.1, (x 1).point.1, (x 0).h, (x 1).h] R ≠ 0) (B : ℕ),
        HasCommonDegree36Reduction (x 0) (x 1) (r 0) (r 1) T B := by
  classical
  obtain ⟨R, hR, hopen⟩ := Descent.exists_open_j_degree_descended
  refine ⟨R, hR, ?_⟩
  intro K _ _ n m x r hr hx T hT hRx B
  obtain ⟨A, hA, I, hI, hf, hbound, y, hred, hper, ht⟩ :=
    exists_common_periodic_reduction x r hr hx (insert R T)
      (by
        intro P hP
        rcases Finset.mem_insert.mp hP with rfl | hP
        · exact hRx
        · exact hT _ hP)
      (max 6 B)
  let F := A ⧸ I
  let := Ideal.Quotient.field I
  refine ⟨A, hA, I, hI, hf, hbound, y 0, y 1, hred 0, hred 1, hper 0, hper 1,
    fun P hP ↦ ht P (Finset.mem_insert_of_mem hP), ?_⟩
  have h6 : (6 : F) ≠ 0 := by
    change (↑(6 : ℕ) : F) ≠ 0
    exact fun e ↦ (by change 6 < ringChar (A ⧸ I); omega : 6 < ringChar F).not_ge
      (Nat.le_of_dvd (by decide) ((ringChar.spec F 6).mp e))
  intro L _ _ q Q hq hQ he he'
  let φ := IsScalarTower.toAlgHom ℤ F L
  have h6L : (6 : L) ≠ 0 := by simpa only [map_ofNat] using (map_ne_zero φ).mpr h6
  have htest := (map_ne_zero φ).mpr (ht R (Finset.mem_insert_self R T))
  rw [eval_four_map] at htest
  simp only [PeripheralRepresentation.map_point] at he he' ⊢
  obtain ⟨⟨_, hq1, _, hQ1, _, _⟩, hd, hj⟩ := hopen L h6L _ _ _ _ q Q hq hQ he he' htest
  exact ⟨⟨hq1, hQ1⟩, hd, hj⟩

/-- **Periodic prime knots with common good reduction** (Proposition 3.3).
Choose two prime twists and two larger prime word orders in a prescribed integral
peripheral open. The same representations have degree 36 over the ground field and,
after common reduction, geometrically over a finite residue field. The residue prime
exceeds both word orders and an independently prescribed bound. -/
theorem exists_periodic_prime_knots_with_degree36_reduction (k : Type) [Field k]
    [IsAlgClosed k] [CharZero k] (N B L : ℕ) (twist power : ℕ → ℤ)
    (T : Finset (MvPolynomial (Fin 4) ℤ)) (hT : ∀ P ∈ T, P ≠ 0)
    (htwist : ∀ p : ℕ, twist p = 2 * p ∨ twist p = -(2 * p))
    (hpower : ∀ p : ℕ, p.Prime → 5 ≤ p → power p ≠ 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N ≤ p ∧ 5 ≤ p ∧ p < q ∧
      ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ max q B < r ∧ r < s ∧
        ∃ (a : PeripheralRepresentation k (twist p) (power p))
          (b : PeripheralRepresentation k (twist q) (power q)),
          a.HasPeriodicWord r ∧ b.HasPeriodicWord s ∧ HasDegree36Jacobian a.point b.point ∧
          (∀ P ∈ T, MvPolynomial.aeval ![a.point.1, b.point.1, a.h, b.h] P ≠ 0) ∧
          HasCommonDegree36Reduction a b r s T L := by
  classical
  obtain ⟨R, hR, hred⟩ := exists_degree36_reduction_test
  let ι := MvPolynomial.map (σ := Fin 4) (algebraMap ℤ k)
  let S := (insert R T).image ι
  have hS (Q) (hQ : Q ∈ S) : Q ≠ 0 := by
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hQ
    apply (map_ne_zero_iff ι (MvPolynomial.map_injective _ Int.cast_injective)).mpr
    rcases Finset.mem_insert.mp hP with rfl | hP
    · exact hR
    · exact hT _ hP
  obtain ⟨p, q, hp, hq, hN, hp5, hpq, r, s, hr, hs, hB, hrs, a, b, ha, hb, hj, htests⟩ :=
    exists_periodic_prime_knots_in_open_with_j_degree k N B twist power S hS htwist hpower
  have ht (P) (hP : P ∈ insert R T) :
      MvPolynomial.aeval ![a.point.1, b.point.1, a.h, b.h] P ≠ 0 := by
    have h := htests (ι P) (Finset.mem_image_of_mem ι hP)
    simpa only [ι, PeripheralRepresentation.point, MvPolynomial.aeval_def, MvPolynomial.eval₂_map,
      ← IsScalarTower.algebraMap_eq ℤ k k] using h
  have ht' (P) (hP : P ∈ T) := ht P (Finset.mem_insert_of_mem hP)
  refine ⟨p, q, hp, hq, hN, hp5, hpq, r, s, hr, hs, hB, hrs, a, b, ha, hb, hj, ht', ?_⟩
  let x : ∀ i : Fin 2, PeripheralRepresentation k (![twist p, twist q] i) (![power p, power q] i) :=
    Fin.cons a (Fin.cons b (fun i ↦ Fin.elim0 i))
  have hper (i : Fin 2) : (x i).HasPeriodicWord (![r, s] i) := by
    fin_cases i
    · exact ha
    · exact hb
  have htwo (i : Fin 2) : 2 < ![r, s] i := by
    fin_cases i
    · change 2 < r
      omega
    · change 2 < s
      omega
  exact hred x ![r, s] htwo hper T ht' (ht R (Finset.mem_insert_self R T)) L

end ExoticS4.Characters.DoubleTwist
