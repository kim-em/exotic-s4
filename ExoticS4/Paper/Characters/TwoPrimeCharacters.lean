module

public import ExoticS4.Paper.Characters.VaryingPrimes
public import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Joint open conditions on two double-twist curves

Given a nonzero polynomial in `(c,C,h,H')`, first specialize the second pair to
constants while keeping a nonzero polynomial in the first pair. After choosing
the first knot, the specialized polynomial in the second pair is still nonzero.
The one-prime density theorem then supplies a larger prime. The two pairs of
representations live over a common algebraically closed characteristic-zero field.
-/

@[expose] public section

open Polynomial

namespace ExoticS4.Characters.DoubleTwist

variable {k : Type*} [Field k]

private noncomputable def firstPairPolynomial (c h : k) (P : MvPolynomial (Fin 4) k) : k[X][X] :=
  MvPolynomial.aeval ![C X, C (C c), X, C (C h)] P

private theorem eval_firstPair {K : Type*} [Field K] [Algebra k K] (c h : k)
    (P : MvPolynomial (Fin 4) k) (x y : K) :
    (firstPairPolynomial c h P).aevalAeval x y =
      MvPolynomial.aeval ![x, algebraMap k K c, y, algebraMap k K h] P := by
  have e : (aevalAeval x y).comp
      (MvPolynomial.aeval (![C X, C (C c), X, C (C h)] : Fin 4 → k[X][X])) =
      MvPolynomial.aeval ![x, algebraMap k K c, y, algebraMap k K h] := by
    ext i
    fin_cases i <;> simp
  exact DFunLike.congr_fun e P

private noncomputable def secondPairPolynomial {A : Type*} [Field A] [Algebra k A]
    (c h : A) (P : MvPolynomial (Fin 4) k) : A[X][X] :=
  MvPolynomial.aeval ![C (C c), C X, C (C h), X] P

private theorem eval_secondPair {A K : Type*} [Field A] [Field K] [Algebra k A] [Algebra k K]
    [Algebra A K] [IsScalarTower k A K] (c h : A) (P : MvPolynomial (Fin 4) k) (x y : K) :
    (secondPairPolynomial c h P).aevalAeval x y =
      MvPolynomial.aeval ![algebraMap A K c, x, algebraMap A K h, y] P := by
  have e : ((aevalAeval x y : A[X][X] →ₐ[A] K).restrictScalars k).comp
      (MvPolynomial.aeval (![C (C c), C X, C (C h), X] : Fin 4 → A[X][X])) =
      MvPolynomial.aeval ![algebraMap A K c, x, algebraMap A K h, y] := by
    ext i
    fin_cases i <;> simp
  exact DFunLike.congr_fun e P

/-- Extending scalars preserves every condition on a peripheral point. -/
theorem IsPeripheralPoint.map {A K : Type*} [Field A] [Field K] (φ : A →+* K)
    {n m : ℤ} {z : A × A} (hz : IsPeripheralPoint n m z) :
    IsPeripheralPoint n m (φ z.1, φ z.2) := by
  obtain ⟨u, v, hu, hv, hrel, hirr, hH, hnz⟩ := hz
  let F := Matrix.SpecialLinearGroup.map (n := Fin 2) φ
  have htr (g : Matrix.SpecialLinearGroup (Fin 2) A) : SL2.tr (F g) = φ (SL2.tr g) := by
    simp [F, SL2.tr, Matrix.trace_fin_two, Matrix.SpecialLinearGroup.map]
  have hw (a b : Matrix.SpecialLinearGroup (Fin 2) A) : F (w a b) = w (F a) (F b) := by
    simp [w]
  refine ⟨F u, F v, by rw [htr, hu], by rw [htr, hv], ?_, ?_, ?_, (map_ne_zero φ).mpr hnz⟩
  · simpa only [map_mul, map_inv, map_zpow, hw] using congrArg F hrel
  · intro he
    apply hirr
    apply φ.injective
    simpa only [← map_mul, ← map_inv, htr, map_ofNat] using he
  · rw [← hw, ← hw, ← map_zpow, ← map_zpow, ← map_mul, ← map_zpow, htr]
    simpa only [map_div₀, map_sub, map_pow, map_ofNat] using congrArg φ hH

/-- **I.19, two primes** (X, lines 1103–1116). Every nonempty principal open of
the `(c,C,h,H')`-space contains simultaneous peripheral points at distinct,
arbitrarily large primes. The twist signs and the nonzero longitude powers can
be prescribed independently at each prime. -/
theorem exists_two_prime_peripheralPoints [CharZero k] [IsAlgClosed k] (N : ℕ)
    (twist power : ℕ → ℤ) (htwist : ∀ p : ℕ, twist p = 2 * p ∨ twist p = -(2 * p))
    (hpower : ∀ p : ℕ, p.Prime → 5 ≤ p → power p ≠ 0)
    (P : MvPolynomial (Fin 4) k) (hP : P ≠ 0) :
    ∃ (p q : ℕ), p.Prime ∧ q.Prime ∧ N ≤ p ∧ 5 ≤ p ∧ p < q ∧
      ∃ (z z' : SpecializationField (SpecializationField k) ×
          SpecializationField (SpecializationField k)),
        IsPeripheralPoint (twist p) (power p) z ∧ IsPeripheralPoint (twist q) (power q) z' ∧
          MvPolynomial.aeval ![z.1, z'.1, z.2, z'.2] P ≠ 0 := by
  obtain ⟨v, hv⟩ : ∃ v : Fin 4 → k, MvPolynomial.aeval v P ≠ 0 := by
    by_contra! h
    apply hP
    apply MvPolynomial.funext
    intro x
    simpa only [MvPolynomial.aeval_eq_eval, map_zero] using h x
  let Q := firstPairPolynomial (v 1) (v 3) P
  have hQ : Q ≠ 0 := by
    intro h
    have he := eval_firstPair (v 1) (v 3) P (v 0) (v 2)
    change (aevalAeval (v 0) (v 2)) Q = _ at he
    rw [h, map_zero] at he
    apply hv
    have ev : v = ![v 0, algebraMap k k (v 1), v 2, algebraMap k k (v 3)] := by
      funext i
      fin_cases i <;> rfl
    exact congrArg (fun x ↦ MvPolynomial.aeval x P) ev |>.trans he.symm
  obtain ⟨p, hp, hpN, hp5, z, hz, hzQ⟩ :=
    exists_prime_peripheralPoint N twist power htwist hpower Q hQ
  let A := SpecializationField k
  let K := SpecializationField A
  have : CharZero (SpecializationField k) :=
    charZero_of_injective_algebraMap (algebraMap k (SpecializationField k)).injective
  let S := secondPairPolynomial z.1 z.2 P
  have hS : S ≠ 0 := by
    intro h
    have he := eval_secondPair z.1 z.2 P (algebraMap k A (v 1)) (algebraMap k A (v 3))
    change (aevalAeval _ _) S = _ at he
    rw [h, map_zero] at he
    apply hzQ
    rw [show Q = firstPairPolynomial (v 1) (v 3) P from rfl, eval_firstPair]
    exact he.symm
  obtain ⟨q, hq, hpq, _, z', hz', hzS⟩ := exists_prime_peripheralPoint (p+1)
    twist power htwist hpower S hS
  refine ⟨p, q, hp, hq, hpN, hp5, hpq, _, z', hz.map (algebraMap A K), hz', ?_⟩
  exact (eval_secondPair z.1 z.2 P z'.1 z'.2) ▸ hzS

end ExoticS4.Characters.DoubleTwist
