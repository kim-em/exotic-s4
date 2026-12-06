module

public import ExoticS4.Paper.Characters.DoubleTwistSpecialization
public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.Data.Nat.Prime.Infinite
public import TauCeti.RingTheory.PowerSeries.Basic

/-!
# Varying the prime in the double-twist character curve

The formal branch for exponent `n = ±2p` specializes to `(c₀, 0)`, where
`c₀² = 4 − 1/(2n)`. Distinct primes give distinct values of `c₀`. A polynomial
vanishing on the generic fibers has all factors of the outer variable removed
before specializing, since its longitude coordinate is nonzero on each generic fiber.
-/

@[expose] public section

open Polynomial
open scoped PowerSeries

namespace ExoticS4.Characters.DoubleTwist

local notation "SL₂" => Matrix.SpecialLinearGroup (Fin 2)

/-- An algebraically closed field containing all formal branches over `k`. -/
abbrev SpecializationField (k : Type*) [Field k] := AlgebraicClosure (FractionRing k⟦X⟧)

/-- A peripheral point of twist exponent `n` and longitude exponent `m` records the
meridian trace and the quotient (3.5) of an irreducible representation. -/
def IsPeripheralPoint {K : Type*} [Field K] (n m : ℤ) (z : K × K) : Prop :=
  ∃ u v : SL₂ K, SL2.tr u = z.1 ∧ SL2.tr v = z.1 ∧
    w u v ^ n * u * (w u v ^ n)⁻¹ = v ∧ SL2.tr (u * v * u⁻¹ * v⁻¹) ≠ 2 ∧
    (SL2.tr ((w v u ^ n * w u v ^ n) ^ m) ^ 2 - 4) / (z.1 ^ 2 - 4) = z.2 ∧ z.2 ≠ 0

/-- An irreducible double-twist representation with its nonzero peripheral quotient. -/
structure PeripheralRepresentation (K : Type*) [Field K] (n m : ℤ) where
  /-- First meridian. -/
  u : SL₂ K
  /-- Second meridian. -/
  v : SL₂ K
  /-- Longitude parameter from (3.5). -/
  h : K
  /-- The two meridians have equal trace. -/
  equalTrace : SL2.tr u = SL2.tr v
  /-- Defining knot relator. -/
  relator : w u v ^ n * u * (w u v ^ n)⁻¹ = v
  /-- Irreducibility test. -/
  irreducible : SL2.tr (u * v * u⁻¹ * v⁻¹) ≠ 2
  /-- Peripheral quotient identity. -/
  quotient : (SL2.tr ((w v u ^ n * w u v ^ n) ^ m) ^ 2 - 4) / (SL2.tr u ^ 2 - 4) = h
  /-- The longitude parameter is nonzero. -/
  nonzero : h ≠ 0

namespace PeripheralRepresentation

variable {K : Type*} [Field K] {n m : ℤ}

/-- The two peripheral parameters `(c, h)`. -/
def point (x : PeripheralRepresentation K n m) : K × K := (SL2.tr x.u, x.h)

/-- Forgetting the matrices gives a peripheral point. -/
theorem isPeripheralPoint (x : PeripheralRepresentation K n m) : IsPeripheralPoint n m x.point :=
  ⟨x.u, x.v, rfl, x.equalTrace.symm, x.relator, x.irreducible, x.quotient, x.nonzero⟩

end PeripheralRepresentation

variable {k : Type*} [Field k]

/-- The meridian of a peripheral point has distinct eigenvalues, with the given trace. -/
theorem IsPeripheralPoint.exists_meridian_eigenvalue [IsAlgClosed k] [CharZero k]
    {n m : ℤ} {z : k × k} (hz : IsPeripheralPoint n m z) :
    ∃ q : k, q ≠ 0 ∧ q ^ 2 ≠ 1 ∧ q + q⁻¹ = z.1 := by
  obtain ⟨_, _, _, _, _, _, hquot, hnz⟩ := hz
  apply exists_eigenvalue_of_trace
  intro h
  exact hnz (by simpa [h] using hquot.symm)

private noncomputable def branchEmbedding : k⟦X⟧ →ₐ[k] SpecializationField k :=
  IsScalarTower.toAlgHom k k⟦X⟧ (SpecializationField k)

private theorem branchEmbedding_injective : Function.Injective (branchEmbedding (k := k)) := by
  change Function.Injective (algebraMap k⟦X⟧ (SpecializationField k))
  rw [IsScalarTower.algebraMap_eq k⟦X⟧ (FractionRing k⟦X⟧) (SpecializationField k)]
  exact (algebraMap (FractionRing k⟦X⟧) (SpecializationField k)).injective.comp
    (IsFractionRing.injective _ _)

private theorem map_aevalAeval {A B : Type*} [CommSemiring A] [CommSemiring B]
    [Algebra k A] [Algebra k B] (φ : A →ₐ[k] B) (x y : A) (P : k[X][X]) :
    φ (P.aevalAeval x y) = P.aevalAeval (φ x) (φ y) := by
  have h : φ.comp (aevalAeval x y) = aevalAeval (φ x) (φ y) := by
    apply (aevalAevalEquiv k B).symm.injective
    simp only [aevalAevalEquiv_symm_apply, AlgHom.comp_apply, aevalAeval_X, aevalAeval_Y]
  exact DFunLike.congr_fun h P

private theorem point_of_branch [IsAlgClosed k] [CharZero k] {n m : ℤ}
    (b : SpecializationBranch k n m) (hn : 5 ≤ n.natAbs) (hm : m ≠ 0) :
    ∃ x : PeripheralRepresentation (SpecializationField k) n m,
      x.point = (branchEmbedding b.c, branchEmbedding b.h) ∧
      Transcendental k (SL2.tr (w x.u x.v)) := by
  obtain ⟨u, v, hu, hv, hw, hrel, hirr, hH, hnz⟩ :=
    b.realize hn hm branchEmbedding branchEmbedding_injective
  refine ⟨⟨u, v, _, hu.trans hv.symm, hrel, hirr, hH, hnz⟩, Prod.ext hu rfl, ?_⟩
  change Transcendental k (SL2.tr (w u v))
  rw [hw]
  exact (TauCeti.transcendental_algHom_iff (branchEmbedding (k := k))
    branchEmbedding_injective).mpr transcendental_seriesParameter

private theorem natAbs_twist {p : ℕ} {n : ℤ} (h : n = 2 * p ∨ n = -(2 * p)) :
    n.natAbs = 2 * p := by
  rcases h with rfl | rfl <;> simp only [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast] <;> rfl

private theorem exponent_eq_of_same_specialization [CharZero k] {n j : ℤ}
    (h : 4 - 1 / (2 * (n : k)) = 4 - 1 / (2 * (j : k))) : n = j := by
  have h' : (2 * (n : k))⁻¹ = (2 * (j : k))⁻¹ := by simpa [one_div] using h
  exact_mod_cast mul_left_cancel₀ (by norm_num : (2 : k) ≠ 0) (inv_injective h')

/-- **I.19, one prime.** Every nonzero polynomial in the actual peripheral coordinates
`(c,h)` is nonzero at a point of a knot curve with an arbitrarily large prime.
Either twist sign and any nonzero longitude power may be chosen separately for each prime. -/
theorem exists_prime_genericRepresentation [CharZero k] [IsAlgClosed k] (N : ℕ)
    (twist power : ℕ → ℤ) (htwist : ∀ p : ℕ, twist p = 2 * p ∨ twist p = -(2 * p))
    (hpower : ∀ p : ℕ, p.Prime → 5 ≤ p → power p ≠ 0) (P : k[X][X]) (hP : P ≠ 0) :
    ∃ p : ℕ, p.Prime ∧ N ≤ p ∧ 5 ≤ p ∧
      ∃ x : PeripheralRepresentation (SpecializationField k) (twist p) (power p),
        Transcendental k (SL2.tr (w x.u x.v)) ∧ P.aevalAeval x.point.1 x.point.2 ≠ 0 := by
  classical
  obtain ⟨Q, hPQ, hQ⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP 0
  rw [C_0, sub_zero] at hPQ hQ
  have hQ0 : Q.coeff 0 ≠ 0 := fun h ↦ hQ (X_dvd_iff.mpr h)
  let G := {p : ℕ | p.Prime} \ Set.Iio (max 5 N)
  have hG : G.Infinite := Nat.infinite_setOfPred_prime.sdiff (Set.finite_Iio _)
  have : Infinite G := Set.infinite_coe_iff.mpr hG
  have hp (p : G) : p.val.Prime := p.property.1
  have hbound (p : G) : 5 ≤ p.val ∧ N ≤ p.val := max_le_iff.mp (not_lt.mp p.property.2)
  have hn (p : G) : 5 ≤ (twist p).natAbs := by
    rw [natAbs_twist (htwist p)]
    have := (hbound p).1
    omega
  let b (p : G) := Classical.choice (exists_specializationBranch (k := k) (n := twist p)
    (by intro h; have h5 := hn p; simp [h] at h5) (power p))
  let c₀ (p : G) := PowerSeries.constantCoeff (b p).c
  have hinj : Function.Injective c₀ := by
    intro p q he
    have he' := congrArg (· ^ 2) he
    change (PowerSeries.constantCoeff (b p).c) ^ 2 = (PowerSeries.constantCoeff (b q).c) ^ 2 at he'
    rw [(b p).c_zero_sq, (b q).c_zero_sq] at he'
    have e := congrArg Int.natAbs (exponent_eq_of_same_specialization he')
    rw [natAbs_twist (htwist p), natAbs_twist (htwist q)] at e
    exact Subtype.ext (by omega)
  obtain ⟨p, hpQ⟩ : ∃ p : G, ¬ (Q.coeff 0).IsRoot (c₀ p) := by
    by_contra! h
    apply Set.infinite_range_of_injective hinj
    exact (Polynomial.finite_setOfPred_isRoot hQ0).subset (by rintro _ ⟨p, rfl⟩; exact h p)
  let b' := b p
  obtain ⟨x, hx, hs⟩ := point_of_branch b' (hn p) (hpower p (hp p) (hbound p).1)
  refine ⟨p, hp p, (hbound p).2, (hbound p).1, x, hs, ?_⟩
  have hhnz : x.point.2 ≠ 0 := x.nonzero
  rw [hx] at hhnz
  rw [hx]
  have hQgen : Q.aevalAeval (branchEmbedding b'.c) (branchEmbedding b'.h) ≠ 0 := by
    intro he
    rw [← map_aevalAeval] at he
    have hzero := branchEmbedding_injective (he.trans (map_zero _).symm)
    have hred := congrArg (PowerSeries.constantCoeffAlgHom k) hzero
    rw [map_aevalAeval, map_zero] at hred
    simp only [PowerSeries.constantCoeffAlgHom_apply, b'.h_zero] at hred
    have hred' : Q.evalEval (c₀ p) 0 = 0 := by
      simpa only [coe_aevalAeval_eq_evalEval] using hred
    apply hpQ
    rw [IsRoot.def]
    simpa only [evalEval, C_0, ← coeff_zero_eq_eval_zero] using hred'
  rw [hPQ, map_mul, map_pow, aevalAeval_Y]
  exact mul_ne_zero (pow_ne_zero _ hhnz) hQgen

/-- Every peripheral principal open contains a point of a prime twist above the given bound. -/
theorem exists_prime_peripheralPoint [CharZero k] [IsAlgClosed k] (N : ℕ)
    (twist power : ℕ → ℤ) (htwist : ∀ p : ℕ, twist p = 2 * p ∨ twist p = -(2 * p))
    (hpower : ∀ p : ℕ, p.Prime → 5 ≤ p → power p ≠ 0) (P : k[X][X]) (hP : P ≠ 0) :
    ∃ p : ℕ, p.Prime ∧ N ≤ p ∧ 5 ≤ p ∧ ∃ z : SpecializationField k × SpecializationField k,
      IsPeripheralPoint (twist p) (power p) z ∧ P.aevalAeval z.1 z.2 ≠ 0 := by
  obtain ⟨p, hp, hN, hp5, x, _, hx⟩ :=
    exists_prime_genericRepresentation N twist power htwist hpower P hP
  exact ⟨p, hp, hN, hp5, x.point, x.isPeripheralPoint, hx⟩

end ExoticS4.Characters.DoubleTwist
