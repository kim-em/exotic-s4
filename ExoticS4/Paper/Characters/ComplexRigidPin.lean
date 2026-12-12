import ExoticS4.Paper.Characters.DetectionPinAssembly
import Mathlib.Algebra.Polynomial.Cardinal
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.RingTheory.Localization.Cardinality

/-!
# Unconditional rigid two-prime matched pins directly over `ℂ` and C7 wiring

This file removes the abstract existential field `K` from `TwoPrimeRigidMatchedPin` and the field
embedding parameter `f : K →+* ℂ` from `DetectionPinAssembly`, landing unconditional rigid
two-prime matched pins directly over `ℂ` (paper X, lines 1103–1116, Proposition 3.2(1)–(3),
Proposition 3.4, lines 1998–2024, 2130–2219; `PLAN.md` I.19, I.21–I.22, C7):

1. **Steinitz / transcendence-basis embedding into `ℂ`:**
   `exists_algHom_complex_of_card_le_continuum` and `exists_ringHom_complex_of_card_le_continuum`
   prove that every characteristic-zero field `K` with `#K ≤ 𝔠` admits a field homomorphism
   `K →+* ℂ` (and an `F`-algebra homomorphism `K →ₐ[F] ℂ` over any countable subfield `F`
   embedded in `ℂ`, such as `ℚ` or `AlgebraicClosure ℚ`).
2. **Continuum cardinality bound for the two-prime pin field tower:**
   `cardinalMk_powerSeries_le_continuum`, `cardinalMk_fractionRing_le_continuum`,
   `cardinalMk_ratFunc_le_continuum`, `cardinalMk_algebraicClosure_le_continuum`,
   `cardinalMk_specializationField_le_continuum`, and `cardinalMk_twoPrimePinField_le_continuum`
   establish `#TwoPrimePinField ≤ 𝔠`, giving an embedding of `TwoPrimePinField` into `ℂ`
   extending any field embedding `AlgebraicClosure ℚ →+* ℂ`.
3. **Unconditional rigid two-prime matched pins directly over `ℂ`:**
   `exists_two_prime_rigid_matchedPin_complex`, `exists_two_prime_rigid_matchedPin_complex_rat`,
   `exists_two_prime_rigid_matchedPin_finite_tests_complex`,
   `exists_infinitely_many_rigid_matchedPin_prime_pairs_complex`, and
   `infinite_rigid_matchedPin_prime_pairs_complex` produce literal `MatchedPinData ℂ` witnesses
   satisfying `Rigid`, `AffineRigid`, `Realizable`, whole-bar Zariski density, nonzero tangent
   differentials, unconditional finite-word pole exclusion, and avoiding any prescribed nonzero
   polynomial `P`.
4. **C7 wiring directly over `ℂ`:**
   `DetectionPin.ofComplexTwoPrimePin`, `DetectionPin.ofComplexTwoPrimePinOfLoops`,
   `exists_two_prime_rigid_matchedPin_for_sphere_marking_complex`, and
   `exists_two_prime_complex_detectionPin_reduction` transport directly onto any
   `KnotBarSphere p₁ p₂` with `SphereGroupMarking` (`DetectionManifold`) with zero field-embedding
   parameter, reducing `DetectionPin (k := ℂ) m` in `DetectionInputs` purely to
   `PlacedBarNarrowMarking` and `BasedPageLoops`.
-/

namespace ExoticS4

open Matrix

local notation "SL₂" => Matrix.SpecialLinearGroup (Fin 2)

namespace Characters

open scoped Cardinal PowerSeries LaurentSeries
open SL2 KnotBar.Satellite SweepAlgebra MatchedPoint MatchedCoordinateRing

/-! ### 1. Steinitz / transcendence-basis embedding into `ℂ` -/

section SteinitzComplexEmbedding

/-- Every field `K` over a countable field `F` embedded in `ℂ` with `#K ≤ 𝔠` admits an
`F`-algebra homomorphism `K →ₐ[F] ℂ` (Steinitz transcendence-basis embedding). -/
theorem exists_algHom_complex_of_card_le_continuum
    (F : Type) [Field F] (hF : #F ≤ ℵ₀)
    (K : Type) [Field K] [Algebra F K] [Algebra F ℂ]
    (hK : #K ≤ 𝔠) :
    Nonempty (K →ₐ[F] ℂ) := by
  classical
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F K
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis F ℂ
  have hC : ℵ₀ < #ℂ := by
    rw [Cardinal.mk_complex]
    exact Cardinal.aleph0_lt_continuum
  have ht_card : #t = 𝔠 := by
    have hEq := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht hF hC
    rw [← hEq, Cardinal.mk_complex]
  have hs_le_t : #s ≤ #t :=
    (Cardinal.mk_le_of_injective Subtype.val_injective).trans (hK.trans ht_card.symm.le)
  obtain ⟨e⟩ := (Cardinal.le_def s t).mp hs_le_t
  let A := Algebra.adjoin F (Set.range ((↑) : s → K))
  have hind : AlgebraicIndependent F (fun i : s => (e i : ℂ)) :=
    ht.1.comp e e.injective
  let φ₀ : A →ₐ[F] ℂ :=
    (MvPolynomial.aeval (fun i : s => (e i : ℂ))).comp hs.1.aevalEquiv.symm.toAlgHom
  have hφ₀_inj : Function.Injective φ₀ :=
    (algebraicIndependent_iff_injective_aeval.mp hind).comp hs.1.aevalEquiv.symm.injective
  let : Algebra A ℂ := φ₀.toRingHom.toAlgebra
  have : IsScalarTower F A ℂ :=
    IsScalarTower.of_algebraMap_eq fun r => (φ₀.commutes r).symm
  have : FaithfulSMul A ℂ :=
    (faithfulSMul_iff_algebraMap_injective A ℂ).mpr hφ₀_inj
  have : FaithfulSMul A K :=
    (faithfulSMul_iff_algebraMap_injective A K).mpr Subtype.val_injective
  have : Algebra.IsAlgebraic A K := hs.isAlgebraic
  let Φ : K →ₐ[A] ℂ := IsAlgClosed.lift
  exact ⟨Φ.restrictScalars F⟩

/-- Every characteristic-zero field `K` of cardinality at most the continuum admits a field
homomorphism `K →+* ℂ`. -/
theorem exists_ringHom_complex_of_card_le_continuum
    (K : Type) [Field K] [CharZero K] (hK : #K ≤ 𝔠) :
    Nonempty (K →+* ℂ) := by
  obtain ⟨φ⟩ := exists_algHom_complex_of_card_le_continuum ℚ Cardinal.mk_le_aleph0 K hK
  exact ⟨φ.toRingHom⟩

end SteinitzComplexEmbedding

/-! ### 2. Continuum cardinality bounds for the two-prime pin field tower -/

section FieldTowerCardinality

/-- Formal power series over a ring of cardinality at most `𝔠` have cardinality at most `𝔠`. -/
theorem cardinalMk_powerSeries_le_continuum {k : Type*} [Semiring k] (hk : #k ≤ 𝔠) :
    #(k⟦X⟧) ≤ 𝔠 := by
  have hinj : Function.Injective (fun f : k⟦X⟧ => fun n : ℕ => PowerSeries.coeff n f) :=
    fun f g h => PowerSeries.ext (congrFun h)
  calc #(k⟦X⟧) ≤ #(ℕ → k) := Cardinal.mk_le_of_injective hinj
    _ = (#k) ^ (Cardinal.lift #ℕ) := by simp
    _ = (#k) ^ ℵ₀ := by simp
    _ ≤ 𝔠 ^ ℵ₀ := Cardinal.power_le_power_right hk
    _ = 𝔠 := Cardinal.continuum_power_aleph0

/-- The fraction ring of a commutative ring of cardinality at most `𝔠` has cardinality at most
`𝔠`. -/
theorem cardinalMk_fractionRing_le_continuum {R : Type*} [CommRing R] (hR : #R ≤ 𝔠) :
    #(FractionRing R) ≤ 𝔠 := by
  simpa only [Cardinal.mk_fractionRing] using hR

/-- Univariate polynomials over a semiring of cardinality at most `𝔠` have cardinality at most
`𝔠`. -/
theorem cardinalMk_polynomial_le_continuum {R : Type*} [Semiring R] (hR : #R ≤ 𝔠) :
    #(Polynomial R) ≤ 𝔠 :=
  Polynomial.cardinalMk_le_max.trans (max_le hR Cardinal.aleph0_le_continuum)

/-- Rational functions over a field of cardinality at most `𝔠` have cardinality at most `𝔠`. -/
theorem cardinalMk_ratFunc_le_continuum {F : Type*} [Field F] (hF : #F ≤ 𝔠) :
    #(RatFunc F) ≤ 𝔠 := by
  rw [IsFractionRing.cardinalMk (Polynomial F) (RatFunc F)]
  exact cardinalMk_polynomial_le_continuum hF

/-- The algebraic closure of a field of cardinality at most `𝔠` has cardinality at most `𝔠`. -/
theorem cardinalMk_algebraicClosure_le_continuum {F : Type*} [Field F] (hF : #F ≤ 𝔠) :
    #(AlgebraicClosure F) ≤ 𝔠 :=
  (Algebra.IsAlgebraic.cardinalMk_le_max F (AlgebraicClosure F)).trans
    (max_le hF Cardinal.aleph0_le_continuum)

/-- The algebraic closure of `ℚ` is countable (`#(AlgebraicClosure ℚ) ≤ ℵ₀`). -/
theorem cardinalMk_algebraicClosure_rat_le_aleph0 : #(AlgebraicClosure ℚ) ≤ ℵ₀ :=
  (Algebra.IsAlgebraic.cardinalMk_le_max ℚ (AlgebraicClosure ℚ)).trans
    (max_le Cardinal.mk_le_aleph0 le_rfl)

/-- Each `DoubleTwist.SpecializationField` step preserves the continuum cardinality bound. -/
theorem cardinalMk_specializationField_le_continuum {k : Type*} [Field k] (hk : #k ≤ 𝔠) :
    #(DoubleTwist.SpecializationField k) ≤ 𝔠 :=
  cardinalMk_algebraicClosure_le_continuum
    (cardinalMk_fractionRing_le_continuum (cardinalMk_powerSeries_le_continuum hk))

/-- The explicit field tower `TwoPrimePinField` of `exists_two_prime_rigid_matchedPin_core` has
cardinality at most the continuum. -/
theorem cardinalMk_twoPrimePinField_le_continuum : #TwoPrimePinField ≤ 𝔠 := by
  have h0 : #(AlgebraicClosure ℚ) ≤ 𝔠 :=
    cardinalMk_algebraicClosure_rat_le_aleph0.trans Cardinal.aleph0_le_continuum
  have h1 := cardinalMk_specializationField_le_continuum h0
  have h2 := cardinalMk_specializationField_le_continuum h1
  have h3 := cardinalMk_ratFunc_le_continuum h2
  have h4 := cardinalMk_ratFunc_le_continuum h3
  exact cardinalMk_algebraicClosure_le_continuum h4

/-- Any field embedding `ι : AlgebraicClosure ℚ →+* ℂ` extends along any
`AlgebraicClosure ℚ →+* TwoPrimePinField` to a field embedding `TwoPrimePinField →+* ℂ`. -/
theorem exists_ringHom_twoPrimePinField_complex_extending
    (j : AlgebraicClosure ℚ →+* TwoPrimePinField) (ι : AlgebraicClosure ℚ →+* ℂ) :
    ∃ φ : TwoPrimePinField →+* ℂ, φ.comp j = ι := by
  let : Algebra (AlgebraicClosure ℚ) TwoPrimePinField := j.toAlgebra
  let : Algebra (AlgebraicClosure ℚ) ℂ := ι.toAlgebra
  obtain ⟨φ⟩ := exists_algHom_complex_of_card_le_continuum (AlgebraicClosure ℚ)
    cardinalMk_algebraicClosure_rat_le_aleph0 TwoPrimePinField
    cardinalMk_twoPrimePinField_le_continuum
  exact ⟨φ.toRingHom, RingHom.ext fun x => φ.commutes x⟩

/-- Unconditional field embedding of `TwoPrimePinField` into `ℂ`. -/
theorem exists_ringHom_twoPrimePinField_complex : Nonempty (TwoPrimePinField →+* ℂ) := by
  let ι : AlgebraicClosure ℚ →+* ℂ :=
    (IsAlgClosed.lift (R := ℚ) (S := AlgebraicClosure ℚ) (M := ℂ)).toRingHom
  obtain ⟨φ, -⟩ := exists_ringHom_twoPrimePinField_complex_extending
    (algebraMap (AlgebraicClosure ℚ) TwoPrimePinField) ι
  exact ⟨φ⟩

end FieldTowerCardinality

/-! ### 3. Unconditional rigid two-prime matched pins directly over `ℂ` -/

section ComplexTwoPrimePin

/-- **Unconditional rigid two-prime matched pin directly over `ℂ` in any prescribed peripheral
open** (paper X, lines 1103–1116, Proposition 3.2(1)–(3), lines 1153–1313, 2130–2219;
`PLAN.md` I.19, I.21–I.22, C7).

For every `N : ℕ`, every nonzero `P ∈ (AlgebraicClosure ℚ)[c, C, h, H']`, and any field embedding
`ι : AlgebraicClosure ℚ →+* ℂ`, there exist distinct odd primes `N ≤ p₁ < p₂` (`5 ≤ p₁`) and a
literal `MatchedPinData ℂ (satelliteBarGroups p₁ p₂ hp₁ hp₂)` over `ℂ` avoiding `P` (evaluated
via `ι`) and satisfying `Rigid`, `AffineRigid`, `Realizable`, whole-bar Zariski density, nonzero
tangent differentials, and unconditional finite-word pole exclusion over every Noetherian ring
`R`. -/
theorem exists_two_prime_rigid_matchedPin_complex (ι : AlgebraicClosure ℚ →+* ℂ) (N : ℕ)
    (P : MvPolynomial (Fin 4) (AlgebraicClosure ℚ)) (hP : P ≠ 0) :
    ∃ (p₁ p₂ : ℕ) (hp₁ : Odd p₁) (hp₂ : Odd p₂)
      (pin : MatchedPinData ℂ (satelliteBarGroups p₁ p₂ hp₁ hp₂)),
      p₁.Prime ∧ p₂.Prime ∧ N ≤ p₁ ∧ 5 ≤ p₁ ∧ p₁ < p₂ ∧
      pin.Rigid ∧ pin.AffineRigid ∧ pin.Realizable ∧
      MvPolynomial.eval₂ ι ![pin.c, pin.C, pin.h, pin.H'] P ≠ 0 ∧
      (∀ (i : Fin 3) (Q : MvPolynomial (Fin 2 × Fin 2) ℂ),
        (∀ g, MvPolynomial.eval (fun ij => (pin.ρ i g).val ij.1 ij.2) Q = 0) →
        ∀ A : SL₂ ℂ, MvPolynomial.eval (fun ij => A.val ij.1 ij.2) Q = 0) ∧
      (∀ v : Fin 4, ∃ ξ : Fin 5 → ℂ,
        (matchingJacobian pin.c pin.h pin.C pin.H' pin.x pin.y pin.X pin.Y pin.Z).mulVec ξ = 0 ∧
        ξ v.castSucc ≠ 0) ∧
      (∀ (R : Type) [CommRing R] [IsNoetherianRing R],
        ∃ s : Finset (Σ i, ExternalWord (satelliteBarGroups p₁ p₂ hp₁ hp₂) i),
          Algebra.adjoin R
            (Set.range fun j : s =>
              squareSymbol (universal (satelliteBarGroups p₁ p₂ hp₁ hp₂) R) R
                j.val.1 j.val.2) = ⊤ ∧
          ∀ (K' L : Type) [Field K'] [IsAlgClosed K'] [Field L] [IsAlgClosed L] [Algebra ℂ L]
            (O : ValuationSubring K') (base : R →+* O) (incl : IsLocalRing.ResidueField O →+* L)
            (d : ℕ) (A : s → O⟦X⟧)
            (φ : ExternalAlgebra (satelliteBarGroups p₁ p₂ hp₁ hp₂) R →+* K'⸨X⸩),
            (∀ a, φ (algebraMap R _ a) = integralSeries O (PowerSeries.C (base a))) →
            (∀ j : s, φ (squareSymbol (universal (satelliteBarGroups p₁ p₂ hp₁ hp₂) R) R
              j.val.1 j.val.2) =
              integralSeries O (A j) / integralSeries O (PowerSeries.X ^ d)) →
            (∀ j n, n < d → IsLocalRing.residue O ((A j).coeff n) = 0) →
            (∀ j : s, incl (IsLocalRing.residue O ((A j).coeff d)) =
              algebraMap ℂ L (tr (pin.ρ j.val.1 j.val.2.eval) ^ 2)) →
            (∀ j n, n < d → (A j).coeff n = 0) ∧
            (∀ z : ExternalAlgebra (satelliteBarGroups p₁ p₂ hp₁ hp₂) R,
              φ z ∈ (integralSeries O).range)) := by
  obtain ⟨p₁, p₂, hp₁, hp₂, _, algK, pin₀, hp₁_p, hp₂_p, hN, hp₁5, hp12, hrigid₀, hP₀⟩ :=
    exists_two_prime_rigid_matchedPin_core N P hP
  obtain ⟨φ, hφι⟩ := exists_ringHom_twoPrimePinField_complex_extending
    (@algebraMap (AlgebraicClosure ℚ) TwoPrimePinField _ _ algK) ι
  let pin : MatchedPinData ℂ (satelliteBarGroups p₁ p₂ hp₁ hp₂) := pin₀.baseChange φ
  have hrigid : pin.Rigid := hrigid₀.baseChange φ
  have hP_pin : MvPolynomial.eval₂ ι ![pin.c, pin.C, pin.h, pin.H'] P ≠ 0 := by
    have hcomp :
        MvPolynomial.eval₂ ι ![pin.c, pin.C, pin.h, pin.H'] P =
          φ (@MvPolynomial.aeval (AlgebraicClosure ℚ) TwoPrimePinField (Fin 4) _ _ algK
            ![pin₀.c, pin₀.C, pin₀.h, pin₀.H'] P) := by
      rw [MvPolynomial.aeval_def, MvPolynomial.hom_eval₂, hφι]
      congr 1
      funext i
      fin_cases i <;> rfl
    rw [hcomp]
    exact (map_ne_zero φ).mpr hP₀
  exact ⟨p₁, p₂, hp₁, hp₂, pin, hp₁_p, hp₂_p, hN, hp₁5, hp12, hrigid,
    satellitePin_affineRigid pin hrigid, satellitePin_realizable pin, hP_pin,
    fun i Q hQ => pin.dense i Q hQ, pin.exists_tangent,
    fun R _ _ => satellitePin_exists_finite_pole_test pin hrigid R⟩

/-- Rational-polynomial specialization of `exists_two_prime_rigid_matchedPin_complex` with no
auxiliary embedding parameter on `ℂ`. -/
theorem exists_two_prime_rigid_matchedPin_complex_rat (N : ℕ)
    (P : MvPolynomial (Fin 4) ℚ) (hP : P ≠ 0) :
    ∃ (p₁ p₂ : ℕ) (hp₁ : Odd p₁) (hp₂ : Odd p₂)
      (pin : MatchedPinData ℂ (satelliteBarGroups p₁ p₂ hp₁ hp₂)),
      p₁.Prime ∧ p₂.Prime ∧ N ≤ p₁ ∧ 5 ≤ p₁ ∧ p₁ < p₂ ∧
      pin.Rigid ∧ pin.AffineRigid ∧ pin.Realizable ∧
      MvPolynomial.aeval ![pin.c, pin.C, pin.h, pin.H'] P ≠ 0 := by
  let ι : AlgebraicClosure ℚ →+* ℂ :=
    (IsAlgClosed.lift (R := ℚ) (S := AlgebraicClosure ℚ) (M := ℂ)).toRingHom
  let P' : MvPolynomial (Fin 4) (AlgebraicClosure ℚ) := P.map (algebraMap ℚ (AlgebraicClosure ℚ))
  have hP' : P' ≠ 0 :=
    (map_ne_zero_iff _ (MvPolynomial.map_injective _ (algebraMap ℚ _).injective)).mpr hP
  obtain ⟨p₁, p₂, hp₁, hp₂, pin, hp₁_p, hp₂_p, hN, hp₁5, hp12, hrigid, haff, hreal, hP_pin,
    -, -, -⟩ := exists_two_prime_rigid_matchedPin_complex ι N P' hP'
  refine ⟨p₁, p₂, hp₁, hp₂, pin, hp₁_p, hp₂_p, hN, hp₁5, hp12, hrigid, haff, hreal, ?_⟩
  rw [MvPolynomial.eval₂_map] at hP_pin
  have hq : ι.comp (algebraMap ℚ (AlgebraicClosure ℚ)) = algebraMap ℚ ℂ := Subsingleton.elim _ _
  simpa only [MvPolynomial.aeval_def, hq] using hP_pin

/-- Arbitrarily large two-prime rigid matched pin directly over `ℂ` avoiding any finite family of
nonzero polynomials in `(c, C, h, H')`. -/
theorem exists_two_prime_rigid_matchedPin_finite_tests_complex (ι : AlgebraicClosure ℚ →+* ℂ)
    (N : ℕ) (tests : Finset (MvPolynomial (Fin 4) (AlgebraicClosure ℚ)))
    (htests : ∀ F ∈ tests, F ≠ 0) :
    ∃ (p₁ p₂ : ℕ) (hp₁ : Odd p₁) (hp₂ : Odd p₂)
      (pin : MatchedPinData ℂ (satelliteBarGroups p₁ p₂ hp₁ hp₂)),
      p₁.Prime ∧ p₂.Prime ∧ N ≤ p₁ ∧ 5 ≤ p₁ ∧ p₁ < p₂ ∧
      pin.Rigid ∧ pin.AffineRigid ∧ pin.Realizable ∧
      ∀ F ∈ tests, MvPolynomial.eval₂ ι ![pin.c, pin.C, pin.h, pin.H'] F ≠ 0 := by
  classical
  let P : MvPolynomial (Fin 4) (AlgebraicClosure ℚ) := ∏ F ∈ tests, F
  obtain ⟨p₁, p₂, hp₁, hp₂, pin, hp₁_p, hp₂_p, hN, hp₁5, hp12, hrigid, haff, hreal, hP_pin,
    -, -, -⟩ := exists_two_prime_rigid_matchedPin_complex ι N P (Finset.prod_ne_zero_iff.mpr htests)
  refine ⟨p₁, p₂, hp₁, hp₂, pin, hp₁_p, hp₂_p, hN, hp₁5, hp12, hrigid, haff, hreal, ?_⟩
  change (MvPolynomial.eval₂Hom ι ![pin.c, pin.C, pin.h, pin.H']) P ≠ 0 at hP_pin
  simp only [P, map_prod] at hP_pin
  exact Finset.prod_ne_zero_iff.mp hP_pin

/-- **Infinite family of prime pairs admitting a rigid matched pin directly over `ℂ`** (paper X,
lines 1103–1116, 1153–1313; `PLAN.md` I.19). -/
theorem exists_infinitely_many_rigid_matchedPin_prime_pairs_complex (N : ℕ) :
    ∃ (p₁ p₂ : ℕ) (hp₁ : Odd p₁) (hp₂ : Odd p₂)
      (pin : MatchedPinData ℂ (satelliteBarGroups p₁ p₂ hp₁ hp₂)),
      p₁.Prime ∧ p₂.Prime ∧ N ≤ p₁ ∧ 5 ≤ p₁ ∧ p₁ < p₂ ∧
      pin.Rigid ∧ pin.AffineRigid ∧ pin.Realizable := by
  obtain ⟨p₁, p₂, hp₁, hp₂, pin, hp₁_p, hp₂_p, hN, hp₁5, hp12, hrigid, haff, hreal, -⟩ :=
    exists_two_prime_rigid_matchedPin_complex_rat N 1 one_ne_zero
  exact ⟨p₁, p₂, hp₁, hp₂, pin, hp₁_p, hp₂_p, hN, hp₁5, hp12, hrigid, haff, hreal⟩

/-- Set-theoretic formulation directly over `ℂ`: infinitely many ordered prime pairs `(p₁, p₂)`
with `5 ≤ p₁ < p₂` admit a rigid, affine-rigid, realizable `MatchedPinData ℂ` on
`satelliteBarGroups p₁ p₂`. -/
theorem infinite_rigid_matchedPin_prime_pairs_complex :
    Set.Infinite { pair : ℕ × ℕ |
      ∃ (hp₁ : Odd pair.1) (hp₂ : Odd pair.2),
        pair.1.Prime ∧ pair.2.Prime ∧ 5 ≤ pair.1 ∧ pair.1 < pair.2 ∧
        ∃ pin : MatchedPinData ℂ (satelliteBarGroups pair.1 pair.2 hp₁ hp₂),
          pin.Rigid ∧ pin.AffineRigid ∧ pin.Realizable } := by
  intro hfin
  let S := hfin.toFinset
  let M : ℕ := S.sup Prod.fst
  obtain ⟨p₁, p₂, hp₁, hp₂, pin, hp₁_p, hp₂_p, hN, hp₁5, hp12, hrigid, haff, hreal⟩ :=
    exists_infinitely_many_rigid_matchedPin_prime_pairs_complex (M + 1)
  have hmem : (p₁, p₂) ∈ S := hfin.mem_toFinset.mpr
    ⟨hp₁, hp₂, hp₁_p, hp₂_p, hp₁5, hp12, pin, hrigid, haff, hreal⟩
  have hle : p₁ ≤ M := Finset.le_sup (f := Prod.fst) hmem
  exact Nat.not_lt.mpr hle (Nat.lt_of_succ_le hN)

end ComplexTwoPrimePin

end Characters

/-! ### 4. Direct C7 wiring over `ℂ` (`DetectionPin.ofComplexTwoPrimePin`) -/

section ComplexDetectionPinWiring

/-- Assemble a `DetectionPin (k := ℂ) m` directly on a `DetectionManifold m` from a rigid
two-prime complex pin `pinData : MatchedPinData ℂ (satelliteBarGroups ...)` with zero
field-embedding parameter and `pin_bar` satisfied definitionally (`rfl`).

This reduces constructing the `c7 : DetectionPin (k := ℂ) c6` field of `DetectionInputs` purely
to providing `PlacedBarNarrowMarking` and page basepoints/tails (`BasedPageLoops`). -/
noncomputable def DetectionPin.ofComplexTwoPrimePin (m : DetectionManifold)
    (pinData : MatchedPinData ℂ
      (KnotBar.Satellite.satelliteBarGroups m.p₁ m.p₂ m.groups.odd₁ m.groups.odd₂))
    (hrigid : pinData.Rigid)
    (marking : ∀ i, PlacedBarNarrowMarking (k := ℂ) m i
      ((pinData.transport m.groups.bars.symm).ρ i))
    (base : ∀ i, (marking i).splitting.surface.carrier)
    (tail : ∀ i, Path (m.sphere.placedBar i).marked.space.basepoint
      ((marking i).splitting.surface.incl (base i))) :
    DetectionPin (k := ℂ) m :=
  DetectionPin.ofSatellitePinDataPlaced m pinData hrigid.affineRigid marking base tail

/-- Variant of `DetectionPin.ofComplexTwoPrimePin` accepting a bundled `BasedPageLoops` on the
transported complex `MatchedPin` directly. -/
noncomputable def DetectionPin.ofComplexTwoPrimePinOfLoops (m : DetectionManifold)
    (pinData : MatchedPinData ℂ
      (KnotBar.Satellite.satelliteBarGroups m.p₁ m.p₂ m.groups.odd₁ m.groups.odd₂))
    (hrigid : pinData.Rigid)
    (marking : ∀ i, PlacedBarNarrowMarking (k := ℂ) m i
      ((pinData.transport m.groups.bars.symm).ρ i))
    (loops : BasedPageLoops
      { toMatchedPinData := pinData.transport m.groups.bars.symm
        affineRigid := hrigid.affineRigid.transport m.groups.bars.symm
        marking := fun i => (marking i).toNarrowMarking }) :
    DetectionPin (k := ℂ) m :=
  DetectionPin.ofComplexTwoPrimePin m pinData hrigid marking loops.base loops.tail

/-- `DetectionPin.ofComplexTwoPrimePin` satisfies `pin_bar` definitionally. -/
theorem DetectionPin.ofComplexTwoPrimePin_pin_bar (m : DetectionManifold)
    (pinData : MatchedPinData ℂ
      (KnotBar.Satellite.satelliteBarGroups m.p₁ m.p₂ m.groups.odd₁ m.groups.odd₂))
    (hrigid : pinData.Rigid)
    (marking : ∀ i, PlacedBarNarrowMarking (k := ℂ) m i
      ((pinData.transport m.groups.bars.symm).ρ i))
    (base : ∀ i, (marking i).splitting.surface.carrier)
    (tail : ∀ i, Path (m.sphere.placedBar i).marked.space.basepoint
      ((marking i).splitting.surface.incl (base i)))
    (i : Fin 3) :
    ((DetectionPin.ofComplexTwoPrimePin m pinData hrigid marking base tail).pin.marking i).bar =
      (m.sphere.placedBar i).marked :=
  rfl

namespace Characters

open SL2 KnotBar.Satellite SweepAlgebra MatchedPoint MatchedCoordinateRing
open scoped PowerSeries LaurentSeries

/-- **Arbitrarily large two-prime rigid complex pin transported onto any `SphereGroupMarking`**
(paper X, lines 1103–1116, Proposition 3.2(1)–(3), lines 1998–2024, 2130–2219; C7).

This removes the field-embedding argument `f : K →+* ℂ` from
`exists_two_prime_rigid_matchedPin_for_sphere_marking`: every `(S : KnotBarSphere p₁ p₂)` with a
`SphereGroupMarking S` directly inherits a rigid, affine-rigid, realizable `MatchedPinData ℂ S.bars`
with whole-bar density, nonzero tangent differentials, and unconditional pole exclusion. -/
theorem exists_two_prime_rigid_matchedPin_for_sphere_marking_complex
    (ι : AlgebraicClosure ℚ →+* ℂ) (N : ℕ)
    (P : MvPolynomial (Fin 4) (AlgebraicClosure ℚ)) (hP : P ≠ 0) :
    ∃ (p₁ p₂ : ℕ) (hp₁ : Odd p₁) (hp₂ : Odd p₂)
      (pin₀ : MatchedPinData ℂ (satelliteBarGroups p₁ p₂ hp₁ hp₂)),
      p₁.Prime ∧ p₂.Prime ∧ N ≤ p₁ ∧ 5 ≤ p₁ ∧ p₁ < p₂ ∧
      MvPolynomial.eval₂ ι ![pin₀.c, pin₀.C, pin₀.h, pin₀.H'] P ≠ 0 ∧
      ∀ (S : KnotBarSphere p₁ p₂) (G : SphereGroupMarking S),
        let pin : MatchedPinData ℂ S.bars := pin₀.transport G.bars.symm
        pin.Rigid ∧ pin.AffineRigid ∧ pin.Realizable ∧
        (∀ (i : Fin 3) (Q : MvPolynomial (Fin 2 × Fin 2) ℂ),
          (∀ g, MvPolynomial.eval (fun ij => (pin.ρ i g).val ij.1 ij.2) Q = 0) →
          ∀ A : SL₂ ℂ, MvPolynomial.eval (fun ij => A.val ij.1 ij.2) Q = 0) ∧
        (∀ v : Fin 4, ∃ ξ : Fin 5 → ℂ,
          (matchingJacobian pin.c pin.h pin.C pin.H' pin.x pin.y pin.X pin.Y pin.Z).mulVec ξ = 0 ∧
          ξ v.castSucc ≠ 0) ∧
        (∀ (R : Type) [CommRing R] [IsNoetherianRing R],
          ∃ s : Finset (Σ i, ExternalWord S.bars i),
            Algebra.adjoin R
              (Set.range fun j : s =>
                squareSymbol (universal S.bars R) R j.val.1 j.val.2) = ⊤ ∧
            ∀ (K' L' : Type) [Field K'] [IsAlgClosed K'] [Field L'] [IsAlgClosed L'] [Algebra ℂ L']
              (O : ValuationSubring K') (base : R →+* O) (incl : IsLocalRing.ResidueField O →+* L')
              (d : ℕ) (A : s → O⟦X⟧) (φ : ExternalAlgebra S.bars R →+* K'⸨X⸩),
              (∀ a, φ (algebraMap R _ a) = integralSeries O (PowerSeries.C (base a))) →
              (∀ j : s, φ (squareSymbol (universal S.bars R) R j.val.1 j.val.2) =
                integralSeries O (A j) / integralSeries O (PowerSeries.X ^ d)) →
              (∀ j n, n < d → IsLocalRing.residue O ((A j).coeff n) = 0) →
              (∀ j : s, incl (IsLocalRing.residue O ((A j).coeff d)) =
                algebraMap ℂ L' (tr (pin.ρ j.val.1 j.val.2.eval) ^ 2)) →
              (∀ j n, n < d → (A j).coeff n = 0) ∧
              (∀ z : ExternalAlgebra S.bars R, φ z ∈ (integralSeries O).range)) := by
  obtain ⟨p₁, p₂, hp₁, hp₂, pin₀, hp₁_p, hp₂_p, hN, hp₁5, hp12, hrigid, haff, hreal, hP_pin,
    -, -, -⟩ := exists_two_prime_rigid_matchedPin_complex ι N P hP
  refine ⟨p₁, p₂, hp₁, hp₂, pin₀, hp₁_p, hp₂_p, hN, hp₁5, hp12, hP_pin, fun S G => ?_⟩
  let pin : MatchedPinData ℂ S.bars := pin₀.transport G.bars.symm
  have hfg : ∀ i : Fin 2, ∀ j, Group.FG (S.bars.piece i.castSucc j) := fun i j => by
    have := satelliteBarGroups_piece_fg p₁ p₂ hp₁ hp₂ i j
    exact G.bars.piece_fg i.castSucc j
  have hhandle : Group.FG (S.bars.H 2) := by
    have := satelliteBarGroups_handle_fg p₁ p₂ hp₁ hp₂
    exact G.bars.group_fg 2
  exact ⟨hrigid.transport G.bars.symm,
    haff.transport G.bars.symm,
    hreal.transport G.bars.symm,
    fun i Q hQ => pin.dense i Q hQ,
    pin.exists_tangent,
    fun R _ _ =>
      exists_finite_pole_test_of_realizable pin (haff.transport G.bars.symm)
        (hreal.transport G.bars.symm) R hfg hhandle⟩

/-- **C7 complex reduction theorem:** for every `N : ℕ` and nonzero rational peripheral polynomial
`P`, there exist distinct odd primes `N ≤ p₁ < p₂` (`5 ≤ p₁`) and a rigid complex pin
`pin₀ : MatchedPinData ℂ (satelliteBarGroups p₁ p₂ hp₁ hp₂)` avoiding `P` such that for EVERY
`KnotBarSphere p₁ p₂` with `SphereGroupMarking S` (forming a `DetectionManifold m`), constructing
`DetectionPin (k := ℂ) m` (together with unconditional rigidity, realizability, and page-loop
finite pole exclusion) reduces purely to supplying `PlacedBarNarrowMarking` and `BasedPageLoops`
(`base`, `tail`) on `m` with zero field-embedding parameter. -/
theorem exists_two_prime_complex_detectionPin_reduction (N : ℕ)
    (P : MvPolynomial (Fin 4) ℚ) (hP : P ≠ 0) :
    ∃ (p₁ p₂ : ℕ) (hp₁ : Odd p₁) (hp₂ : Odd p₂)
      (hp₁_p : p₁.Prime) (hp₂_p : p₂.Prime) (hp₁5 : 5 ≤ p₁) (hp12 : p₁ < p₂)
      (pin₀ : MatchedPinData ℂ (satelliteBarGroups p₁ p₂ hp₁ hp₂)),
      N ≤ p₁ ∧ pin₀.Rigid ∧ pin₀.AffineRigid ∧ pin₀.Realizable ∧
      MvPolynomial.aeval ![pin₀.c, pin₀.C, pin₀.h, pin₀.H'] P ≠ 0 ∧
      ∀ (S : KnotBarSphere p₁ p₂) (G : SphereGroupMarking S),
        let m : DetectionManifold :=
          { p₁ := p₁
            p₂ := p₂
            prime₁ := hp₁_p
            prime₂ := hp₂_p
            distinct := Nat.ne_of_lt hp12
            five_le₁ := hp₁5
            five_le₂ := le_trans hp₁5 (le_of_lt hp12)
            sphere := S
            groups := G }
        let pinS : MatchedPinData ℂ m.sphere.bars := pin₀.transport G.bars.symm
        ∀ (marking : ∀ i, PlacedBarNarrowMarking (k := ℂ) m i (pinS.ρ i))
          (base : ∀ i, (marking i).splitting.surface.carrier),
          (∀ i, Path (m.sphere.placedBar i).marked.space.basepoint
            ((marking i).splitting.surface.incl (base i))) →
          ∃ D : DetectionPin (k := ℂ) m,
            D.pin.toMatchedPinData = pinS ∧
            D.pin.toMatchedPinData.Rigid ∧
            D.pin.toMatchedPinData.Realizable := by
  obtain ⟨p₁, p₂, hp₁, hp₂, pin₀, hp₁_p, hp₂_p, hN, hp₁5, hp12, hrigid, haff, hreal, hP_pin⟩ :=
    exists_two_prime_rigid_matchedPin_complex_rat N P hP
  refine ⟨p₁, p₂, hp₁, hp₂, hp₁_p, hp₂_p, hp₁5, hp12, pin₀, hN, hrigid, haff, hreal, hP_pin,
    fun S G marking base tail => ?_⟩
  let m : DetectionManifold :=
    { p₁ := p₁
      p₂ := p₂
      prime₁ := hp₁_p
      prime₂ := hp₂_p
      distinct := Nat.ne_of_lt hp12
      five_le₁ := hp₁5
      five_le₂ := le_trans hp₁5 (le_of_lt hp12)
      sphere := S
      groups := G }
  exact ⟨DetectionPin.ofComplexTwoPrimePin m pin₀ hrigid marking base tail, rfl,
    hrigid.transport G.bars.symm, hreal.transport G.bars.symm⟩

end Characters

end ComplexDetectionPinWiring

end ExoticS4
