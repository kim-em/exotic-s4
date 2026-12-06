module

public import ExoticS4.Paper.Characters.Companion
public import ExoticS4.Paper.Characters.GoodPrime
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# The real cyclotomic degree in Proposition 3.3

For a primitive root of unity `ζ` of order `n > 2`, the trace `ζ + ζ⁻¹` has degree
`φ(n)/2` over `ℚ`. The two embeddings of `ℚ(ζ)` that send the generator to `ζ` and
`ζ⁻¹` agree on the trace field. The generator is quadratic over that field.

For the primes of Proposition 3.3, this supplies the initial degree in the orbit-size
argument (X, lines 1407–1411).
-/

@[expose] public section

namespace ExoticS4.Characters

open IntermediateField Module Polynomial

variable {K : Type*} [Field K] [CharZero K]

/-- Twice the rational degree of the trace of a primitive root is the degree of the
cyclotomic field. This holds in any characteristic-zero field containing the root. -/
theorem two_mul_natDegree_cyclotomicTrace {n : ℕ} (hn : 2 < n) {ζ : K}
    (hζ : IsPrimitiveRoot ζ n) :
    2 * (minpoly ℚ (ζ + ζ⁻¹)).natDegree = n.totient := by
  have hn0 : 0 < n := by omega
  have hz : IsIntegral ℚ ζ := (hζ.isIntegral hn0).tower_top
  have hz0 : ζ ≠ 0 := (hζ.isUnit hn0.ne').ne_zero
  let E := ℚ⟮ζ⟯
  let η : E := AdjoinSimple.gen ℚ ζ
  have hcoe : E.val η = ζ := rfl
  let : FiniteDimensional ℚ E := adjoin.finiteDimensional hz
  let F := ℚ⟮η + η⁻¹⟯
  -- The inverse root gives the second embedding of the cyclotomic field.
  have hroot : ζ⁻¹ ∈ (minpoly ℚ ζ).aroots K := by
    apply mem_aroots.mpr
    refine ⟨minpoly.ne_zero hz, ?_⟩
    rw [← cyclotomic_eq_minpoly_rat hζ hn0, cyclotomic_eq_minpoly_rat hζ.inv hn0]
    exact minpoly.aeval ℚ ζ⁻¹
  let σ : E →ₐ[ℚ] K := (algHomAdjoinIntegralEquiv ℚ hz).symm ⟨ζ⁻¹, hroot⟩
  have hσ : σ η = ζ⁻¹ := algHomAdjoinIntegralEquiv_symm_apply_gen ℚ hz _
  have hfix : σ.comp F.val = E.val.comp F.val := by
    apply adjoin_algHom_ext ℚ
    intro x hx
    obtain rfl := Set.mem_singleton_iff.mp hx
    change σ (η + η⁻¹) = E.val (η + η⁻¹)
    simp only [map_add, map_inv₀, hcoe, hσ, inv_inv, add_comm]
  have hnot : η ∉ (algebraMap F E).range := by
    rintro ⟨a, ha⟩
    have he := DFunLike.congr_fun hfix a
    change σ (algebraMap F E a) = E.val (algebraMap F E a) at he
    rw [ha, hσ, hcoe] at he
    apply hζ.pow_ne_one_of_pos_of_lt (by decide : 2 ≠ 0) hn
    calc
      ζ ^ 2 = ζ⁻¹ * ζ := by rw [he, pow_two]
      _ = 1 := inv_mul_cancel₀ hz0
  -- The two embeddings give the lower bound. The quadratic equation gives the upper bound.
  have hη : IsIntegral F η := (Algebra.IsIntegral.isIntegral (R := ℚ) η).tower_top
  let t : F := AdjoinSimple.gen ℚ (η + η⁻¹)
  let Q : F[X] := C 1 * X ^ 2 + C (-t) * X + C 1
  have hdegQ : Q.natDegree = 2 := natDegree_quadratic one_ne_zero
  have hann : aeval η Q = 0 := by
    have hη0 : η ≠ 0 := by
      intro h
      apply hz0
      rw [← hcoe, h, map_zero]
    have ht : algebraMap F E t = η + η⁻¹ := rfl
    simp only [Q, map_add, map_mul, map_pow, aeval_C, map_one, one_mul, aeval_X, map_neg, ht]
    field_simp [hη0]
    ring
  have hquadratic : (minpoly F η).natDegree = 2 := by
    refine le_antisymm ?_ ((minpoly.two_le_natDegree_iff hη).mpr hnot)
    rw [← hdegQ]
    exact natDegree_le_of_dvd (minpoly.dvd F η hann)
      (ne_zero_of_natDegree_gt (n := 0) (by omega))
  have hgen : F⟮η⟯ = ⊤ :=
    adjoin_eq_top_of_adjoin_eq_top ℚ
      (adjoin_eq_top_of_algebra ℚ {η} (adjoin.powerBasis hz).adjoin_gen_eq_top)
  have hrel : finrank F E = 2 := by
    calc
      finrank F E = finrank F (⊤ : IntermediateField F E) := IntermediateField.finrank_top'.symm
      _ = finrank F F⟮η⟯ := by rw [hgen]
      _ = 2 := (adjoin.finrank hη).trans hquadratic
  have htrace : finrank ℚ F = (minpoly ℚ (ζ + ζ⁻¹)).natDegree := by
    rw [adjoin.finrank (Algebra.IsIntegral.isIntegral (R := ℚ) (η + η⁻¹))]
    apply congrArg natDegree
    simpa only [map_add, map_inv₀, hcoe] using
      (minpoly.algHom_eq E.val E.val.injective (η + η⁻¹)).symm
  calc
    2 * (minpoly ℚ (ζ + ζ⁻¹)).natDegree = finrank ℚ F * finrank F E := by
      rw [htrace, hrel, mul_comm]
    _ = finrank ℚ E := finrank_mul_finrank ℚ F E
    _ = n.totient := by
      rw [adjoin.finrank hz, ← cyclotomic_eq_minpoly_rat hζ hn0, natDegree_cyclotomic]

/-- The orbit degree at a prime conductor `p > 2` is exactly `(p - 1)/2`. -/
theorem natDegree_cyclotomicTrace_prime {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    {ζ : K} (hζ : IsPrimitiveRoot ζ p) :
    (minpoly ℚ (ζ + ζ⁻¹)).natDegree = (p - 1) / 2 := by
  have h := two_mul_natDegree_cyclotomicTrace hp2 hζ
  rw [Nat.totient_prime hp] at h
  omega

/-- In the auxiliary-point choice of Proposition 3.3, a trace of a regular
finite-order element can avoid any prescribed nonzero polynomial in the
word-trace coordinate. All sufficiently large prime orders work, for every
primitive root of that order. -/
theorem eventually_torsion_trace_avoids (P : K[X]) (hP : P ≠ 0) :
    ∃ B : ℕ, ∀ p : ℕ, p.Prime → B < p → ∀ ζ : K,
      IsPrimitiveRoot ζ p → P.eval (ζ + ζ⁻¹) ≠ 0 := by
  classical
  let d := P.roots.toFinset.sup fun x ↦ (minpoly ℚ x).natDegree
  refine ⟨2 * d + 2, fun p hp hb ζ hζ hzero ↦ ?_⟩
  have hmem : ζ + ζ⁻¹ ∈ P.roots.toFinset :=
    Multiset.mem_toFinset.mpr ((mem_roots hP).mpr hzero)
  have hle : (minpoly ℚ (ζ + ζ⁻¹)).natDegree ≤ d :=
    Finset.le_sup (f := fun x ↦ (minpoly ℚ x).natDegree) hmem
  rw [natDegree_cyclotomicTrace_prime hp (by omega) hζ] at hle
  omega

/-- Over algebraically closed constants, every nonempty principal open contains
a trace of the form `ζ + ζ⁻¹` for `ζ` of arbitrarily large prime order. -/
theorem exists_torsion_trace_on_open [IsAlgClosed K] (P : K[X]) (hP : P ≠ 0) (N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ max 2 N < p ∧ ∃ ζ : K, IsPrimitiveRoot ζ p ∧
      P.eval (ζ + ζ⁻¹) ≠ 0 := by
  obtain ⟨B, hB⟩ := eventually_torsion_trace_avoids P hP
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes (max B (max 2 N) + 1)
  let : NeZero (p : K) := ⟨Nat.cast_ne_zero.mpr hp.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K p
  exact ⟨p, hp, by omega, ζ, hζ, hB p hp (by omega) ζ hζ⟩

/-- The `ℓ`-part of the cyclotomic trace degree survives a finite base extension of
degree prime to `ℓ`. The hypothesis `ℓ ^ i ∣ p - 1` is supplied by `exists_prime_congruent`. -/
theorem pow_dvd_natDegree_cyclotomicTrace {F' : Type*} [Field F'] [CharZero F'] [Algebra F' K]
    [FiniteDimensional ℚ F'] {p ℓ i : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hℓ : ℓ.Prime) (hodd : ℓ ≠ 2) (hF : ¬ ℓ ∣ finrank ℚ F') (hdiv : ℓ ^ i ∣ p - 1)
    {ζ : K} (hζ : IsPrimitiveRoot ζ p) : ℓ ^ i ∣ (minpoly F' (ζ + ζ⁻¹)).natDegree := by
  have hz : IsIntegral ℚ ζ := (hζ.isIntegral hp.pos).tower_top
  have hi : IsIntegral ℚ ζ⁻¹ := (hζ.inv.isIntegral hp.pos).tower_top
  apply pow_dvd_natDegree_minpoly (hz.add hi) hℓ hF
  have h := two_mul_natDegree_cyclotomicTrace hp2 hζ
  rw [Nat.totient_prime hp, mul_comm] at h
  rw [← h] at hdiv
  exact ((hℓ.odd_of_ne_two hodd).coprime_two_right.pow_left i).dvd_of_dvd_mul_right hdiv

/-- An active squared braid-axis trace generates the real cyclotomic subfield and
has degree `(p - 1)/2` (X, Lemma 3.1 and the orbit-size step of Proposition 3.3). -/
theorem companion_active_sq_trace_degree [IsAlgClosed K] {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    {r b : Matrix.SpecialLinearGroup (Fin 2) K} (hrel : r ^ p = b ^ 2)
    (hirr : ¬ IsReduciblePair r.val b.val) :
    (∃ ζ : K, IsPrimitiveRoot ζ p ∧ ℚ⟮SL2.tr r ^ 2⟯ = ℚ⟮ζ + ζ⁻¹⟯) ∧
      (minpoly ℚ (SL2.tr r ^ 2)).natDegree = (p - 1) / 2 := by
  obtain ⟨_, _, _, _, _, ζ, hζ, htr⟩ :=
    companion_active (by norm_num) hp (hp.odd_of_ne_two hp2.ne') (Nat.cast_ne_zero.mpr hp.ne_zero)
      hrel hirr
  have heq : SL2.tr r ^ 2 = (ζ + ζ⁻¹) + algebraMap ℚ K 2 := by
    rw [htr, map_ofNat]
    abel
  rw [heq]
  refine ⟨⟨ζ, hζ, adjoin_simple_add_algebraMap _ _⟩, ?_⟩
  rw [minpoly.add_algebraMap, natDegree_comp, natDegree_X_sub_C, mul_one]
  exact natDegree_cyclotomicTrace_prime hp hp2 hζ

end ExoticS4.Characters
