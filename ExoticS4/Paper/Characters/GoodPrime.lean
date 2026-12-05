module

public import ExoticS4.Paper.Characters.Trace
public import Mathlib.NumberTheory.LSeries.PrimesInAP
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.IntermediateField.Algebraic
public import Mathlib.FieldTheory.Minpoly.IsConjRoot
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Elementary steps of Proposition 3.3 (a common prime of good reduction)

The arithmetic and linear algebra used in the proof of Proposition 3.3 of "Exotic four-spheres
detected by Khovanov homology" (paper lines 1327–1414).

* `exists_prime_congruent`: the choice of the primes `p_{ij}` (lines 1359–1364), by Dirichlet's
  theorem and the Chinese remainder theorem.
* `SL2.pow_eq_one_of_eigenvalue`, `SL2.zpow_eq_zpow_of_modEq`: periodicity at the auxiliary points
  (lines 1365–1369): a regular semisimple `w` with an eigenvalue of order dividing `a` has
  `w ^ a = 1`, so `w ^ n = w ^ n'` when `n ≡ n' (mod a)`.
* `two_mul_modEq`: the twist exponents `±2 p_{ij}` and `±2 p*_j` are congruent modulo `a_j`.
* `natDegree_minpoly_dvd`, `pow_dvd_natDegree_minpoly`: the orbit-size argument (lines 1407–1411):
  a finite extension of degree prime to `ℓ` preserves the `ℓ`-part of the degree of an element.

* `natDegree_minpoly_dvd_tuple_orbit`: the orbit degree of any separable coordinate divides the
  size of the joint Galois orbit (line 1411).

The cyclotomic degrees and disjointness are treated in `CyclotomicTrace.lean` and
`CyclotomicDisjoint.lean`, and the independent-variable step in `TranscendentalDegree.lean`.
`QuadraticBranch.lean` lifts the coordinates of (3.4) above a prescribed residue point and
bounds their field degree by a divisor of four. `GaussVariable.lean` proves independence of
the two residue parameters and preservation of the value group. `CyclotomicReduction.lean`
proves that the active markers remain distinct up to inversion after good reduction.
`GoodReduction.lean` selects one good place for finitely many integral tests before choosing
both prime sequences. Assembling the geometric inputs to Proposition 3.3 remains open.
-/

@[expose] public section

namespace ExoticS4.Characters

/-- **The primes of Proposition 3.3** (paper lines 1359–1364): "Only now choose all the primes of
the sequence, using `p_{ij} ≡ p*_j (mod a_j)`, `p_{ij} ≡ 1 (mod ℓ^i)`. We may and do take
`ℓ ∤ a₁ a₂`. The indicated residue class is prime to its modulus and contains infinitely many
primes by Dirichlet's theorem, so every new choice can avoid all the earlier primes and meet any
prescribed lower bound."

Here `pstar` is prime to the order `a` (lines 1349–1351), and the conclusion `ℓ ^ i ∣ p - 1` is
`v_ℓ(p - 1) ≥ i`. -/
theorem exists_prime_congruent {a pstar ℓ : ℕ} (ha : a ≠ 0) (hℓ : ℓ.Prime) (hℓa : ¬ ℓ ∣ a)
    (hcop : pstar.Coprime a) (i N : ℕ) :
    ∃ p > N, p.Prime ∧ p ≡ pstar [MOD a] ∧ ℓ ^ i ∣ p - 1 := by
  have hco : a.Coprime (ℓ ^ i) :=
    Nat.Coprime.pow_right i ((Nat.Prime.coprime_iff_not_dvd hℓ).mpr hℓa).symm
  obtain ⟨k, hk1, hk2⟩ := Nat.chineseRemainder hco pstar 1
  have hka : k.Coprime a := by
    rw [Nat.Coprime, hk1.gcd_eq]; exact hcop
  have hkl : k.Coprime (ℓ ^ i) := by
    rw [Nat.Coprime, hk2.gcd_eq]; exact Nat.gcd_one_left _
  obtain ⟨p, hpN, hp, hpk⟩ := Nat.forall_exists_prime_gt_and_modEq N
    (mul_ne_zero ha (pow_ne_zero i hℓ.ne_zero)) (Nat.Coprime.mul_right hka hkl)
  refine ⟨p, hpN, hp, (hpk.of_mul_right _).trans hk1, ?_⟩
  exact (Nat.modEq_iff_dvd' hp.one_le).mp ((hpk.of_mul_left _).trans hk2).symm

/-- The twist exponents `n = ±2p` and `n* = ±2p*` with the same sign are congruent modulo `a`
when `p ≡ p* (mod a)` (paper line 1368). -/
theorem two_mul_modEq {a p pstar : ℕ} (h : p ≡ pstar [MOD a]) (ε : ℤ) :
    ε * (2 * (p : ℤ)) ≡ ε * (2 * (pstar : ℤ)) [ZMOD a] :=
  ((Int.natCast_modEq_iff.mpr h).mul_left 2).mul_left ε

namespace SL2

local notation "SL₂" => Matrix.SpecialLinearGroup (Fin 2)

variable {K : Type*} [Field K]

local notation:1024 "↑ₘ" g:1024 => ((g : SL₂ K) : Matrix (Fin 2) (Fin 2) K)

/-- Powers of an element of `SL₂` with eigenvalues `θ, η = θ⁻¹`:
`(θ - η) w^{n+1} = (θ^{n+1} - η^{n+1}) w - (θⁿ - ηⁿ)`. -/
theorem sub_smul_pow (w : SL₂ K) {θ η : K} (h1 : θ * η = 1) (ht : tr w = θ + η) (n : ℕ) :
    (θ - η) • ↑ₘw ^ (n + 1) = (θ ^ (n + 1) - η ^ (n + 1)) • ↑ₘw -
      (θ ^ n - η ^ n) • (1 : Matrix (Fin 2) (Fin 2) K) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h2 : ↑ₘw * ↑ₘw = (θ + η) • ↑ₘw - 1 := by rw [← ht]; exact coe_mul_self (g := w)
    have e1 : θ ^ (n + 1) * η = θ ^ n := by rw [pow_succ, mul_assoc, h1, mul_one]
    have e2 : η ^ (n + 1) * θ = η ^ n := by rw [pow_succ, mul_assoc, mul_comm η θ, h1, mul_one]
    rw [pow_succ, ← smul_mul_assoc, ih, sub_mul, smul_mul_assoc, h2, smul_mul_assoc, one_mul]
    have e3 : (θ ^ (n + 1) - η ^ (n + 1)) * (θ + η) - (θ ^ n - η ^ n) =
        θ ^ (n + 1 + 1) - η ^ (n + 1 + 1) := by
      linear_combination e1 - e2
    rw [← e3]
    module

/-- **Periodicity at the auxiliary points** (paper lines 1365–1369): "On the link character before
undoing the sign change, `w` is regular semisimple with eigenvalue of order `a_j`". If `w ∈ SL₂`
has trace `θ + θ⁻¹` with `θ² ≠ 1` and `θ ^ a = 1`, then `w ^ a = 1`. -/
theorem pow_eq_one_of_eigenvalue (w : SL₂ K) {θ : K} (hθ : θ ^ 2 ≠ 1) (ht : tr w = θ + θ⁻¹)
    {a : ℕ} (ha : θ ^ a = 1) : w ^ a = 1 := by
  cases a with
  | zero => simp
  | succ n =>
    have h0 : θ ≠ 0 := by rintro rfl; simp at ha
    have h1 : θ * θ⁻¹ = 1 := mul_inv_cancel₀ h0
    have hη : θ⁻¹ ^ (n + 1) = 1 := by rw [inv_pow, ha, inv_one]
    have e1 : θ ^ n = θ⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← pow_succ, ha])
    have e2 : θ⁻¹ ^ n = θ := by
      rw [inv_pow, e1, inv_inv]
    have hne : θ - θ⁻¹ ≠ 0 := by
      intro h
      apply hθ
      have : θ = θ⁻¹ := sub_eq_zero.mp h
      rw [pow_two]
      nth_rewrite 2 [this]
      exact h1
    have key := sub_smul_pow w h1 ht n
    rw [ha, hη, sub_self, zero_smul, zero_sub, e1, e2, ← neg_smul, neg_sub] at key
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_pow, Matrix.SpecialLinearGroup.coe_one]
    exact smul_right_injective _ hne key

/-- If `w ^ a = 1` then `w ^ n = w ^ n'` for `n ≡ n' (mod a)` (paper line 1368: "For `n = ±2p_{ij}`
and `n* = ±2p*_j` with the fixed sign, `wⁿ = w^{n*}` there"). -/
theorem zpow_eq_zpow_of_modEq {G : Type*} [Group G] {w : G} {a : ℕ} (ha : w ^ a = 1) {n n' : ℤ}
    (h : n ≡ n' [ZMOD a]) : w ^ n = w ^ n' :=
  zpow_eq_zpow_iff_modEq.mpr
    (h.of_dvd (Int.natCast_dvd_natCast.mpr (orderOf_dvd_of_pow_eq_one ha)))

end SL2

/-! ### Orbit size -/

section Degree

open IntermediateField Module

variable {F F' L : Type*} [Field F] [Field F'] [Field L] [Algebra F F'] [Algebra F L]
  [Algebra F' L] [IsScalarTower F F' L]

/-- **Orbit size** (paper lines 1409–1411): "Adjoining `k₀` can remove only a factor dividing its
normal-closure degree […]. Each subsequent quadratic extension can remove only a factor of two."
For a finite extension `F'/F` and `α` algebraic over `F`, the degree of `α` over `F` divides the
degree of `α` over `F'` times `[F' : F]`. -/
theorem natDegree_minpoly_dvd [FiniteDimensional F F'] {α : L} (hα : IsIntegral F α) :
    (minpoly F α).natDegree ∣ (minpoly F' α).natDegree * finrank F F' := by
  have hα' : IsIntegral F' α := hα.tower_top
  have h1 : finrank F F⟮α⟯ = (minpoly F α).natDegree := adjoin.finrank hα
  have h2 : finrank F' F'⟮α⟯ = (minpoly F' α).natDegree := adjoin.finrank hα'
  have h3 : finrank F F' * finrank F' F'⟮α⟯ = finrank F F'⟮α⟯ := finrank_mul_finrank F F' F'⟮α⟯
  have hle : F⟮α⟯ ≤ (F'⟮α⟯).restrictScalars F :=
    adjoin_simple_le_iff.mpr (mem_adjoin_simple_self F' α)
  have h4 : finrank F F⟮α⟯ ∣ finrank F ((F'⟮α⟯).restrictScalars F) := finrank_dvd_of_le_right hle
  have h5 : finrank F ((F'⟮α⟯).restrictScalars F) = finrank F F'⟮α⟯ := rfl
  rw [← h1, ← h2, mul_comm, h3, ← h5]
  exact h4

/-- The `ℓ`-part of the degree survives a finite extension of degree prime to `ℓ` (paper line
1411: "Thus the `ℓ`-part of `(p - 1)/2` survives over `k`"). -/
theorem pow_dvd_natDegree_minpoly [FiniteDimensional F F'] {α : L} (hα : IsIntegral F α)
    {ℓ i : ℕ} (hℓ : ℓ.Prime) (hF : ¬ ℓ ∣ finrank F F') (h : ℓ ^ i ∣ (minpoly F α).natDegree) :
    ℓ ^ i ∣ (minpoly F' α).natDegree :=
  (Nat.Coprime.pow_left i ((Nat.Prime.coprime_iff_not_dvd hℓ).mpr hF)).dvd_of_dvd_mul_right
    (h.trans (natDegree_minpoly_dvd hα))

end Degree

/-- X, line 1411. The degree of any separable coordinate divides the size of the
joint orbit of the tuple in a normal extension. -/
theorem natDegree_minpoly_dvd_tuple_orbit {F L ι : Type*} [Field F] [Field L] [Algebra F L]
    [Normal F L] (v : ι → L) (i : ι) (h : IsSeparable F (v i)) :
    (minpoly F (v i)).natDegree ∣ (MulAction.orbit Gal(L/F) v).ncard := by
  classical
  have hr : MulAction.orbit Gal(L/F) (v i) = (minpoly F (v i)).rootSet L := by
    ext y
    exact (MulAction.mem_orbit_symm.trans isConjRoot_iff_orbitRel.symm).trans
      (isConjRoot_iff_mem_minpoly_rootSet h.isIntegral)
  have hs : MulAction.stabilizer Gal(L/F) v ≤ MulAction.stabilizer Gal(L/F) (v i) := by
    intro g hg
    exact congrFun (MulAction.mem_stabilizer_iff.mp hg) i
  have hd := Subgroup.index_dvd_of_le hs
  rw [MulAction.index_stabilizer, MulAction.index_stabilizer, hr,
    ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
    Polynomial.card_rootSet_eq_natDegree h (Normal.splits inferInstance (v i))] at hd
  exact hd

end ExoticS4.Characters
