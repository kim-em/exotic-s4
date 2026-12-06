module

public import ExoticS4.Paper.Characters.Trace
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# The trace of the braid axis (Lemma 3.1 of the paper)

Lemma 3.1 (paper lines 991–1007) concerns the restriction of an `SL₂` representation of
`π₁ E(K(p))` to the companion torus-knot group
`π₁ E(T(2, p)) = ⟨r, b_T | r^p = b_T² = f⟩` (equation (3.1), line 987):

> The restriction […] to the companion is either trivial or absolutely irreducible with `f = -I`
> and with `r` having eigenvalues `z, z⁻¹` for `z^p = -1`, `z ≠ -1`. Accordingly the squared
> trace of the braid axis is 4 in the first case, and in the second case lies in
> `{2 + ξ + ξ⁻¹ : ξ a primitive p-th root}`. The two sets are disjoint.

This file proves the algebraic half, which is the second and third sentences of the proof
(lines 1004–1007): for an irreducible pair `r, b ∈ SL₂(K)` with `r^p = b²`.

* `IsReduciblePair`: the two matrices have a common eigenvector.
* `companion_central`: on an irreducible pair, `r^p = b²` gives `r^p = -1`.
* `companion_active`: moreover `r` has an eigenvalue `z` with `z^p = -1`, `z ≠ -1`,
  `tr r = z + z⁻¹`, and `(tr r)² = 2 + ξ + ξ⁻¹` for the primitive `p`-th root of unity `ξ = z²`.
* `two_add_add_inv_ne_four`: the two sets of squared traces are disjoint.

Not formalised: the first sentence of the proof, that a *reducible* restriction to the companion
is trivial. It uses the topology of the satellite (the Seifert surface lifts to the infinite
cyclic cover, `μ_J = 1`, and `λ_J = μ_T` normally generates the companion group; lines
1000–1004), for which the groups of `E(L)` and `E(K(p))` would have to be presented.
-/

@[expose] public section

open Matrix

namespace ExoticS4.Characters

open SL2

local notation "SL₂" => Matrix.SpecialLinearGroup (Fin 2)

variable {K : Type*} [Field K]

local notation:1024 "↑ₘ" g:1024 => ((g : SL₂ K) : Matrix (Fin 2) (Fin 2) K)

/-- Two matrices form a reducible pair if they have a common eigenvector. -/
def IsReduciblePair (A B : Matrix (Fin 2) (Fin 2) K) : Prop :=
  ∃ v : Fin 2 → K, v ≠ 0 ∧ (∃ a : K, A *ᵥ v = a • v) ∧ ∃ c : K, B *ᵥ v = c • v

/-- Over an algebraically closed field every `2 × 2` matrix has an eigenvector. -/
theorem exists_eigenvector [IsAlgClosed K] (A : Matrix (Fin 2) (Fin 2) K) :
    ∃ (z : K) (v : Fin 2 → K), v ≠ 0 ∧ A *ᵥ v = z • v := by
  obtain ⟨z, hz⟩ := Module.End.exists_eigenvalue (Matrix.toLin' A)
  obtain ⟨v, hv⟩ := hz.exists_hasEigenvector
  exact ⟨z, v, hv.2, by simpa using hv.apply_eq_smul⟩

/-- A scalar matrix forms a reducible pair with every matrix. -/
theorem isReduciblePair_of_scalar_left [IsAlgClosed K] (a : K) (B : Matrix (Fin 2) (Fin 2) K) :
    IsReduciblePair (a • (1 : Matrix (Fin 2) (Fin 2) K)) B := by
  obtain ⟨z, v, hv, hz⟩ := exists_eigenvector B
  exact ⟨v, hv, ⟨a, by simp [Matrix.smul_mulVec]⟩, z, hz⟩

theorem isReduciblePair_of_scalar_right [IsAlgClosed K] (A : Matrix (Fin 2) (Fin 2) K) (a : K) :
    IsReduciblePair A (a • (1 : Matrix (Fin 2) (Fin 2) K)) := by
  obtain ⟨z, v, hv, hz⟩ := exists_eigenvector A
  exact ⟨v, hv, ⟨z, hz⟩, a, by simp [Matrix.smul_mulVec]⟩

/-- Schur's lemma for a pair of `2 × 2` matrices: a matrix commuting with both members of an
irreducible pair is scalar ("On an irreducible restriction the central element `f` is scalar",
paper line 1004). -/
theorem exists_eq_smul_one_of_commute [IsAlgClosed K] {A B f : Matrix (Fin 2) (Fin 2) K}
    (hirr : ¬ IsReduciblePair A B) (hA : Commute A f) (hB : Commute B f) :
    ∃ a : K, f = a • 1 := by
  by_contra hf
  push Not at hf
  obtain ⟨α, β, hα⟩ := exists_eq_smul_one_add_smul_of_commute hf hA
  obtain ⟨α', β', hα'⟩ := exists_eq_smul_one_add_smul_of_commute hf hB
  obtain ⟨z, v, hv, hz⟩ := exists_eigenvector f
  refine hirr ⟨v, hv, ⟨α + β * z, ?_⟩, α' + β' * z, ?_⟩
  · rw [hα, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, hz, one_mulVec]
    module
  · rw [hα', Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, hz, one_mulVec]
    module

/-- A scalar matrix of determinant one is `±1`. -/
theorem scalar_SL2 {a : K} {g : SL₂ K} (h : ↑ₘg = a • 1) : a = 1 ∨ a = -1 := by
  have hd := g.det_coe
  rw [h, det_smul, det_one, Fintype.card_fin, mul_one] at hd
  have : (a - 1) * (a + 1) = 0 := by linear_combination hd
  rcases mul_eq_zero.mp this with h1 | h1
  · exact Or.inl (by linear_combination h1)
  · exact Or.inr (by linear_combination h1)

/-- If `b² = 1` in `SL₂(K)` and `2 ≠ 0`, then `b` is scalar ("If `f = I`, the determinant-one
matrix `b_T` is scalar", paper line 1005). -/
theorem scalar_of_sq_eq_one (h2 : (2 : K) ≠ 0) {b : SL₂ K} (hb : ↑ₘb * ↑ₘb = 1) :
    ∃ a : K, ↑ₘb = a • 1 := by
  have h := coe_mul_self b
  rw [hb] at h
  have ht : tr b ≠ 0 := by
    intro h0
    rw [h0, zero_smul, zero_sub] at h
    have := congrFun (congrFun h 0) 0
    simp at this
    exact h2 (by linear_combination this)
  refine ⟨2 / tr b, ?_⟩
  have h' : tr b • ↑ₘb = (2 : K) • (1 : Matrix (Fin 2) (Fin 2) K) := by
    rw [two_smul]; exact (eq_sub_iff_add_eq.mp h).symm ▸ rfl
  calc ↑ₘb = (tr b)⁻¹ • (tr b • ↑ₘb) := by rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
    _ = (2 / tr b) • 1 := by rw [h', smul_smul, div_eq_inv_mul]

/-- **Lemma 3.1, the central element** (paper lines 1004–1005). For an irreducible pair
`r, b ∈ SL₂(K)` with `r^p = b²` over an algebraically closed field in which `2 ≠ 0`, the
central element `f = r^p = b²` is `-1`. -/
theorem companion_central [IsAlgClosed K] (h2 : (2 : K) ≠ 0) {r b : SL₂ K} {p : ℕ}
    (hrel : r ^ p = b ^ 2) (hirr : ¬ IsReduciblePair ↑ₘr ↑ₘb) : ↑ₘ(r ^ p) = -1 := by
  have hr : Commute ↑ₘr ↑ₘ(r ^ p) := by
    have : Commute r (r ^ p) := (Commute.refl r).pow_right p
    exact congrArg Subtype.val this.eq
  have hb : Commute ↑ₘb ↑ₘ(r ^ p) := by
    have : Commute b (r ^ p) := by rw [hrel]; exact (Commute.refl b).pow_right 2
    exact congrArg Subtype.val this.eq
  obtain ⟨a, ha⟩ := exists_eq_smul_one_of_commute hirr hr hb
  rcases scalar_SL2 ha with rfl | rfl
  · exfalso
    have hb2 : ↑ₘb * ↑ₘb = 1 := by
      rw [← SpecialLinearGroup.coe_mul, ← pow_two, ← hrel, ha, one_smul]
    obtain ⟨c, hc⟩ := scalar_of_sq_eq_one h2 hb2
    exact hirr (hc ▸ isReduciblePair_of_scalar_right _ c)
  · rw [ha, neg_smul, one_smul]

/-- A non-identity `p`-th root of unity, `p` prime, is primitive. -/
theorem isPrimitiveRoot_of_prime {ξ : K} {p : ℕ} (hp : p.Prime) (h1 : ξ ^ p = 1) (hne : ξ ≠ 1) :
    IsPrimitiveRoot ξ p := by
  have hd := orderOf_dvd_of_pow_eq_one h1
  rcases (Nat.dvd_prime hp).mp hd with h | h
  · exact (hne (orderOf_eq_one_iff.mp h)).elim
  · exact h ▸ IsPrimitiveRoot.orderOf ξ

/-- **Lemma 3.1, the active case** (paper lines 991–997, 1004–1007). Let `p` be an odd prime and
`K` an algebraically closed field in which `2p` is invertible. If `r, b ∈ SL₂(K)` satisfy the
torus-knot relation `r^p = b²` and form an irreducible pair, then `r^p = -1`, and `r` has an
eigenvalue `z` with `z^p = -1`, `z ≠ -1`, `tr r = z + z⁻¹`. The squared trace of the braid axis
`r` is `2 + ξ + ξ⁻¹` for the primitive `p`-th root of unity `ξ = z²`. -/
theorem companion_active [IsAlgClosed K] (h2 : (2 : K) ≠ 0) {p : ℕ} (hp : p.Prime)
    (hodd : Odd p) (hpK : (p : K) ≠ 0) {r b : SL₂ K} (hrel : r ^ p = b ^ 2)
    (hirr : ¬ IsReduciblePair ↑ₘr ↑ₘb) :
    ↑ₘ(r ^ p) = -1 ∧ ∃ z : K, z ^ p = -1 ∧ z ≠ -1 ∧ tr r = z + z⁻¹ ∧
      ∃ ξ : K, IsPrimitiveRoot ξ p ∧ tr r ^ 2 = 2 + ξ + ξ⁻¹ := by
  have hf := companion_central h2 hrel hirr
  refine ⟨hf, ?_⟩
  obtain ⟨z, v, hv, hz⟩ := exists_eigenvector ↑ₘr
  -- `z` is a root of the characteristic polynomial
  have hchar : z ^ 2 - tr r * z + 1 = 0 := by
    have h := congrArg (· *ᵥ v) (coe_mul_self r)
    simp only [← Matrix.mulVec_mulVec, hz, Matrix.mulVec_smul, Matrix.sub_mulVec,
      Matrix.smul_mulVec, one_mulVec] at h
    have h' : (z ^ 2 - tr r * z + 1) • v = 0 := by
      have : z • z • v = tr r • z • v - v := h
      rw [add_smul, sub_smul, one_smul, mul_smul, pow_two, mul_smul, this]
      abel
    exact (smul_eq_zero.mp h').resolve_right hv
  have hz0 : z ≠ 0 := by
    rintro rfl
    simp at hchar
  have htr : tr r = z + z⁻¹ := by
    field_simp
    linear_combination -hchar
  -- `z ^ p = -1`
  have hpow : ∀ n : ℕ, ↑ₘ(r ^ n) *ᵥ v = z ^ n • v := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, hz, Matrix.mulVec_smul, ih,
        smul_smul, pow_succ, mul_comm]
  have hzp : z ^ p = -1 := by
    have h := hpow p
    rw [hf, Matrix.neg_mulVec, one_mulVec] at h
    have h' : (z ^ p + 1) • v = 0 := by rw [add_smul, one_smul, ← h]; simp
    have := (smul_eq_zero.mp h').resolve_right hv
    linear_combination this
  -- `z ≠ -1`: otherwise `r = -1 + N` with `N² = 0` and `r ^ p = -1 + p N`
  have hzne : z ≠ -1 := by
    rintro rfl
    have ht : tr r = -2 := by rw [htr]; norm_num
    set N : Matrix (Fin 2) (Fin 2) K := ↑ₘr + 1 with hN
    have hNN : N * N = 0 := by
      have h := coe_mul_self r
      rw [ht] at h
      rw [hN, add_mul, mul_add, mul_one, one_mul, h]
      module
    have hrN : ↑ₘr = N - 1 := by rw [hN]; abel
    have hpowN : ∀ n : ℕ, (N - 1) ^ n = ((-1) ^ n : K) • (1 - (n : K) • N) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, ih, smul_mul_assoc, sub_mul, one_mul, smul_mul_assoc, mul_sub, mul_one, hNN]
        push_cast
        rw [pow_succ]
        module
    have h := hpowN p
    rw [← hrN, ← SpecialLinearGroup.coe_pow, hf, hodd.neg_one_pow] at h
    have hpN : (p : K) • N = 0 := by
      have : (-1 : Matrix (Fin 2) (Fin 2) K) = (-1 : K) • (1 - (p : K) • N) := h
      rw [neg_smul, one_smul, neg_inj] at this
      exact sub_eq_self.mp this.symm
    have hN0 : N = 0 := (smul_eq_zero.mp hpN).resolve_left hpK
    have hrs : ↑ₘr = (-1 : K) • (1 : Matrix (Fin 2) (Fin 2) K) := by
      rw [hrN, hN0]; simp
    exact hirr (hrs ▸ isReduciblePair_of_scalar_left (-1) _)
  refine ⟨z, hzp, hzne, htr, z ^ 2, ?_, ?_⟩
  · refine isPrimitiveRoot_of_prime hp ?_ ?_
    · rw [← pow_mul, mul_comm, pow_mul, hzp]; norm_num
    · intro h1
      have : (z - 1) * (z + 1) = 0 := by linear_combination h1
      rcases mul_eq_zero.mp this with h | h
      · have hz1 : z = 1 := by linear_combination h
        rw [hz1, one_pow] at hzp
        exact h2 (by linear_combination hzp)
      · exact hzne (by linear_combination h)
  · rw [htr]
    field_simp
    ring

/-- The two sets of squared traces of the braid axis are disjoint (paper line 998): for a
nontrivial root of unity `ξ`, `2 + ξ + ξ⁻¹ ≠ 4`. -/
theorem two_add_add_inv_ne_four {ξ : K} (h0 : ξ ≠ 0) (h1 : ξ ≠ 1) : 2 + ξ + ξ⁻¹ ≠ 4 := by
  intro h
  have : (ξ - 1) ^ 2 = 0 := by
    field_simp at h
    linear_combination h
  exact h1 (by linear_combination (pow_eq_zero_iff (by norm_num)).mp this)

/-- A trivial restriction has squared trace 4 on the braid axis (paper line 995). -/
theorem tr_one_sq : tr (1 : SL₂ K) ^ 2 = 4 := by
  rw [tr_one]; norm_num

end ExoticS4.Characters
