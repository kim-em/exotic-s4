/-
Support, local nilpotence and persistence: the commutative algebra behind the support
arguments of paper X, Sections 5 and 6 (Theorem 5.A and Lemma 6.6), and of Lemma F:5.1.
-/
module

public import Mathlib

/-!
# Support and local nilpotence

"Here the support of a module consists of the primes at which its ordinary localization is
nonzero" (X l.2064-2065; F l.2999-3000). This is Mathlib's `Module.support`. The lemmas here
are the algebraic steps of the proof of Theorem 5.A (X l.2032-2253) and of Lemma 6.6
(X l.3464-3530); `blueprint/sec5-6.md` explains where each is used.

* `mem_of_mem_support_of_locallyNilpotent`, `locallyNilpotent_iff_forall_mem_support`: "If the
  end actions on a Hom have locally nilpotent difference, the two values at such a point must
  agree" (X l.2067-2068).
* `support_subset_of_exact`: "A prime supporting the last term must support one of the first
  two" (X l.2236-2237).
* `locallyNilpotent_of_exact`, `locallyNilpotent_of_filtration`: persistence of a locally
  nilpotent difference through an exact triangle and through the bar length filtration.
* `exists_mem_of_subsingleton_localizedModule`: "Some `a`-denominator must vanish, since
  inverting all of them annihilates the inserted cofiber" (X l.3480-3481).
* `subsingleton_of_forall_exists_comap_le`: the two tests together make the module vanish
  (X l.2041-2043, 2240-2242).
* `two_mul_sq_eq_zero_of_belt`: the unipotent belt (X l.2105-2109).
* `exists_scale`: the scale that reveals a pole (X l.2176-2196).
* `eq_or_eq_inv_of_add_inv_eq`: an eigenvalue is determined by the trace up to inversion.
* `quasiIso_of_stages`: "Taking the union of width stages gives the asserted equivalence since
  bar chains use finite strings" (X l.2242-2243).
-/

@[expose] public section

namespace ExoticS4

open Module

section Support

variable {R : Type*} [CommRing R] {M N P : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

/-- An element acting locally nilpotently on a module lies in every prime of its support
(X l.2067-2068). -/
theorem mem_of_mem_support_of_locallyNilpotent {r : R}
    (hr : ∀ m : M, ∃ n : ℕ, r ^ n • m = 0) {p : PrimeSpectrum R}
    (hp : p ∈ Module.support R M) : r ∈ p.asIdeal := by
  obtain ⟨m, hm⟩ := Module.mem_support_iff_exists_annihilator.mp hp
  obtain ⟨n, hn⟩ := hr m
  refine p.isPrime.mem_of_pow_mem n (hm ?_)
  simpa [Submodule.mem_annihilator_span_singleton] using hn

/-- An element acts locally nilpotently if and only if it lies in every prime of the
support. In particular "the two values agree at every point of the support" is the same as
"the difference acts locally nilpotently", for modules that need not be finitely generated. -/
theorem locallyNilpotent_iff_forall_mem_support {r : R} :
    (∀ m : M, ∃ n : ℕ, r ^ n • m = 0) ↔ ∀ p ∈ Module.support R M, r ∈ p.asIdeal := by
  refine ⟨fun h p hp => mem_of_mem_support_of_locallyNilpotent h hp, fun h m => ?_⟩
  have hrad : r ∈ (Submodule.span R {m}).annihilator.radical := by
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro J ⟨hJ, hJp⟩
    exact h ⟨J, hJp⟩ (Module.mem_support_iff_exists_annihilator.mpr ⟨m, hJ⟩)
  obtain ⟨n, hn⟩ := hrad
  exact ⟨n, by simpa [Submodule.mem_annihilator_span_singleton] using hn⟩

/-- If `M → N → P` is exact at `N`, the support of `N` is contained in the union of the
supports of `M` and `P` (X l.2236-2237: "A prime supporting the last term must support one of
the first two", for the long exact sequence of a triangle). -/
theorem support_subset_of_exact (f : M →ₗ[R] N) (g : N →ₗ[R] P) (h : Function.Exact f g) :
    Module.support R N ⊆ Module.support R M ∪ Module.support R P := by
  intro p hp
  obtain ⟨n, hn⟩ := Module.mem_support_iff_exists_annihilator.mp hp
  by_cases hg : p ∈ Module.support R P
  · exact Or.inr hg
  left
  -- some `s ∉ p` kills `g n`, so `s • n` comes from `M`
  have hgn : ¬ (Submodule.span R {g n}).annihilator ≤ p.asIdeal := fun hle =>
    hg (Module.mem_support_iff_exists_annihilator.mpr ⟨g n, hle⟩)
  obtain ⟨s, hs, hsp⟩ := not_le_iff_exists_mem_notMem.mp hgn
  rw [Submodule.mem_annihilator_span_singleton] at hs
  obtain ⟨m, hm⟩ := (h (s • n)).mp (by rw [map_smul, hs])
  refine Module.mem_support_iff_exists_annihilator.mpr ⟨m, fun t ht => ?_⟩
  rw [Submodule.mem_annihilator_span_singleton] at ht
  have : t * s ∈ p.asIdeal := hn (by
    rw [Submodule.mem_annihilator_span_singleton, mul_smul, ← hm, ← map_smul, ht, map_zero])
  exact (p.isPrime.mem_or_mem this).resolve_right hsp

/-- **Persistence through a triangle.** If `M → N → P` is exact at `N` and `r` acts locally
nilpotently on `M` and on `P`, it acts locally nilpotently on `N`. -/
theorem locallyNilpotent_of_exact (f : M →ₗ[R] N) (g : N →ₗ[R] P) (h : Function.Exact f g)
    {r : R} (hM : ∀ m : M, ∃ n : ℕ, r ^ n • m = 0) (hP : ∀ x : P, ∃ n : ℕ, r ^ n • x = 0)
    (y : N) : ∃ n : ℕ, r ^ n • y = 0 := by
  obtain ⟨a, ha⟩ := hP (g y)
  obtain ⟨m, hm⟩ := (h (r ^ a • y)).mp (by rw [map_smul, ha])
  obtain ⟨b, hb⟩ := hM m
  exact ⟨b + a, by rw [pow_add, mul_smul, ← hm, ← map_smul, hb, map_zero]⟩

/-- **Persistence through an exhaustive filtration** (the last paragraph of the proof of
Lemma F:5.1, F l.3040-3047; X l.2076-2077: "every chain has finite length"). If `r` acts
locally nilpotently on `F 0` and on each quotient `F (n + 1) / F n` of an increasing
exhaustive filtration, it acts locally nilpotently. -/
theorem locallyNilpotent_of_filtration (F : ℕ → Submodule R M) (hF : ∀ x : M, ∃ n, x ∈ F n)
    {r : R} (h0 : ∀ x ∈ F 0, ∃ n : ℕ, r ^ n • x = 0)
    (hstep : ∀ n, ∀ x ∈ F (n + 1), ∃ a : ℕ, r ^ a • x ∈ F n) (x : M) :
    ∃ n : ℕ, r ^ n • x = 0 := by
  obtain ⟨n, hn⟩ := hF x
  induction n generalizing x with
  | zero => exact h0 x hn
  | succ n ih =>
    obtain ⟨a, ha⟩ := hstep n x hn
    obtain ⟨b, hb⟩ := ih _ ha
    exact ⟨b + a, by rw [pow_add, mul_smul, hb]⟩

/-- If inverting a multiplicative set kills a module, every prime of its support meets the
set (X l.3480-3481: "Some `a`-denominator must vanish, since inverting all of them annihilates
the inserted cofiber by the fraction formula"). -/
theorem exists_mem_of_subsingleton_localizedModule (T : Submonoid R)
    (h : Subsingleton (LocalizedModule T M)) {p : PrimeSpectrum R}
    (hp : p ∈ Module.support R M) : ∃ t ∈ T, t ∈ p.asIdeal := by
  obtain ⟨m, hm⟩ := Module.mem_support_iff_exists_annihilator.mp hp
  have h0 : LocalizedModule.mk m (1 : T) = LocalizedModule.mk (0 : M) (1 : T) :=
    Subsingleton.elim _ _
  obtain ⟨t, ht⟩ := LocalizedModule.mk_eq.mp h0
  refine ⟨t, t.property, hm ?_⟩
  rw [Submodule.mem_annihilator_span_singleton]
  have ht' : t • m = 0 := by simpa using ht
  exact ht' 

/-- **The two tests** (X l.2037-2043, 2240-2242). Let `M` be a module over the exterior symbol
ring `S`, and `S → S'` the symbol ring of a bar string. Suppose that every point `p` of the
support of `M` is a specialization of the restriction of a point `q` of `S'` ("common point",
Lemma F:5.1), and that some `θ` lies in each such `q` (the geometric test: the leading
coefficient is regular). If `θ` is a unit of `S'` (the categorical test, with "the inverse as a
symbol in the quotient", X l.2235), then `M = 0`.

The unit must be a unit of the ring whose primes are the common points. It is not enough that
`θ` acts invertibly on `M` and lies in every prime of the support of `M`: `M = k(θ)` over
`k[θ]` is a counterexample, with `(θ)` in its support. -/
theorem subsingleton_of_forall_exists_comap_le {S S' : Type*} [CommRing S] [CommRing S']
    (φ : S →+* S') {M : Type*} [AddCommGroup M] [Module S M] (θ : S') (hθ : IsUnit θ)
    (h : ∀ p ∈ Module.support S M, ∃ q : PrimeSpectrum S',
      q.asIdeal.comap φ ≤ p.asIdeal ∧ θ ∈ q.asIdeal) : Subsingleton M := by
  rw [← Module.support_eq_empty_iff (R := S), Set.eq_empty_iff_forall_notMem]
  intro p hp
  obtain ⟨q, -, hq⟩ := h p hp
  exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hq hθ)

end Support

section Belt

open Matrix

/-- **The unipotent belt** (X l.2105-2109). "If its projective image is nontrivial, lift it up
to sign to `1 + E₁₂`. Every complement word `b` then satisfies
`(tr b + r b₂₁)² = (tr b)²` (`r = 1, -1`). Adding the two equations gives `2 b₂₁² = 0`."
The hypotheses are the equalities of squared traces `p_{bα^{±1}} = p_b`. -/
theorem two_mul_sq_eq_zero_of_belt {R : Type*} [CommRing R] (b : Matrix (Fin 2) (Fin 2) R)
    (h1 : (b * !![1, 1; 0, 1]).trace ^ 2 = b.trace ^ 2)
    (h2 : (b * !![1, -1; 0, 1]).trace ^ 2 = b.trace ^ 2) : 2 * b 1 0 ^ 2 = 0 := by
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1 h2
  linear_combination h1 + h2

/-- An eigenvalue is determined by the trace up to inversion: this is what identifies the two
diagonalized peripheral representations in the realization step (X l.2132-2134). -/
theorem eq_or_eq_inv_of_add_inv_eq {K : Type*} [Field K] {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : a + a⁻¹ = b + b⁻¹) : b = a ∨ b = a⁻¹ := by
  have h' : (b - a) * (a * b - 1) = 0 := by
    field_simp at h
    linear_combination -h
  rcases mul_eq_zero.mp h' with h1 | h1
  · exact Or.inl (sub_eq_zero.mp h1)
  · exact Or.inr (eq_inv_of_mul_eq_one_right (by linear_combination h1))

end Belt

section Scale

/-- **The scale that reveals a pole** (X l.2186-2196). Given finitely many numerator
coefficients `a_l`, `l < d`, of valuations `v l > 0`, there is a slope `e > 0` (the minimum of
`v l / (d - l)`) such that after the substitution `s = bT`, `v(b) = e`, and division by `b^d`,
every coefficient `a_l b^{l - d}` is integral and at least one is a unit. -/
theorem exists_scale (d : ℕ) (s : Finset ℕ) (hs : s.Nonempty) (hd : ∀ l ∈ s, l < d)
    (v : ℕ → ℚ) (hv : ∀ l ∈ s, 0 < v l) :
    ∃ e : ℚ, 0 < e ∧ (∀ l ∈ s, 0 ≤ v l - (d - l) * e) ∧ ∃ l ∈ s, v l - (d - l) * e = 0 := by
  obtain ⟨l₀, hl₀, hmin⟩ := s.exists_min_image (fun l => v l / (d - l)) hs
  have hpos : ∀ l ∈ s, (0 : ℚ) < d - l := fun l hl => by
    have := hd l hl
    exact sub_pos.mpr (by exact_mod_cast this)
  refine ⟨v l₀ / (d - l₀), div_pos (hv l₀ hl₀) (hpos l₀ hl₀), fun l hl => ?_, l₀, hl₀, ?_⟩
  · have := hmin l hl
    rw [le_div_iff₀ (hpos l hl)] at this
    linarith
  · have := (hpos l₀ hl₀).ne'
    field_simp
    ring

end Scale

section Stages

variable {R : Type*} [Ring R] {V : Type*} [AddCommGroup V] [Module R V]

/-- **The union of the width stages** (X l.2242-2243: "Taking the union of width stages gives
the asserted equivalence since bar chains use finite strings"). Let `F n` be an increasing
exhaustive sequence of subcomplexes of `(V, d)` such that each inclusion `F n ⊆ F (n + 1)` is a
quasi-isomorphism (`hinj`: injective on cohomology; `hsurj`: surjective on cohomology). Then
`F 0 ⊆ V` is a quasi-isomorphism, in the same elementwise form. -/
theorem quasiIso_of_stages (d : V →ₗ[R] V) (F : ℕ → Submodule R V) (hmono : Monotone F)
    (hF : ∀ x : V, ∃ n, x ∈ F n)
    (hinj : ∀ n, ∀ x ∈ F n, ∀ y ∈ F (n + 1), d y = x → ∃ y' ∈ F n, d y' = x)
    (hsurj : ∀ n, ∀ x ∈ F (n + 1), d x = 0 →
      ∃ x' ∈ F n, ∃ y ∈ F (n + 1), d x' = 0 ∧ x - x' = d y) :
    (∀ x ∈ F 0, ∀ y : V, d y = x → ∃ y' ∈ F 0, d y' = x) ∧
      ∀ x : V, d x = 0 → ∃ x' ∈ F 0, ∃ y : V, d x' = 0 ∧ x - x' = d y := by
  constructor
  · intro x hx y hy
    obtain ⟨n, hn⟩ := hF y
    induction n generalizing y with
    | zero => exact ⟨y, hn, hy⟩
    | succ n ih =>
      obtain ⟨y', hy', h⟩ := hinj n x (hmono (Nat.zero_le n) hx) y hn hy
      exact ih y' h hy'
  · intro x hx
    obtain ⟨n, hn⟩ := hF x
    induction n generalizing x with
    | zero => exact ⟨x, hn, 0, hx, by simp⟩
    | succ n ih =>
      obtain ⟨x₁, hx₁, y₁, -, hd₁, h₁⟩ := hsurj n x hn hx
      obtain ⟨x', hx', y, hd', h⟩ := ih x₁ hd₁ hx₁
      exact ⟨x', hx', y₁ + y, hd', by rw [map_add, ← h₁, ← h]; abel⟩

end Stages

end ExoticS4
