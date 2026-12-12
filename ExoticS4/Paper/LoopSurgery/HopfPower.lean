/-
Paper F, Lemma 6.5, last clause: positive power maps on the charge-zero Hopf factor.
-/
module

public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.RingTheory.Bialgebra.Convolution
public import Mathlib.RingTheory.Bialgebra.Equiv
public import Mathlib.RingTheory.PowerSeries.Binomial
public import Mathlib.RingTheory.PowerSeries.Trunc

/-!
# Power maps on a conilpotent commutative cocommutative bialgebra (F l.≈3888-3893)

Lemma 6.5 of paper F ends with: "For each positive integer `d` the `d`th power on the abelian
group functor represented by `H` induces an automorphism of `H`" (F l.≈3891-3893). Here `H` is
the charge-zero factor of the meridian sphere algebra, a commutative and cocommutative Hopf
algebra over a field `k` of characteristic zero.

The `d`th power on the group functor represented by `H` is the `d`th convolution power
`id^{*d} = μ^{(d)} ∘ Δ^{(d)}` of the identity of `H`. The proof (paragraph "Inverting the power
maps", F l.≈3980-4013) puts `J = id − ηε` and inverts `id^{*d} = (ηε + J)^{*d}` by the binomial
series `Ψ_{1/d} = ∑_j binom(1/d, j) J^{*j}`, which terminates on each element.

This file formalizes this argument for a commutative cocommutative bialgebra `H` over a field
`k` of characteristic zero (a Hopf algebra is in particular a bialgebra).

* `powerMap k H d` is the `d`th convolution power of the identity, as a bialgebra endomorphism
  (Mathlib's convolution monoid of bialgebra maps out of a cocommutative bialgebra into a
  commutative one), and `toConv_powerMap` identifies it with `(ηε + J)^{*d}`.
* `powerMap_binomialSum` and `binomialSum_powerMap` show that, at an element `x` killed by
  `J^{*n}` for all `n ≥ N`, the partial sum `∑_{j<N} binom(1/d, j) J^{*j}` inverts `powerMap`
  on both sides.
* `powerMap_bijective`, `powerBialgEquiv` and `powerBialgEquiv_symm_apply`: if every element is
  killed by all sufficiently high convolution powers of `J`, then for `d > 0` the power map is a
  bialgebra automorphism of `H`, whose inverse is given by the terminating binomial series.

The proof avoids rational powers `Ψ_s`. For a fixed truncation degree `N`, write `q` for the
truncation of the binomial series `(1 + X)^{1/d}` below degree `N`. Then
`q((1 + X)^d − 1) ≡ 1 + X` modulo `X^N` (`X_pow_dvd_invBinomialPoly_comp_sub`). Pre- and
post-composition with the bialgebra map `id^{*d}` are endomorphisms of the convolution algebra
sending `J` to `(1 + J)^d − 1`, so both composites of `id^{*d}` with `q(J)` equal
`q((1 + J)^d − 1) = id + J^{*N} * (…)`, which is the identity on `x`.

**Scope.** Not formalized here: the Hopf algebra structure on the meridian sphere algebra `E`,
the identification `E = k[t, t⁻¹] ⊗ H` (F l.≈3889-3923), and the degree bounds
`H^{h,q} = 0` for `h > 0` or `h = 0, q > 0` and `H^{0,0} = k` (F l.≈3924-3979), from which
the paper deduces conilpotence of `H` and hence the termination of the binomial series. Here
this termination is the hypothesis: every element of `H` is killed by `J^{*n}` for all
sufficiently large `n` (F l.≈4006-4007: "only finitely many terms act on a given element").
-/

@[expose] public section

namespace ExoticS4.LoopSurgery

open Polynomial WithConv

/-! ### The truncated binomial series `(1 + X)^{1/d}` -/

section Binomial

variable {k : Type*} [Field k] [CharZero k]

/-- The binomial coefficient `binom(1/d, j)`, as an element of `k` (F l.≈4001). -/
noncomputable def invBinomialCoeff (d j : ℕ) : k := Ring.choose ((d : ℚ)⁻¹) j • (1 : k)

/-- The truncation below degree `N` of the binomial series `(1 + X)^{1/d}`, the polynomial
`∑_{j<N} binom(1/d, j) X^j`. -/
noncomputable def invBinomialPoly (d N : ℕ) : k[X] :=
  PowerSeries.trunc N (PowerSeries.binomialSeries k ((d : ℚ)⁻¹))

/-- The coefficients of the truncated binomial series. -/
lemma coeff_invBinomialPoly (d N j : ℕ) :
    (invBinomialPoly (k := k) d N).coeff j = if j < N then invBinomialCoeff d j else 0 := by
  simp [invBinomialPoly, invBinomialCoeff, PowerSeries.coeff_trunc]

/-- Powers of binomial series: `((1 + X)^r)^n = (1 + X)^{n r}`. -/
lemma binomialSeries_pow (r : ℚ) (n : ℕ) :
    PowerSeries.binomialSeries k r ^ n = PowerSeries.binomialSeries k ((n : ℚ) * r) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, ← PowerSeries.binomialSeries_add, Nat.cast_succ, add_one_mul]

/-- The `d`th power of the truncated series `(1 + X)^{1/d}` is `1 + X` modulo `X^N`. -/
lemma X_pow_dvd_invBinomialPoly_pow_sub {d : ℕ} (hd : d ≠ 0) (N : ℕ) :
    (X : k[X]) ^ N ∣ invBinomialPoly d N ^ d - (1 + X) := by
  have key : PowerSeries.trunc N ((invBinomialPoly (k := k) d N : PowerSeries k) ^ d) =
      PowerSeries.trunc N (1 + PowerSeries.X) := by
    rw [invBinomialPoly, PowerSeries.trunc_trunc_pow, binomialSeries_pow,
      mul_inv_cancel₀ (by exact_mod_cast hd)]
    simpa using congrArg (PowerSeries.trunc N) (PowerSeries.binomialSeries_nat (A := k)
      (R := ℚ) 1)
  rw [X_pow_dvd_iff]
  intro m hm
  have h1 : ((invBinomialPoly (k := k) d N ^ d : k[X]) : PowerSeries k) =
      (invBinomialPoly (k := k) d N : PowerSeries k) ^ d := by norm_cast
  have h2 : ((1 + X : k[X]) : PowerSeries k) = 1 + PowerSeries.X := by simp
  rw [coeff_sub, sub_eq_zero, ← Polynomial.coeff_coe, ← Polynomial.coeff_coe (1 + X), h1, h2]
  simpa [PowerSeries.coeff_trunc, hm] using congrArg (fun p => p.coeff m) key

/-- Uniqueness of `d`th roots with constant term `1` modulo `X^N`, in characteristic zero. -/
lemma X_pow_dvd_sub_of_X_pow_dvd_pow_sub {a b : k[X]} {d N : ℕ} (hd : d ≠ 0)
    (ha : a.eval 0 = 1) (hb : b.eval 0 = 1) (h : X ^ N ∣ a ^ d - b ^ d) : X ^ N ∣ a - b := by
  rw [← geom_sum₂_mul] at h
  refine Polynomial.prime_X.pow_dvd_of_dvd_mul_left N ?_ h
  rw [X_dvd_iff, coeff_zero_eq_eval_zero, eval_finsetSum]
  simp [ha, hb, hd]

/-- The truncated series `q = (1 + X)^{1/d}` inverts `X ↦ (1 + X)^d − 1` modulo `X^N`:
`q((1 + X)^d − 1) ≡ 1 + X`. -/
lemma X_pow_dvd_invBinomialPoly_comp_sub {d : ℕ} (hd : d ≠ 0) (N : ℕ) :
    (X : k[X]) ^ N ∣ (invBinomialPoly d N).comp ((1 + X) ^ d - 1) - (1 + X) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  set f : k[X] := (1 + X) ^ d - 1 with hf_def
  have hf : X ∣ f := by rw [X_dvd_iff, coeff_zero_eq_eval_zero]; simp [f]
  have h1f : 1 + f = (1 + X) ^ d := by rw [hf_def]; ring
  obtain ⟨r, hr⟩ := X_pow_dvd_invBinomialPoly_pow_sub (k := k) hd N
  refine X_pow_dvd_sub_of_X_pow_dvd_pow_sub hd ?_ (by simp) ?_
  · have hf0 : f.eval 0 = 0 := by simp [f]
    rw [eval_comp, hf0, ← coeff_zero_eq_eval_zero, coeff_invBinomialPoly]
    simp [hN, invBinomialCoeff]
  · have hq : invBinomialPoly d N ^ d = X ^ N * r + (1 + X) := sub_eq_iff_eq_add.mp hr
    have : (invBinomialPoly d N).comp f ^ d = (1 + X) ^ d + f ^ N * r.comp f := by
      rw [← pow_comp, hq, add_comp, mul_comp, X_pow_comp, add_comp, one_comp, X_comp, h1f,
        add_comm]
    rw [this, add_sub_cancel_left]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hf N) _

end Binomial

/-! ### Power maps on the bialgebra -/

section PowerMap

variable (k H : Type*) [Field k] [CommRing H] [Bialgebra k H] [Coalgebra.IsCocomm k H]

/-- The projection `J = id − ηε` of `H` onto its augmentation ideal, as an element of the
convolution algebra of linear endomorphisms of `H` (F l.≈3994). -/
noncomputable def augmentationProjection : WithConv (H →ₗ[k] H) := toConv LinearMap.id - 1

/-- The `d`th power on the group functor represented by `H`: the `d`th convolution power
`id^{*d}` of the identity, a bialgebra endomorphism of `H` (F l.≈3891-3893, 4002). -/
noncomputable def powerMap (d : ℕ) : H →ₐc[k] H := (toConv (BialgHom.id k H) ^ d).ofConv

/-- The power map is `(ηε + J)^{*d}` in the convolution algebra (F l.≈4002). -/
lemma toConv_powerMap (d : ℕ) :
    toConv (powerMap k H d : H →ₗ[k] H) = (1 + augmentationProjection k H) ^ d := by
  rw [augmentationProjection, add_sub_cancel]
  exact BialgHom.toLinearMap_convPow _ d

variable {k H}

omit [Coalgebra.IsCocomm k H] in
/-- A polynomial in `J` divisible by `X^N` vanishes at every element killed by `J^{*n}` for all
`n ≥ N`. -/
lemma aeval_augmentationProjection_apply_eq_zero {p : k[X]} {N : ℕ} (hp : X ^ N ∣ p) {x : H}
    (hx : ∀ n, N ≤ n → (augmentationProjection k H ^ n) x = 0) :
    (aeval (augmentationProjection k H) p) x = 0 := by
  rw [aeval_eq_sum_range]
  change (ofConv (∑ i ∈ Finset.range (p.natDegree + 1),
    p.coeff i • augmentationProjection k H ^ i)) x = 0
  rw [ofConv_sum, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [ofConv_smul, LinearMap.smul_apply]
  by_cases hi : i < N
  · rw [X_pow_dvd_iff.mp hp i hi, zero_smul]
  · rw [show (ofConv (augmentationProjection k H ^ i)) x = 0 from hx i (not_lt.mp hi), smul_zero]

omit [Coalgebra.IsCocomm k H] in
/-- A polynomial in `J` congruent to `1 + X` modulo `X^N` acts as the identity on every element
killed by `J^{*n}` for all `n ≥ N`. -/
lemma aeval_augmentationProjection_apply_eq_self {p : k[X]} {N : ℕ} (hp : X ^ N ∣ p - (1 + X))
    {x : H} (hx : ∀ n, N ≤ n → (augmentationProjection k H ^ n) x = 0) :
    (aeval (augmentationProjection k H) p) x = x := by
  have hsplit : aeval (augmentationProjection k H) p =
      toConv LinearMap.id + aeval (augmentationProjection k H) (p - (1 + X)) := by
    rw [map_sub, map_add, map_one, aeval_X, augmentationProjection]
    abel
  rw [hsplit, show ∀ f g : WithConv (H →ₗ[k] H), (f + g) x = f x + g x from fun _ _ => rfl,
    aeval_augmentationProjection_apply_eq_zero hp hx, add_zero]
  rfl

variable {d N : ℕ} {x : H}

/-- Post-composition with the power map sends `q(J)` to `q((1 + J)^d − 1)`. -/
private lemma convPostcomp_aeval (q : k[X]) :
    AlgHom.convPostcomp (powerMap k H d : H →ₐ[k] H) (aeval (augmentationProjection k H) q) =
      aeval (augmentationProjection k H) (q.comp ((1 + X) ^ d - 1)) := by
  rw [← aeval_algHom_apply, aeval_comp]
  congr 1
  have h : AlgHom.convPostcomp (powerMap k H d : H →ₐ[k] H) (toConv LinearMap.id) =
      toConv (powerMap k H d : H →ₗ[k] H) := rfl
  rw [augmentationProjection, map_sub, map_one, h, toConv_powerMap]
  simp [augmentationProjection]

/-- Pre-composition with the power map sends `q(J)` to `q((1 + J)^d − 1)`. -/
private lemma convPrecomp_aeval (q : k[X]) :
    CoalgHom.convPrecomp (powerMap k H d).toCoalgHom (aeval (augmentationProjection k H) q) =
      aeval (augmentationProjection k H) (q.comp ((1 + X) ^ d - 1)) := by
  rw [← aeval_algHom_apply, aeval_comp]
  congr 1
  have h : CoalgHom.convPrecomp (powerMap k H d).toCoalgHom (toConv LinearMap.id) =
      toConv (powerMap k H d : H →ₗ[k] H) := rfl
  rw [augmentationProjection, map_sub, map_one, h, toConv_powerMap]
  simp [augmentationProjection]

variable [CharZero k]

omit [Coalgebra.IsCocomm k H] in
/-- The partial sum `∑_{j<N} binom(1/d, j) J^{*j}` of the binomial series `Ψ_{1/d}`, evaluated
at an element. -/
lemma aeval_invBinomialPoly_apply (d N : ℕ) (x : H) :
    (aeval (augmentationProjection k H) (invBinomialPoly (k := k) d N)) x =
      ∑ j ∈ Finset.range N, invBinomialCoeff (k := k) d j • (augmentationProjection k H ^ j) x := by
  rcases N with _ | N
  · simp [invBinomialPoly]
  rw [aeval_eq_sum_range' (show (invBinomialPoly (k := k) d (N + 1)).natDegree < N + 1 from
    PowerSeries.natDegree_trunc_lt _ N)]
  change (ofConv (∑ i ∈ Finset.range (N + 1),
    (invBinomialPoly (k := k) d (N + 1)).coeff i • augmentationProjection k H ^ i)) x = _
  rw [ofConv_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [ofConv_smul, LinearMap.smul_apply, coeff_invBinomialPoly]
  simp [Finset.mem_range.mp hj]

/-- At an element killed by `J^{*n}` for all `n ≥ N`, the power map inverts the partial binomial
sum: `id^{*d}(∑_{j<N} binom(1/d, j) J^{*j}(x)) = x` (F l.≈4012-4013). -/
theorem powerMap_binomialSum (hd : d ≠ 0)
    (hx : ∀ n, N ≤ n → (augmentationProjection k H ^ n) x = 0) :
    powerMap k H d (∑ j ∈ Finset.range N,
      invBinomialCoeff (k := k) d j • (augmentationProjection k H ^ j) x) = x := by
  rw [← aeval_invBinomialPoly_apply]
  have h := congrArg (fun f : WithConv (H →ₗ[k] H) => f x)
    (convPostcomp_aeval (d := d) (invBinomialPoly (k := k) d N))
  exact h.trans
    (aeval_augmentationProjection_apply_eq_self (X_pow_dvd_invBinomialPoly_comp_sub hd N) hx)

/-- At an element killed by `J^{*n}` for all `n ≥ N`, the partial binomial sum inverts the power
map: `∑_{j<N} binom(1/d, j) J^{*j}(id^{*d}(x)) = x` (F l.≈4012-4013). -/
theorem binomialSum_powerMap (hd : d ≠ 0)
    (hx : ∀ n, N ≤ n → (augmentationProjection k H ^ n) x = 0) :
    ∑ j ∈ Finset.range N,
      invBinomialCoeff (k := k) d j • (augmentationProjection k H ^ j) (powerMap k H d x) = x := by
  rw [← aeval_invBinomialPoly_apply]
  have h := congrArg (fun f : WithConv (H →ₗ[k] H) => f x)
    (convPrecomp_aeval (d := d) (invBinomialPoly (k := k) d N))
  exact h.trans
    (aeval_augmentationProjection_apply_eq_self (X_pow_dvd_invBinomialPoly_comp_sub hd N) hx)

/-- If every element of `H` is killed by all sufficiently high convolution powers of
`J = id − ηε`, then for `d > 0` the `d`th power map `id^{*d}` is bijective (F l.≈3891-3893). -/
theorem powerMap_bijective (hd : d ≠ 0)
    (hnil : ∀ x : H, ∃ N, ∀ n, N ≤ n → (augmentationProjection k H ^ n) x = 0) :
    Function.Bijective (powerMap k H d) := by
  refine ⟨fun x y hxy => ?_, fun x => ?_⟩
  · obtain ⟨Nx, hx⟩ := hnil x
    obtain ⟨Ny, hy⟩ := hnil y
    rw [← binomialSum_powerMap (N := max Nx Ny) hd fun n hn => hx n (le_of_max_le_left hn),
      ← binomialSum_powerMap (N := max Nx Ny) hd fun n hn => hy n (le_of_max_le_right hn), hxy]
  · obtain ⟨N, hx⟩ := hnil x
    exact ⟨_, powerMap_binomialSum hd hx⟩

/-- Lemma 6.5 of paper F, last clause (F l.≈3891-3893): for `d > 0` the `d`th power on the group
functor represented by `H` is a bialgebra automorphism of `H`, provided every element of `H` is
killed by all sufficiently high convolution powers of `J = id − ηε`. -/
noncomputable def powerBialgEquiv (hd : d ≠ 0)
    (hnil : ∀ x : H, ∃ N, ∀ n, N ≤ n → (augmentationProjection k H ^ n) x = 0) :
    H ≃ₐc[k] H :=
  BialgEquiv.ofBijective (powerMap k H d) (powerMap_bijective hd hnil)

/-- The automorphism `powerBialgEquiv` is the power map. -/
@[simp]
lemma powerBialgEquiv_apply (hd : d ≠ 0)
    (hnil : ∀ x : H, ∃ N, ∀ n, N ≤ n → (augmentationProjection k H ^ n) x = 0) (x : H) :
    powerBialgEquiv hd hnil x = powerMap k H d x := rfl

/-- The inverse of the power map is the terminating binomial series `Ψ_{1/d}`: on each element
`x` it is `∑_{j<M} binom(1/d, j) J^{*j}(x)` for all sufficiently large `M` (F l.≈3999-4013). -/
theorem powerBialgEquiv_symm_apply (hd : d ≠ 0)
    (hnil : ∀ x : H, ∃ N, ∀ n, N ≤ n → (augmentationProjection k H ^ n) x = 0) (x : H) :
    ∃ N, ∀ M, N ≤ M → (powerBialgEquiv hd hnil).symm x =
      ∑ j ∈ Finset.range M, invBinomialCoeff (k := k) d j • (augmentationProjection k H ^ j) x := by
  obtain ⟨N, hx⟩ := hnil x
  refine ⟨N, fun M hM => ?_⟩
  conv_lhs => rw [← powerMap_binomialSum (N := M) (x := x) hd fun n hn => hx n (le_trans hM hn)]
  exact (powerBialgEquiv hd hnil).symm_apply_apply _

end PowerMap

end ExoticS4.LoopSurgery
