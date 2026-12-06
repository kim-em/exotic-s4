module

public import ExoticS4.Paper.Characters.Trace

/-!
# The double-twist character curve (Section 3.2 of the paper)

This file formalises the algebra of Section 3.2 of "Exotic four-spheres detected by Khovanov
homology" (lines 1035–1066 and 1103–1107): the identities (3.2), the relation (3.3) and its
rewriting (3.4) for the double-twist knots `D(n)` (which the paper identifies with `J(4, 2n)` of
Macasieb–Petersen–van Luijk).

Setting: `u, v ∈ SL₂` with `tr u = tr v = c`, and
`w = (v u⁻¹)² (v⁻¹ u)² = [u, (u⁻¹ v)²]`. Put `t = tr (u v⁻¹)`, `s = tr w`,
`d₀ = (t - 2)(t + 2 - c²)`. The knot group of `D(n)` is `⟨u, v | wⁿ u w⁻ⁿ = v⟩`.

Main statements:

* `DoubleTwist.w_eq_commutator`: `(v u⁻¹)² (v⁻¹ u)² = [u, (u⁻¹ v)²]` (line 1037).
* `DoubleTwist.trace_commutator_eq`: `tr [u, v] - 2 = d₀` (line 1048).
* `DoubleTwist.coe_w`: `w = (2t - t³) vu + c t (t - 1)(u + v) + (1 - t²) I` (line 1052).
* `DoubleTwist.tr_w`: `s = 2 + t² d₀`, the first half of (3.2).
* `DoubleTwist.w_mul_sub_mul_w`: `w u - v w = (1 - t (t - 1)(t + 2 - c²)) (u - v)`, the second
  half of (3.2).
* `DoubleTwist.relator_iff`: over a field and for `u ≠ v`, the relator `wⁿ u w⁻ⁿ = v` is
  equivalent to (3.3), `S_{n-2}(s) = S_{n-1}(s) (1 - t (t - 1)(t + 2 - c²))`.
* `DoubleTwist.S_eval_ne_zero`, `DoubleTwist.t_ne_zero`, `DoubleTwist.s_ne_two`: at a solution
  with `d₀ ≠ 0`, `S_{n-1}(s) ≠ 0`, `t ≠ 0` and `s ≠ 2` (lines 1055–1057).
* `DoubleTwist.curve_of_relation`, `DoubleTwist.relation_of_curve`: the equivalence of
  (3.2)–(3.3) with (3.4).
* `DoubleTwist.exists_pair`, `DoubleTwist.exists_representation`: the diagonal-basis
  construction of matrices from a point of the curve (lines 1062–1066).
* `DoubleTwist.limit_point`: at `s = 2`, `t = 2` the relation (3.3) gives `2n (4 - c²) = 1`,
  i.e. `c² = 4 - 1/(2n)` (line 1106).

`DoubleTwistCurve` uses the squarefree discriminant to rule out nonconstant rational families.
`DoubleTwistGenericRepresentation` proves generic nonvanishing of the longitude parameter.
`TwoPrimeCharacters` uses the formal branch at `limit_point` to prove joint density as the
two primes vary.
-/

@[expose] public section

open Matrix Polynomial

namespace ExoticS4.Characters.DoubleTwist

open ExoticS4.Characters.SL2 Matrix.SpecialLinearGroup

local notation "SL₂" => Matrix.SpecialLinearGroup (Fin 2)

variable {R : Type*} [CommRing R]

local notation:1024 "↑ₘ" g:1024 => ((g : SL₂ R) : Matrix (Fin 2) (Fin 2) R)

/-- The word `w = (v u⁻¹)² (v⁻¹ u)²` of the paper (line 1037), which represents `λ_J` up to
conjugacy and inversion. -/
def w {G : Type*} [Group G] (u v : G) : G := (v * u⁻¹) ^ 2 * (v⁻¹ * u) ^ 2

/-- `w = [u, (u⁻¹ v)²]` (paper line 1037). -/
theorem w_eq_commutator {G : Type*} [Group G] (u v : G) :
    w u v = u * (u⁻¹ * v) ^ 2 * u⁻¹ * ((u⁻¹ * v) ^ 2)⁻¹ := by
  simp only [w, pow_two, mul_inv_rev, inv_inv]; group

/-- The matrix computation behind (3.2), isolated from the group theory. -/
private theorem key {U V P Q : Matrix (Fin 2) (Fin 2) R} {c t : R}
    (hVU : V * U * (V * U) = (c ^ 2 - t) • (V * U) - 1)
    (hU : U * U = c • U - 1) (hV : V * V = c • V - 1)
    (hP : P = c • V - V * U) (hQ : Q = c • U - V * U)
    (hP2 : P * P = t • P - 1) (hQ2 : Q * Q = t • Q - 1) :
    P * P * (Q * Q) =
      (2 * t - t ^ 3) • (V * U) + (c * t * (t - 1)) • (U + V) + (1 - t ^ 2) • 1 := by
  have e1 : V * U * U = c • (V * U) - V := by
    rw [mul_assoc, hU, mul_sub, Matrix.mul_smul, mul_one]
  have e2 : V * (V * U) = c • (V * U) - U := by
    rw [← mul_assoc, hV, sub_mul, Matrix.smul_mul, one_mul]
  have hPQ : P * Q = (-t) • (V * U) + c • (U + V) - 1 := by
    rw [hP, hQ]
    have : (c • V - V * U) * (c • U - V * U) =
        (c * c) • (V * U) - c • (V * (V * U)) - c • (V * U * U) + V * U * (V * U) := by
      simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      abel
    rw [this, e1, e2, hVU]
    module
  have : (t • P - 1) * (t • Q - 1) = (t * t) • (P * Q) - t • P - t • Q + 1 := by
    simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_one, one_mul]
    abel
  rw [hP2, hQ2, this, hPQ, hP, hQ]
  module

section

variable {u v : SL₂ R} {c : R} (hu : tr u = c) (hv : tr v = c)
include hu hv

theorem tr_mul_eq : tr (v * u) = c ^ 2 - tr (u * v⁻¹) := by
  rw [tr_mul_inv, hu, hv, tr_mul_comm]; ring

/-- `tr [u, v] - 2 = d₀ = (t - 2)(t + 2 - c²)` (paper line 1048). -/
theorem trace_commutator_eq :
    tr (u * v * u⁻¹ * v⁻¹) - 2 = (tr (u * v⁻¹) - 2) * (tr (u * v⁻¹) + 2 - c ^ 2) := by
  rw [trace_commutator, tr_mul_comm, tr_mul_eq hu hv, hu, hv]; ring

/-- The formula `w = (2t - t³) vu + c t (t - 1)(u + v) + (1 - t²) I` (paper line 1052). -/
theorem coe_w :
    ↑ₘ(w u v) = (2 * tr (u * v⁻¹) - tr (u * v⁻¹) ^ 3) • (↑ₘv * ↑ₘu)
      + (c * tr (u * v⁻¹) * (tr (u * v⁻¹) - 1)) • (↑ₘu + ↑ₘv) + (1 - tr (u * v⁻¹) ^ 2) • 1 := by
  have hVU : ↑ₘv * ↑ₘu * (↑ₘv * ↑ₘu) = (c ^ 2 - tr (u * v⁻¹)) • (↑ₘv * ↑ₘu) - 1 := by
    rw [← coe_mul, coe_mul_self, tr_mul_eq hu hv]
  have hU := coe_mul_self u
  have hV := coe_mul_self v
  rw [hu] at hU
  rw [hv] at hV
  have hP : ↑ₘ(v * u⁻¹) = c • ↑ₘv - ↑ₘv * ↑ₘu := by
    rw [coe_mul, coe_inv_eq, hu, mul_sub, Matrix.mul_smul, mul_one]
  have hQ : ↑ₘ(v⁻¹ * u) = c • ↑ₘu - ↑ₘv * ↑ₘu := by
    rw [coe_mul, coe_inv_eq, hv, sub_mul, Matrix.smul_mul, one_mul]
  have hP2 := coe_mul_self (v * u⁻¹)
  have hQ2 := coe_mul_self (v⁻¹ * u)
  have htP : tr (v * u⁻¹) = tr (u * v⁻¹) := by rw [tr_mul_inv, tr_mul_inv, tr_mul_comm]; ring
  have htQ : tr (v⁻¹ * u) = tr (u * v⁻¹) := by rw [tr_mul_comm]
  rw [htP] at hP2
  rw [htQ] at hQ2
  rw [w, coe_mul, pow_two, pow_two, coe_mul, coe_mul (v⁻¹ * u)]
  exact key hVU hU hV hP hQ hP2 hQ2

/-- First half of (3.2): `s = 2 + t² d₀` with `d₀ = (t - 2)(t + 2 - c²)`. -/
theorem tr_w :
    tr (w u v) = 2 + tr (u * v⁻¹) ^ 2 * ((tr (u * v⁻¹) - 2) * (tr (u * v⁻¹) + 2 - c ^ 2)) := by
  have h := tr_mul_eq hu hv
  simp only [tr] at h hu hv ⊢
  rw [coe_w hu hv]
  simp only [trace_add, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul, ← coe_mul, h, hu, hv]
  push_cast
  ring

/-- Second half of (3.2): `w u - v w = (1 - t (t - 1)(t + 2 - c²)) (u - v)`. -/
theorem w_mul_sub_mul_w :
    ↑ₘ(w u v) * ↑ₘu - ↑ₘv * ↑ₘ(w u v) =
      (1 - tr (u * v⁻¹) * (tr (u * v⁻¹) - 1) * (tr (u * v⁻¹) + 2 - c ^ 2)) • (↑ₘu - ↑ₘv) := by
  have hU := coe_mul_self u
  have hV := coe_mul_self v
  rw [hu] at hU
  rw [hv] at hV
  have e1 : ↑ₘv * ↑ₘu * ↑ₘu = c • (↑ₘv * ↑ₘu) - ↑ₘv := by
    rw [mul_assoc, hU, mul_sub, Matrix.mul_smul, mul_one]
  have e2 : ↑ₘv * (↑ₘv * ↑ₘu) = c • (↑ₘv * ↑ₘu) - ↑ₘu := by
    rw [← mul_assoc, hV, sub_mul, Matrix.smul_mul, one_mul]
  rw [coe_w hu hv]
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, e1, e2, hU, hV]
  module

end

/-! ### The relator and equation (3.3) -/

section Field

variable {K : Type*} [Field K]

local notation:1024 "↑ₖ" g:1024 => ((g : SL₂ K) : Matrix (Fin 2) (Fin 2) K)

/-- Equation (3.3) of the paper: for `u ≠ v` in `SL₂(K)` with `tr u = tr v = c`, the relator
`wⁿ u w⁻ⁿ = v` of the double-twist knot group holds if and only if
`S_{n-2}(s) = S_{n-1}(s) (1 - t (t - 1)(t + 2 - c²))`, where `s = tr w`, `t = tr (u v⁻¹)`. -/
theorem relator_iff {u v : SL₂ K} {c : K} (hu : tr u = c) (hv : tr v = c) (huv : u ≠ v) (n : ℤ) :
    w u v ^ n * u * (w u v ^ n)⁻¹ = v ↔
      (Chebyshev.S K (n - 2)).eval (tr (w u v)) = (Chebyshev.S K (n - 1)).eval (tr (w u v)) *
        (1 - tr (u * v⁻¹) * (tr (u * v⁻¹) - 1) * (tr (u * v⁻¹) + 2 - c ^ 2)) := by
  have hne : ↑ₖu - ↑ₖv ≠ 0 := sub_ne_zero.mpr fun h => huv (Subtype.ext h)
  have key := w_mul_sub_mul_w hu hv
  have hinj : ∀ a b : SL₂ K, a = b ↔ ↑ₖa = ↑ₖb := fun a b => ⟨congrArg _, fun h => Subtype.ext h⟩
  rw [mul_inv_eq_iff_eq_mul, hinj, coe_mul, coe_mul, coe_zpow]
  set S1 := (Chebyshev.S K (n - 1)).eval (tr (w u v))
  set S2 := (Chebyshev.S K (n - 2)).eval (tr (w u v))
  set κ := 1 - tr (u * v⁻¹) * (tr (u * v⁻¹) - 1) * (tr (u * v⁻¹) + 2 - c ^ 2)
  have : (S1 • ↑ₖ(w u v) - S2 • 1) * ↑ₖu - ↑ₖv * (S1 • ↑ₖ(w u v) - S2 • 1) =
      (S1 * κ - S2) • (↑ₖu - ↑ₖv) := by
    have : (S1 • ↑ₖ(w u v) - S2 • 1) * ↑ₖu - ↑ₖv * (S1 • ↑ₖ(w u v) - S2 • 1) =
        S1 • (↑ₖ(w u v) * ↑ₖu - ↑ₖv * ↑ₖ(w u v)) - S2 • (↑ₖu - ↑ₖv) := by
      simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, smul_sub]
      abel
    rw [this, key]
    module
  rw [← sub_eq_zero, this, smul_eq_zero, or_iff_left hne, sub_eq_zero, eq_comm]

/-- Consecutive Chebyshev polynomials `S` have no common root (paper line 1055). -/
theorem S_eval_ne_zero_of_eval_eq_zero (s : K) (n : ℤ) (h : (Chebyshev.S K n).eval s = 0) :
    (Chebyshev.S K (n + 1)).eval s ≠ 0 := by
  intro h'
  have : ∀ k : ℤ, (Chebyshev.S K (n + k)).eval s = 0 ∧ (Chebyshev.S K (n + k + 1)).eval s = 0 := by
    intro k
    induction k using Int.induction_on with
    | zero => simpa using ⟨h, h'⟩
    | succ k ih =>
      refine ⟨by rw [← add_assoc]; exact ih.2, ?_⟩
      have := congrArg (Polynomial.eval s) (Chebyshev.S_add_two K (n + k))
      rw [show n + (k + 1 : ℤ) + 1 = n + k + 2 by ring, this]
      simp [ih.1, ih.2]
    | pred k ih =>
      refine ⟨?_, by rw [show n + (-(k : ℤ) - 1) + 1 = n + -k by ring]; exact ih.1⟩
      have := congrArg (Polynomial.eval s) (Chebyshev.S_sub_one K (n + -k))
      rw [show n + (-(k : ℤ) - 1) = n + -k - 1 by ring, this]
      simp [ih.1, ih.2]
  have h0 := (this (-n)).1
  simp at h0

/-- At a solution of (3.3), `S_{n-1}(s) ≠ 0` (paper line 1055). -/
theorem S_eval_ne_zero {s κ : K} {n : ℤ}
    (h33 : (Chebyshev.S K (n - 2)).eval s = (Chebyshev.S K (n - 1)).eval s * κ) :
    (Chebyshev.S K (n - 1)).eval s ≠ 0 := by
  intro h
  rw [h, zero_mul] at h33
  have := S_eval_ne_zero_of_eval_eq_zero s (n - 2) h33
  rw [show n - 2 + 1 = n - 1 by ring] at this
  exact this h

/-- If `t = 0`, then `s = 2` and (3.3) would say `n - 1 = n` (paper line 1056). -/
theorem t_ne_zero {s t c2 : K} {n : ℤ} (h32 : s = 2 + t ^ 2 * ((t - 2) * (t + 2 - c2)))
    (h33 : (Chebyshev.S K (n - 2)).eval s =
      (Chebyshev.S K (n - 1)).eval s * (1 - t * (t - 1) * (t + 2 - c2))) : t ≠ 0 := by
  rintro rfl
  have hs : s = 2 := by rw [h32]; ring
  rw [hs, Chebyshev.S_eval_two, Chebyshev.S_eval_two] at h33
  push_cast at h33
  exact one_ne_zero (α := K) (by linear_combination -h33)

/-- At an irreducible pair (`d₀ ≠ 0`) satisfying (3.2)–(3.3), `s ≠ 2` (paper line 1057). -/
theorem s_ne_two {s t c2 : K} {n : ℤ} (h32 : s = 2 + t ^ 2 * ((t - 2) * (t + 2 - c2)))
    (h33 : (Chebyshev.S K (n - 2)).eval s =
      (Chebyshev.S K (n - 1)).eval s * (1 - t * (t - 1) * (t + 2 - c2)))
    (hd : (t - 2) * (t + 2 - c2) ≠ 0) : s ≠ 2 := by
  intro hs
  have ht := t_ne_zero h32 h33
  rw [hs] at h32
  have : t ^ 2 * ((t - 2) * (t + 2 - c2)) = 0 := by linear_combination -h32
  exact mul_ne_zero (pow_ne_zero 2 ht) hd this

/-- From (3.2)–(3.3) to (3.4): with `y_t = 1/t` and
`L_n = (1 - S_{n-2}(s)/S_{n-1}(s)) / (s - 2)`, one has `y_t² - (1 + 2 L_n) y_t + L_n = 0` and
`c² = t + 2 - (s - 2) / (t² (t - 2))`. Here `c2` stands for `c²`. -/
theorem curve_of_relation {s t c2 S1 S2 : K} (h32 : s = 2 + t ^ 2 * ((t - 2) * (t + 2 - c2)))
    (h33 : S2 = S1 * (1 - t * (t - 1) * (t + 2 - c2))) (hS1 : S1 ≠ 0) (hs : s ≠ 2) :
    t⁻¹ ^ 2 - (1 + 2 * ((1 - S2 / S1) / (s - 2))) * t⁻¹ + (1 - S2 / S1) / (s - 2) = 0 ∧
      c2 = t + 2 - (s - 2) / (t ^ 2 * (t - 2)) := by
  have hs' : s - 2 = t ^ 2 * ((t - 2) * (t + 2 - c2)) := by linear_combination h32
  have hne : t ^ 2 * ((t - 2) * (t + 2 - c2)) ≠ 0 := by rw [← hs']; exact sub_ne_zero.mpr hs
  have ht : t ≠ 0 := fun h => hne (by rw [h]; ring)
  have ht2 : t - 2 ≠ 0 := fun h => hne (by rw [h]; ring)
  have hd : t + 2 - c2 ≠ 0 := fun h => hne (by rw [h]; ring)
  rw [hs', h33]
  constructor
  · field_simp
    ring
  · field_simp
    ring

/-- From (3.4) back to (3.2)–(3.3), where the denominators are units. -/
theorem relation_of_curve {s t c2 S1 S2 : K} (ht : t ≠ 0) (ht2 : t ≠ 2) (hs : s ≠ 2)
    (hS1 : S1 ≠ 0)
    (hy : t⁻¹ ^ 2 - (1 + 2 * ((1 - S2 / S1) / (s - 2))) * t⁻¹ + (1 - S2 / S1) / (s - 2) = 0)
    (hc : c2 = t + 2 - (s - 2) / (t ^ 2 * (t - 2))) :
    s = 2 + t ^ 2 * ((t - 2) * (t + 2 - c2)) ∧ S2 = S1 * (1 - t * (t - 1) * (t + 2 - c2)) := by
  have ht2' : t - 2 ≠ 0 := sub_ne_zero.mpr ht2
  have hs' : s - 2 ≠ 0 := sub_ne_zero.mpr hs
  have h1 : s = 2 + t ^ 2 * ((t - 2) * (t + 2 - c2)) := by
    rw [hc]; field_simp; ring
  refine ⟨h1, ?_⟩
  have hd : t + 2 - c2 = (s - 2) / (t ^ 2 * (t - 2)) := by rw [hc]; ring
  rw [hd]
  have e : 1 - t * (t - 1) * ((s - 2) / (t ^ 2 * (t - 2))) =
      (t * (t - 2) - (t - 1) * (s - 2)) / (t * (t - 2)) := by field_simp
  rw [e, ← mul_div_assoc, eq_div_iff (mul_ne_zero ht ht2')]
  field_simp at hy
  linear_combination -hy

/-- At `s = 2`, `t = 2` the relation (3.3) gives `c² = 4 - 1/(2n)` (paper line 1106), in the
denominator-free form `2n (4 - c²) = 1`. -/
theorem limit_point {c2 : K} {n : ℤ}
    (h33 : (Chebyshev.S K (n - 2)).eval 2 =
      (Chebyshev.S K (n - 1)).eval 2 * (1 - 2 * (2 - 1) * (2 + 2 - c2))) :
    2 * (n : K) * (4 - c2) = 1 := by
  rw [Chebyshev.S_eval_two, Chebyshev.S_eval_two] at h33
  push_cast at h33
  linear_combination h33

/-! ### Construction of matrices from a point of the curve -/

/-- The diagonal-basis construction (paper lines 1062–1064): for `c = q + q⁻¹` with `q² ≠ 1` and
any `t`, there are `u ≠ v` in `SL₂(K)` with `u` diagonal, `tr u = tr v = c`, `tr (u v⁻¹) = t`,
and with one off-diagonal entry of `v` equal to one. -/
theorem exists_pair {q : K} (hq : q ≠ 0) (hq1 : q ^ 2 ≠ 1) (t : K) :
    ∃ u v : SL₂ K, u ≠ v ∧ tr u = q + q⁻¹ ∧ tr v = q + q⁻¹ ∧ tr (u * v⁻¹) = t ∧
      ↑ₖu = !![q, 0; 0, q⁻¹] ∧ ↑ₖv 0 1 = 1 := by
  have h1 : q ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hq1
  obtain ⟨d, hd⟩ : ∃ d : K, d = (t * q ^ 2 - q ^ 2 - 1) / (q * (q ^ 2 - 1)) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : SL₂ K, ↑ₖu = !![q, 0; 0, q⁻¹] :=
    ⟨⟨!![q, 0; 0, q⁻¹], by simp [det_fin_two, hq]⟩, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : SL₂ K, ↑ₖv = !![q + q⁻¹ - d, 1; (q + q⁻¹ - d) * d - 1, d] :=
    ⟨⟨!![q + q⁻¹ - d, 1; (q + q⁻¹ - d) * d - 1, d], by simp [det_fin_two]⟩, rfl⟩
  refine ⟨u, v, ?_, ?_, ?_, ?_, hu, by simp [hv]⟩
  · intro h
    have := congrFun (congrFun (congrArg Subtype.val h) 0) 1
    rw [hu, hv] at this
    simp at this
  · simp [tr, hu, trace_fin_two]
  · simp [tr, hv, trace_fin_two]
  · simp [tr, coe_mul, coe_inv, hu, hv, trace_fin_two, adjugate_fin_two]
    rw [hd]
    field_simp
    ring

/-- Realisation of points of the curve (paper lines 1062–1066): if `c = q + q⁻¹` with `q² ≠ 1`
and `(s, t)` satisfy (3.2)–(3.3), there is a pair `u ≠ v` in `SL₂(K)` with `tr u = tr v = c`,
`tr (u v⁻¹) = t`, `tr w = s`, satisfying the relator `wⁿ u w⁻ⁿ = v` of the knot group of
`D(n)`. -/
theorem exists_representation {q s t : K} {n : ℤ} (hq : q ≠ 0) (hq1 : q ^ 2 ≠ 1)
    (h32 : s = 2 + t ^ 2 * ((t - 2) * (t + 2 - (q + q⁻¹) ^ 2)))
    (h33 : (Chebyshev.S K (n - 2)).eval s =
      (Chebyshev.S K (n - 1)).eval s * (1 - t * (t - 1) * (t + 2 - (q + q⁻¹) ^ 2))) :
    ∃ u v : SL₂ K, u ≠ v ∧ tr u = q + q⁻¹ ∧ tr v = q + q⁻¹ ∧ tr (u * v⁻¹) = t ∧
      tr (w u v) = s ∧ w u v ^ n * u * (w u v ^ n)⁻¹ = v := by
  obtain ⟨u, v, huv, hu, hv, ht, -, -⟩ := exists_pair hq hq1 t
  have hs : tr (w u v) = s := by rw [tr_w hu hv, ht, h32]
  refine ⟨u, v, huv, hu, hv, ht, hs, ?_⟩
  rw [relator_iff hu hv huv, hs, ht]
  exact h33

end Field

end ExoticS4.Characters.DoubleTwist
