module

public import ExoticS4.Lib.Algebra.Trace
public import ExoticS4.Paper.Characters.DoubleTwistRationalPoint

/-!
# Rational curves on the double-twist character curve

* `DoubleTwist.rational_constant` proves constancy of rational families of irreducible
  characters for both signs `n = ±2p`. The paper deduces this from Macasieb–Petersen–van Luijk
  [36, Theorem 1.1] (lines 1068–1078). Here the squarefree model of (3.4) has positive genus
  by TauCeti's hyperelliptic genus formula. Lüroth's theorem excludes a nonconstant family.
* `chebS_eq` identifies the `ℕ`-indexed `chebS` of `ExoticS4.Lib.Algebra.Trace` with Mathlib's
  `Polynomial.Chebyshev.S`.
* `doubleTwistCurve_rational_constant` and `doubleTwistCurve_rational_constant_neg` are proved
  from `DoubleTwist.rational_constant`: they are the two signs in the `chebS` form.
-/

@[expose] public section

open Polynomial

namespace ExoticS4.Characters.DoubleTwist

/-- **Constancy of rational families, paper lines 1068–1078, 1282.**

Paper: "In characteristic zero the curve in `(s, y_t)` is geometrically irreducible and its smooth
projective model has genus `|n| - 1`. […] Since `|n| ≥ 10`, a map from an open rational curve to
this locus is constant, even after extending the algebraically closed ground field."

Form stated: over an algebraically closed field `k` of characteristic zero, for `n = ±2p` with
`p ≥ 5` prime, any `k(τ)`-valued point `(s, t, c²)` of the equations (3.2)–(3.3) with `d₀ ≠ 0`
is constant. A geometrically irreducible curve whose smooth projective model has genus
`|n| - 1 ≥ 9` admits no nonconstant rational map from `ℙ¹`; by `curve_of_relation` and
`relation_of_curve` the equations (3.2)–(3.3) with `d₀ ≠ 0` are equivalent to (3.4), in which
`t = 1/y_t` and `c²` are functions of `(s, y_t)`.

The Chebyshev polynomials `S_j` of the paper are `Polynomial.Chebyshev.S`. -/
theorem rational_constant {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] {p : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) {n : ℤ} (hn : n = 2 * p ∨ n = -(2 * p)) {s t c2 : RatFunc k}
    (h32 : s = 2 + t ^ 2 * ((t - 2) * (t + 2 - c2)))
    (h33 : (Chebyshev.S (RatFunc k) (n - 2)).eval s =
      (Chebyshev.S (RatFunc k) (n - 1)).eval s * (1 - t * (t - 1) * (t + 2 - c2)))
    (hd : (t - 2) * (t + 2 - c2) ≠ 0) :
    ∃ s₀ t₀ c₀ : k, s = RatFunc.C s₀ ∧ t = RatFunc.C t₀ ∧ c2 = RatFunc.C c₀ := by
  apply rational_constant_of_natAbs _ h32 h33 hd
  have hsize : 5 ≤ 2 * p := by simpa [two_mul] using Nat.add_le_add hp5 hp.pos.le
  rcases hn with rfl | rfl <;> simpa only [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast,
    show (2 : ℤ).natAbs = 2 by decide] using hsize

end ExoticS4.Characters.DoubleTwist

namespace ExoticS4

/-- The `ℕ`-indexed `chebS` is Mathlib's Chebyshev polynomial `S`: `chebS s m = S_{m-1}(s)`. -/
theorem chebS_eq {K : Type} [Field K] (s : K) :
    ∀ m : ℕ, chebS s m = (Chebyshev.S K ((m : ℤ) - 1)).eval s
  | 0 => by simp [chebS]
  | 1 => by simp [chebS]
  | m + 2 => by
    have h := congrArg (Polynomial.eval s) (Chebyshev.S_add_two K ((m : ℤ) - 1))
    simp only [eval_sub, eval_mul, eval_X] at h
    rw [chebS, chebS_eq s (m + 1), chebS_eq s m]
    push_cast
    rw [show (m : ℤ) + 2 - 1 = m - 1 + 2 by ring, h, show (m : ℤ) + 1 - 1 = m - 1 + 1 by ring]

variable {k : Type} [Field k]

/-- **Node I.17** (X l.1068-1078), positive sign `n = 2p`: a `k(τ)`-point of the character
curve (3.2)-(3.3) of the double twist knot `D(n)` away from the reducible locus is constant.
Proved from `Characters.DoubleTwist.rational_constant`. -/
theorem doubleTwistCurve_rational_constant [CharZero k] [IsAlgClosed k] {p : ℕ} (hp : p.Prime)
    (hp5 : 5 ≤ p) (s t c2 : RatFunc k) (hs : s = 2 + t ^ 2 * ((t - 2) * (t + 2 - c2)))
    (hrel : chebS s (2 * p - 1) = chebS s (2 * p) * (1 - t * (t - 1) * (t + 2 - c2)))
    (hirr : (t - 2) * (t + 2 - c2) ≠ 0) :
    ∃ a b c : k, s = RatFunc.C a ∧ t = RatFunc.C b ∧ c2 = RatFunc.C c := by
  refine Characters.DoubleTwist.rational_constant hp hp5 (n := 2 * p) (Or.inl rfl) hs ?_ hirr
  rw [chebS_eq, chebS_eq] at hrel
  have e : ((2 * p - 1 : ℕ) : ℤ) = 2 * (p : ℤ) - 1 := by omega
  rw [e] at hrel
  push_cast at hrel
  rw [show 2 * (p : ℤ) - 2 = 2 * p - 1 - 1 by ring]
  exact hrel

/-- **Node I.17** (X l.1068-1078), negative sign `n = -2p` ("`n = 2p` or `-2p`, according to
the sign of the filling convention", X l.1012). The relation (3.3) for `n = -m` reads
`S_m(s) = S_{m-1}(s) (1 - t (t - 1)(t + 2 - c²))`. Proved from
`Characters.DoubleTwist.rational_constant`. -/
theorem doubleTwistCurve_rational_constant_neg [CharZero k] [IsAlgClosed k] {p : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (s t c2 : RatFunc k)
    (hs : s = 2 + t ^ 2 * ((t - 2) * (t + 2 - c2)))
    (hrel : chebS s (2 * p + 1) = chebS s (2 * p) * (1 - t * (t - 1) * (t + 2 - c2)))
    (hirr : (t - 2) * (t + 2 - c2) ≠ 0) :
    ∃ a b c : k, s = RatFunc.C a ∧ t = RatFunc.C b ∧ c2 = RatFunc.C c := by
  refine Characters.DoubleTwist.rational_constant hp hp5 (n := -(2 * p)) (Or.inr rfl) hs ?_ hirr
  rw [chebS_eq, chebS_eq] at hrel
  push_cast at hrel
  rw [show -(2 * (p : ℤ)) - 2 = -(2 * p) - 2 by ring, Chebyshev.S_neg_sub_two,
    show -(2 * (p : ℤ)) - 1 = -(2 * p) - 1 by ring, Chebyshev.S_neg_sub_one]
  simp only [eval_neg]
  rw [show 2 * (p : ℤ) + 1 - 1 = 2 * p by ring] at hrel
  rw [hrel]
  ring

end ExoticS4
