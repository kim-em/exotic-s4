module

public import ExoticS4.Paper.Characters.Trace
public import ExoticS4.Certificate.Main
public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass

/-!
# Matching the three bars (Section 3.3 of the paper, Proposition 3.2)

This file formalises the elementary parts of Section 3.3 of "Exotic four-spheres detected by
Khovanov homology" (lines 1118–1313).

* `IsMatched`: the matching equations (3.6)–(3.7).
* `isMatched_of_representations`: matched `SL₂` representations of the three bars (two knot bars
  with free meridian pairs and longitudes, and the handle bar 45) give a solution of
  (3.6)–(3.7). This is the derivation of (3.6)–(3.7) at lines 1118–1143.
* `isMatched_param_iff`: on the two conics parametrised by `T, U` as in the proof of
  Proposition 3.2, the system (3.6)–(3.7) is equivalent to `(U Z)² = F(U)`, where `F` is the
  quartic whose invariants are certified in `ExoticS4.Certificate.Main` (line 1213).
* `conic_factor`, `second_conic_factor`: the two conics in multiplicative coordinates,
  `(ξ - q η)(ξ - q⁻¹ η) = b` (the meaning of the parametrisation at lines 1171–1177).
* `matched_family_constant`: the last step of the proof of Proposition 3.2(3) (lines
  1307–1311): a solution of (3.6)–(3.7) in polynomials (a family on the affine line `𝔸¹`) with
  fixed knot data is constant, because "the multiplicative coordinate `T` of the first smooth
  conic must be an invertible polynomial, hence constant".
* `weilJacobian`, `weilJacobian_j`: the Weierstrass equation `η² = ξ³ - 27 I ξ - 27 J₄` of the
  Jacobian of a binary quartic has `j = 1728 · 4 I³ / (4 I³ - J₄²)` (lines 1236–1240).
* `j_degree_certified`: at the certified specialisation, `j ∈ ℚ(T)` has degree 36.

The passage from "`j` has degree 36" to non-uniruledness is not elementary; its exact form is
stated in `ExoticS4.Paper.Characters.External`.
-/

@[expose] public section

open Polynomial

namespace ExoticS4.Characters

/-! ### The matching equations -/

/-- The matching equations (3.6)–(3.7) of the paper (lines 1139–1141) for the knot data
`(c, h)`, `(C, H')` and the traces `x, y, X, Y, Z`. -/
structure IsMatched {K : Type*} [CommRing K] (c h C H' x y X Y Z : K) : Prop where
  /-- First equation of (3.6): the external circle of bar 03 has trace `x`. -/
  first : x - 2 = h * (x ^ 2 + y ^ 2 + c ^ 2 - c * x * y - 4)
  /-- Second equation of (3.6): the external circle of bar 12 has trace `y`. -/
  second : y - 2 = H' * (X ^ 2 + Y ^ 2 + C ^ 2 - C * X * Y - 4)
  /-- Equation (3.7): the Fricke equation on bar 45 in discriminant form. -/
  third : Z ^ 2 = (X ^ 2 - 4) * (x ^ 2 - 4) + 4 * (Y - 2)

section Representations

open SL2

local notation "SL₂" => Matrix.SpecialLinearGroup (Fin 2)

variable {R : Type*} [CommRing R]

local notation:1024 "↑ₘ" g:1024 => ((g : SL₂ R) : Matrix (Fin 2) (Fin 2) R)

/-- Derivation of (3.6)–(3.7) (paper lines 1118–1143). Let `a, b` be the free meridians of the
first knot bar, with longitude `lam = α + β (ab)`; let `a', b'` and `lam' = α' + β' (a'b')` be
the same data on the second knot bar; and let `g₁, g₂` be the two self curves of bar 45. Suppose
the traces match around the polygons as in the table at line 1131:

* polygon 0: `tr [a, lam] = tr a = tr g₂ = x`;
* polygon 1: `tr [a', lam'] = tr b = y`;
* polygon 2: `tr a' = tr g₁ = X`;
* polygon 3: `tr [g₁, g₂] = tr b' = Y`.

Then (3.6)–(3.7) hold with `c = tr (ab)`, `h = β²`, `C = tr (a'b')`, `H' = β'²` and
`Z = 2 tr (g₁ g₂) - X x`. -/
theorem isMatched_of_representations (a b lam a' b' lam' g₁ g₂ : SL₂ R) (α β α' β' : R)
    (hlam : ↑ₘlam = α • 1 + β • (↑ₘa * ↑ₘb))
    (hlam' : ↑ₘlam' = α' • 1 + β' • (↑ₘa' * ↑ₘb'))
    (h0 : tr (a * lam * a⁻¹ * lam⁻¹) = tr a) (h0' : tr g₂ = tr a)
    (h1 : tr (a' * lam' * a'⁻¹ * lam'⁻¹) = tr b)
    (h2 : tr g₁ = tr a')
    (h3 : tr (g₁ * g₂ * g₁⁻¹ * g₂⁻¹) = tr b') :
    IsMatched (tr (a * b)) (β ^ 2) (tr (a' * b')) (β' ^ 2) (tr a) (tr b) (tr a') (tr b')
      (2 * tr (g₁ * g₂) - tr a' * tr a) where
  first := by
    rw [trace_commutator_longitude a b lam α β hlam] at h0
    linear_combination -h0
  second := by
    rw [trace_commutator_longitude a' b' lam' α' β' hlam'] at h1
    linear_combination -h1
  third := by
    have := fricke_discriminant_form g₁ g₂
    rw [h3, h2, h0'] at this
    exact this

end Representations

/-! ### The two conics and the double cover -/

section Conics

open Certificate

variable {K : Type*} [Field K]

/-- On the two conics parametrised by `T, U` as in the proof of Proposition 3.2 (paper lines
1171–1177), the matching equations (3.6)–(3.7) reduce to the double cover `(U Z)² = F(U)` of
line 1213, where `F` is the quartic with coefficients `a₄, …, a₀` of
`ExoticS4.Certificate.Quartic`. -/
theorem isMatched_param_iff {q Q h H' T U Z : K} (h2 : (2 : K) ≠ 0) (hq : q ≠ 0)
    (hq1 : q ^ 2 ≠ 1) (hQ : Q ≠ 0) (hQ1 : Q ^ 2 ≠ 1) (hh : h ≠ 0) (hH : H' ≠ 0) (hT : T ≠ 0)
    (hU : U ≠ 0) :
    IsMatched (Certificate.tr q) h (Certificate.tr Q) H' (x q h T) (y q h T) (X q Q h H' T U)
        (Y q Q h H' T U) Z ↔
      (U * Z) ^ 2 = a₄ q Q h H' T * U ^ 4 + a₃ q Q h H' T * U ^ 3 + a₂ q Q h H' T * U ^ 2 +
        a₁ q Q h H' T * U + a₀ q Q h H' T := by
  rw [← quartic_eq q Q h H' T hU, mul_pow]
  constructor
  · intro hm
    rw [hm.third]; ring
  · intro hZ
    refine ⟨first_conic h2 hq hq1 hh hT, second_conic hQ hQ1 hH hU, ?_⟩
    have := mul_left_cancel₀ (pow_ne_zero 2 hU) hZ
    rw [this]; ring

end Conics

/-- The first conic of (3.6) in multiplicative coordinates. In a commutative ring, let
`q qi = 1`, `c = q + qi`, and let `x₀, y₀, b` satisfy `2 y₀ = c x₀`, `h x₀ (4 - c²) = 2` and
`h b = x₀ - 2 - h (x₀² + y₀² + c² - c x₀ y₀ - 4)` (the definitions of the paper, line 1171,
cleared of denominators). Then, up to the factor `2h`, the first equation of (3.6) is
`(ξ - q η)(ξ - q⁻¹ η) = b` with `ξ = x - x₀`, `η = y - y₀`. -/
theorem conic_factor {A : Type*} [CommRing A] (x y q qi h x₀ y₀ b : A) (hqi : q * qi = 1)
    (r1 : 2 * y₀ = (q + qi) * x₀) (r2 : h * x₀ * (4 - (q + qi) ^ 2) = 2)
    (r3 : h * b = x₀ - 2 - h * (x₀ ^ 2 + y₀ ^ 2 + (q + qi) ^ 2 - (q + qi) * x₀ * y₀ - 4)) :
    2 * h * ((x - x₀ - q * (y - y₀)) * (x - x₀ - qi * (y - y₀)) - b) =
      2 * (h * (x ^ 2 + y ^ 2 + (q + qi) ^ 2 - (q + qi) * x * y - 4) - (x - 2)) := by
  linear_combination (2 * h * (y - y₀) ^ 2) * hqi + (-(x - x₀)) * r2
    + ((x - x₀) * h * (q + qi) - 2 * h * (y - y₀)) * r1 - 2 * r3

/-- The second conic of (3.6) in multiplicative coordinates:
`(X - Q Y)(X - Q⁻¹ Y) = X² + Y² - C X Y`. -/
theorem second_conic_factor {A : Type*} [CommRing A] (X Y Q Qi : A) (hQi : Q * Qi = 1) :
    (X - Q * Y) * (X - Qi * Y) = X ^ 2 + Y ^ 2 - (Q + Qi) * X * Y := by
  linear_combination Y ^ 2 * hQi

/-- The constants `x₀, y₀, b` of the paper (line 1171) satisfy the relations assumed in
`conic_factor`. -/
theorem certificate_constants {K : Type*} [Field K] {q h : K} (h2 : (2 : K) ≠ 0) (hq : q ≠ 0)
    (hq1 : q ^ 2 ≠ 1) (hh : h ≠ 0) :
    2 * Certificate.y₀ q h = (q + q⁻¹) * Certificate.x₀ q h ∧
    h * Certificate.x₀ q h * (4 - (q + q⁻¹) ^ 2) = 2 ∧
    h * Certificate.b q h = Certificate.x₀ q h - 2 - h * (Certificate.x₀ q h ^ 2 +
      Certificate.y₀ q h ^ 2 + (q + q⁻¹) ^ 2 - (q + q⁻¹) * Certificate.x₀ q h *
        Certificate.y₀ q h - 4) := by
  have h3 : 4 - (q + q⁻¹) ^ 2 ≠ 0 := by
    have : 4 - (q + q⁻¹) ^ 2 = -((q ^ 2 - 1) ^ 2 / q ^ 2) := by field_simp; ring
    rw [this]
    exact neg_ne_zero.mpr (div_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr hq1)) (pow_ne_zero 2 hq))
  refine ⟨?_, ?_, ?_⟩
  · simp only [Certificate.y₀, Certificate.tr]; field_simp
  · simp only [Certificate.x₀, Certificate.tr]
    rw [mul_div_assoc', div_mul_eq_mul_div, div_eq_iff (mul_ne_zero hh h3)]; ring
  · simp only [Certificate.b, Certificate.tr]; field_simp

/-! ### Families on the affine line are constant -/

section AffineLine

variable {k : Type*} [Field k]

/-- A polynomial dividing a nonzero constant is constant. -/
theorem eq_C_of_mul_eq_C {P₁ P₂ : k[X]} {b : k} (hb : b ≠ 0) (h : P₁ * P₂ = C b) :
    ∃ p, P₁ = C p := by
  have hu : IsUnit P₁ :=
    isUnit_of_mul_isUnit_left (h ▸ (Polynomial.isUnit_C.mpr (IsUnit.mk0 b hb)))
  obtain ⟨r, -, hr⟩ := Polynomial.isUnit_iff.mp hu
  exact ⟨r, hr.symm⟩

/-- A polynomial point of a smooth conic `(X - Q Y)(X - Q⁻¹ Y) = B` with two distinct points at
infinity (`Q² ≠ 1`, `B ≠ 0`) is constant: its multiplicative coordinate `X - Q Y` is an invertible
polynomial (paper lines 1308–1310). -/
theorem conic_constant {Q B : k} (hQ1 : Q ^ 2 ≠ 1) (hQ : Q ≠ 0) (hB : B ≠ 0) {X Y : k[X]}
    (h : (X - C Q * Y) * (X - C Q⁻¹ * Y) = C B) : ∃ X₀ Y₀, X = C X₀ ∧ Y = C Y₀ := by
  obtain ⟨p₁, h₁⟩ := eq_C_of_mul_eq_C hB h
  obtain ⟨p₂, h₂⟩ := eq_C_of_mul_eq_C hB (by rw [mul_comm]; exact h)
  have hd : Q⁻¹ - Q ≠ 0 := by
    intro h0
    apply hQ1
    have : Q⁻¹ = Q := by linear_combination h0
    rw [pow_two]
    nth_rewrite 1 [← this]
    exact inv_mul_cancel₀ hQ
  have e : C (Q⁻¹ - Q) * Y = C (p₁ - p₂) := by
    rw [C_sub, C_sub, ← h₁, ← h₂]; ring
  have hY : Y = C ((Q⁻¹ - Q)⁻¹ * (p₁ - p₂)) := by
    rw [C_mul, ← e, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hd, C_1, one_mul]
  refine ⟨p₁ + Q * ((Q⁻¹ - Q)⁻¹ * (p₁ - p₂)), _, ?_, hY⟩
  rw [C_add, C_mul, ← hY, ← h₁]; ring

/-- **The last step of Proposition 3.2(3)** (paper lines 1307–1311). Over a field `k` in which
`2 ≠ 0`, fix the knot data `c = q + q⁻¹`, `h`, `C = Q + Q⁻¹`, `H'` with both conics smooth with
two distinct points at infinity (`q² ≠ 1`, `Q² ≠ 1`, `b ≠ 0`, `B ≠ 0`). Then every solution
`x, y, X, Y, Z ∈ k[τ]` of the matching equations (3.6)–(3.7), i.e. every family of matched
traces on the entire affine line, is constant.

The constants `x₀, y₀, b` are those of the paper; they are characterised by the relations
`r1 r2 r3` (see `certificate_constants`). The hypothesis `hB` says that the constant `B` of the
second conic is nonzero. -/
theorem matched_family_constant (h2 : (2 : k) ≠ 0) {q Q h H' x₀ y₀ b : k} (hq : q ≠ 0)
    (hq1 : q ^ 2 ≠ 1) (hQ : Q ≠ 0) (hQ1 : Q ^ 2 ≠ 1) (hh : h ≠ 0) (hH : H' ≠ 0)
    (r1 : 2 * y₀ = (q + q⁻¹) * x₀) (r2 : h * x₀ * (4 - (q + q⁻¹) ^ 2) = 2)
    (r3 : h * b = x₀ - 2 - h * (x₀ ^ 2 + y₀ ^ 2 + (q + q⁻¹) ^ 2 - (q + q⁻¹) * x₀ * y₀ - 4))
    (hb : b ≠ 0) {x y X Y Z : k[X]}
    (hm : IsMatched (C (q + q⁻¹)) (C h) (C (Q + Q⁻¹)) (C H') x y X Y Z)
    (hB : y ≠ C (2 + H' * ((Q + Q⁻¹) ^ 2 - 4))) :
    ∃ x₁ y₁ X₁ Y₁ Z₁ : k, x = C x₁ ∧ y = C y₁ ∧ X = C X₁ ∧ Y = C Y₁ ∧ Z = C Z₁ := by
  -- the first conic
  have f1 : (x - C x₀ - C q * (y - C y₀)) * (x - C x₀ - C q⁻¹ * (y - C y₀)) = C b := by
    have key := conic_factor x y (C q) (C q⁻¹) (C h) (C x₀) (C y₀) (C b)
      (by rw [← C_mul, mul_inv_cancel₀ hq, C_1])
      (by simpa [C_ofNat] using congrArg C r1) (by simpa [C_ofNat] using congrArg C r2)
      (by simpa [C_ofNat] using congrArg C r3)
    have e := hm.first
    rw [C_add] at e
    rw [← e, sub_self, mul_zero] at key
    have h2h : (2 : k[X]) * C h ≠ 0 := by
      rw [← C_ofNat, ← C_mul]
      exact C_ne_zero.mpr (mul_ne_zero h2 hh)
    exact sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_left h2h)
  obtain ⟨ξ, η, hξ, hη⟩ := conic_constant hq1 hq hb f1
  have hx : x = C (ξ + x₀) := by rw [C_add, ← hξ]; ring
  have hy : y = C (η + y₀) := by rw [C_add, ← hη]; ring
  -- the second conic
  have hB' : (η + y₀ - 2) / H' - ((Q + Q⁻¹) ^ 2 - 4) ≠ 0 := by
    intro h0
    apply hB
    rw [hy]
    congr 1
    have h1 : η + y₀ - 2 = H' * ((Q + Q⁻¹) ^ 2 - 4) := by
      have := sub_eq_zero.mp h0
      rwa [div_eq_iff hH, mul_comm] at this
    linear_combination h1
  have f2 : (X - C Q * Y) * (X - C Q⁻¹ * Y) = C ((η + y₀ - 2) / H' - ((Q + Q⁻¹) ^ 2 - 4)) := by
    rw [second_conic_factor X Y (C Q) (C Q⁻¹) (by rw [← C_mul, mul_inv_cancel₀ hQ, C_1])]
    have e := hm.second
    rw [hy] at e
    have hH' : C H' ≠ 0 := C_ne_zero.mpr hH
    apply mul_left_cancel₀ hH'
    have e4 : H' * ((η + y₀ - 2) / H' - ((Q + Q⁻¹) ^ 2 - 4)) =
        η + y₀ - 2 - H' * ((Q + Q⁻¹) ^ 2 - 4) := by field_simp
    rw [← C_mul, e4]
    simp only [C_add, C_sub, C_mul, C_pow, C_ofNat] at e ⊢
    linear_combination -e
  obtain ⟨X₁, Y₁, hX, hY⟩ := conic_constant hQ1 hQ hB' f2
  -- the double cover
  have e3 := hm.third
  rw [hx, hX, hY] at e3
  have hZ : Z.natDegree = 0 := by
    have : (Z ^ 2).natDegree = 0 := by
      rw [e3, show ((C X₁ ^ 2 - 4) * (C (ξ + x₀) ^ 2 - 4) + 4 * (C Y₁ - 2) : k[X]) =
        C ((X₁ ^ 2 - 4) * ((ξ + x₀) ^ 2 - 4) + 4 * (Y₁ - 2)) by simp [C_ofNat]]
      exact natDegree_C _
    rw [natDegree_pow] at this
    omega
  exact ⟨_, _, _, _, _, hx, hy, hX, hY, eq_C_of_natDegree_eq_zero hZ⟩

end AffineLine

/-! ### The Jacobian of the binary quartic and its `j`-invariant -/

section Jacobian

variable {K : Type*} [Field K]

/-- The Weierstrass equation `η² = ξ³ - 27 I ξ - 27 J₄` for the Jacobian of a binary quartic
with invariants `I, J₄` (Weil's formula, paper line 1238). -/
def weilJacobian (I J : K) : WeierstrassCurve K := ⟨0, 0, 0, -27 * I, -27 * J⟩

theorem weilJacobian_Δ (I J : K) : (weilJacobian I J).Δ = 16 * 27 ^ 3 * (4 * I ^ 3 - J ^ 2) := by
  simp [weilJacobian, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

theorem weilJacobian_c₄ (I J : K) : (weilJacobian I J).c₄ = 48 * 27 * I := by
  simp [weilJacobian, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  ring

/-- If `6` is invertible and `4 I³ - J₄² ≠ 0` (the binary quartic has nonzero discriminant), the
curve `η² = ξ³ - 27 I ξ - 27 J₄` is elliptic. -/
theorem weilJacobian_isElliptic {I J : K} (h6 : (6 : K) ≠ 0) (hd : 4 * I ^ 3 - J ^ 2 ≠ 0) :
    (weilJacobian I J).IsElliptic := by
  have h2 : (2 : K) ≠ 0 := fun h => h6 (by linear_combination 3 * h)
  have h3 : (3 : K) ≠ 0 := fun h => h6 (by linear_combination 2 * h)
  refine ⟨?_⟩
  rw [weilJacobian_Δ, isUnit_iff_ne_zero]
  have e : (16 * 27 ^ 3 : K) = 2 ^ 4 * 3 ^ 9 := by norm_num
  rw [e]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero 4 h2) (pow_ne_zero 9 h3)) hd

/-- The `j`-invariant of the Jacobian of a binary quartic (paper line 1239):
`j = 1728 · 4 I³ / (4 I³ - J₄²)`. -/
theorem weilJacobian_j {I J : K} (h6 : (6 : K) ≠ 0) (hd : 4 * I ^ 3 - J ^ 2 ≠ 0) :
    haveI := weilJacobian_isElliptic h6 hd
    (weilJacobian I J).j = 1728 * (4 * I ^ 3) / (4 * I ^ 3 - J ^ 2) := by
  have := weilJacobian_isElliptic h6 hd
  have h2 : (2 : K) ≠ 0 := fun h => h6 (by linear_combination 3 * h)
  have h3 : (3 : K) ≠ 0 := fun h => h6 (by linear_combination 2 * h)
  rw [WeierstrassCurve.j_eq, weilJacobian_Δ, weilJacobian_c₄]
  have e : (16 * 27 ^ 3 : K) = 2 ^ 4 * 3 ^ 9 := by norm_num
  have e' : (48 * 27 : K) = 2 ^ 4 * 3 ^ 4 := by norm_num
  have e'' : (1728 : K) = 2 ^ 6 * 3 ^ 3 := by norm_num
  rw [e, e', e'']
  field_simp
  ring

/-- `j` is a fractional linear transformation of `J₄² / I³` (paper line 1239). -/
theorem j_eq_moebius {I J : K} (hI : I ≠ 0) :
    1728 * (4 * I ^ 3) / (4 * I ^ 3 - J ^ 2) = 6912 / (4 - J ^ 2 / I ^ 3) := by
  by_cases hd : 4 * I ^ 3 - J ^ 2 = 0
  · have : 4 - J ^ 2 / I ^ 3 = 0 := by field_simp; linear_combination hd
    rw [hd, this, div_zero, div_zero]
  · have : 4 - J ^ 2 / I ^ 3 ≠ 0 := by
      intro h0; apply hd; field_simp at h0; linear_combination h0
    field_simp
    ring

/-- **The `j`-invariant has degree 36** (paper lines 1229–1240). At the certified specialisation
`(q, Q, h, H') = (2, 3, 1, 2)`, the `j`-invariant `1728 · 4 I³ / (4 I³ - J₄²) ∈ ℚ(T)` of the
Jacobian of the generic fibre `(U Z)² = F(U)`, written in lowest terms, has numerator of degree
36 and denominator of degree at most 36. This uses the certificate
`ExoticS4.Certificate.certificate_char_zero`. -/
theorem j_degree_certified :
    (1728 * (4 * Certificate.invI 2 3 1 2 (RatFunc.X : RatFunc ℚ) ^ 3) /
      (4 * Certificate.invI 2 3 1 2 (RatFunc.X : RatFunc ℚ) ^ 3 -
        Certificate.invJ 2 3 1 2 (RatFunc.X : RatFunc ℚ) ^ 2)).num.natDegree = 36 ∧
    (1728 * (4 * Certificate.invI 2 3 1 2 (RatFunc.X : RatFunc ℚ) ^ 3) /
      (4 * Certificate.invI 2 3 1 2 (RatFunc.X : RatFunc ℚ) ^ 3 -
        Certificate.invJ 2 3 1 2 (RatFunc.X : RatFunc ℚ) ^ 2)).denom.natDegree ≤ 36 := by
  obtain ⟨hI, hJ, hdi, hdj, hc, -, -, hne⟩ := Certificate.certificate_char_zero
  set I := Certificate.invI 2 3 1 2 (RatFunc.X : RatFunc ℚ)
  set J := Certificate.invJ 2 3 1 2 (RatFunc.X : RatFunc ℚ)
  have hX : (RatFunc.X : RatFunc ℚ) ^ 18 ≠ 0 := pow_ne_zero _ RatFunc.X_ne_zero
  have e1 : algebraMap ℚ[X] (RatFunc ℚ) (6912 * Certificate.iQ ^ 3) =
      RatFunc.X ^ 18 * (1728 * (4 * I ^ 3)) := by
    rw [map_mul, map_pow, ← hI, map_ofNat]; ring
  have e2 : algebraMap ℚ[X] (RatFunc ℚ) (4 * Certificate.iQ ^ 3 - Certificate.jQ ^ 2) =
      RatFunc.X ^ 18 * (4 * I ^ 3 - J ^ 2) := by
    rw [map_sub, map_mul, map_pow, map_pow, ← hI, ← hJ, map_ofNat]; ring
  have e : 1728 * (4 * I ^ 3) / (4 * I ^ 3 - J ^ 2) =
      algebraMap ℚ[X] (RatFunc ℚ) (6912 * Certificate.iQ ^ 3) /
        algebraMap ℚ[X] (RatFunc ℚ) (4 * Certificate.iQ ^ 3 - Certificate.jQ ^ 2) := by
    rw [e1, e2, mul_div_mul_left _ _ hX]
  have hq : 4 * Certificate.iQ ^ 3 - Certificate.jQ ^ 2 ≠ 0 := by
    intro h0
    rw [h0, map_zero] at e2
    exact mul_ne_zero hX hne e2.symm
  have hcop : IsCoprime (6912 * Certificate.iQ ^ 3)
      (4 * Certificate.iQ ^ 3 - Certificate.jQ ^ 2) := by
    have hu : IsUnit (6912 : ℚ[X]) := by
      rw [← C_ofNat]; exact isUnit_C.mpr (IsUnit.mk0 _ (by norm_num))
    rw [isCoprime_mul_unit_left_left hu]
    have h0 : IsCoprime (Certificate.iQ ^ 3) (-Certificate.jQ ^ 2) :=
      (hc.pow (m := 3) (n := 2)).neg_right
    have := h0.add_mul_left_right 4
    convert this using 1
    ring
  obtain ⟨hn, hd⟩ := Certificate.natDegree_num_denom_of_isCoprime hcop hq
  rw [e, hn, hd]
  constructor
  · rw [← C_ofNat, natDegree_C_mul (by norm_num), natDegree_pow, hdi]
  · refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · rw [← C_ofNat, natDegree_C_mul (by norm_num), natDegree_pow, hdi]
    · rw [natDegree_pow, hdj]

end Jacobian

end ExoticS4.Characters
