module

public import ExoticS4.Paper.Characters.DoubleTwistRationalPoint

/-!
# Generic peripheral traces on the double-twist character curve

On any component on which `s` is transcendental, the squared meridian trace
`c²` is transcendental too (X, lines 1079–1101). Otherwise (3.2) would put
the whole point in a rational function field in `t`, contrary to I.17.
Reducing the longitude trace polynomial by the quadratic equation for `t` similarly
shows that a constant longitude trace would put the point in a rational function
field in `s`.
-/

@[expose] public section

open Polynomial IntermediateField

namespace ExoticS4.Characters.DoubleTwist

variable {k K : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Field K] [Algebra k K]

private theorem no_rational_model {n : ℤ} (hn : 5 ≤ n.natAbs) {s t c2 : K}
    (hs : Transcendental k s) (h32 : s = 2 + t ^ 2 * ((t - 2) * (t + 2 - c2)))
    (h33 : (Chebyshev.S K (n - 2)).eval s =
      (Chebyshev.S K (n - 1)).eval s * (1 - t * (t - 1) * (t + 2 - c2)))
    (hd : (t - 2) * (t + 2 - c2) ≠ 0) (φ : RatFunc k →ₐ[k] K)
    {S T C : RatFunc k} (hS : φ S = s) (hT : φ T = t) (hC : φ C = c2) : False := by
  have hcheb (j : ℤ) : φ ((Chebyshev.S (RatFunc k) j).eval S) = (Chebyshev.S K j).eval s := by
    rw [← Chebyshev.aeval_S (R := k), ← aeval_algHom_apply φ S, hS, Chebyshev.aeval_S]
  obtain ⟨c, _, _, hc, _, _⟩ := rational_constant_of_natAbs hn (s := S) (t := T) (c2 := C) (by
    apply (show Function.Injective φ from φ.injective)
    simpa only [map_add, map_sub, map_pow, map_mul, map_ofNat, hS, hT, hC] using h32) (by
    apply (show Function.Injective φ from φ.injective)
    simpa only [map_mul, map_sub, map_add, map_one, map_ofNat, hcheb, hT, hC] using h33) (by
    intro h
    apply hd
    simpa only [map_mul, map_add, map_sub, map_ofNat, hT, hC, map_zero] using congrArg φ h)
  have h := (congrArg φ hc).trans (φ.commutes c)
  rw [hS] at h
  exact hs (h ▸ isAlgebraic_algebraMap c)

private theorem not_mem_traceField {n : ℤ} (hn : 5 ≤ n.natAbs) {s t c2 : K}
    (hs : Transcendental k s) (h32 : s = 2 + t ^ 2 * ((t - 2) * (t + 2 - c2)))
    (h33 : (Chebyshev.S K (n - 2)).eval s =
      (Chebyshev.S K (n - 1)).eval s * (1 - t * (t - 1) * (t + 2 - c2)))
    (hd : (t - 2) * (t + 2 - c2) ≠ 0) : t ∉ k⟮s⟯ := by
  intro ht
  let e := RatFunc.algEquivOfTranscendental s hs
  let φ := k⟮s⟯.val.comp e.toAlgHom
  let T := e.symm ⟨t, ht⟩
  have hX : φ RatFunc.X = s := RatFunc.algEquivOfTranscendental_X s hs
  have hT : φ T = t := by simp [φ, T]
  obtain ⟨_, hc⟩ := curve_of_relation h32 h33 (S_eval_ne_zero h33) (s_ne_two h32 h33 hd)
  apply no_rational_model hn hs h32 h33 hd φ hX hT
    (C := T + 2 - (RatFunc.X - 2) / (T ^ 2 * (T - 2)))
  simpa only [map_add, map_sub, map_pow, map_mul, map_div₀, map_ofNat, hX, hT] using hc.symm

/-- **I.18, meridian trace.** At a generic point of (3.2)–(3.3) away from the reducible
locus, the squared meridian trace is transcendental over the constants. -/
theorem transcendental_meridianTraceSq {n : ℤ} (hn : 5 ≤ n.natAbs) {s t c2 : K}
    (hs : Transcendental k s) (h32 : s = 2 + t ^ 2 * ((t - 2) * (t + 2 - c2)))
    (h33 : (Chebyshev.S K (n - 2)).eval s =
      (Chebyshev.S K (n - 1)).eval s * (1 - t * (t - 1) * (t + 2 - c2)))
    (hd : (t - 2) * (t + 2 - c2) ≠ 0) : Transcendental k c2 := by
  intro hc
  have hconstants := TauCeti.isIntegrallyClosedIn_iff_forall_isAlgebraic.mp
    (TauCeti.isIntegrallyClosedIn_of_isAlgClosed (k := k) (A := K))
  obtain ⟨c, hc⟩ := hconstants c2 hc
  have ht : Transcendental k t := by
    intro ht
    obtain ⟨u, hu⟩ := hconstants t ht
    have he : s = algebraMap k K (2 + u ^ 2 * ((u - 2) * (u + 2 - c))) := by
      rw [h32, ← hu, ← hc]
      simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
    rw [he] at hs
    exact hs (isAlgebraic_algebraMap _)
  let φ : RatFunc k →ₐ[k] K := k⟮t⟯.val.comp (RatFunc.algEquivOfTranscendental t ht).toAlgHom
  have hX : φ RatFunc.X = t := RatFunc.algEquivOfTranscendental_X t ht
  have hC : φ (RatFunc.C c) = c2 := (φ.commutes c).trans hc
  let S : RatFunc k := 2 + RatFunc.X ^ 2 *
    ((RatFunc.X - 2) * (RatFunc.X + 2 - RatFunc.C c))
  have hS : φ S = s := by
    simpa only [S, map_add, map_sub, map_pow, map_mul, map_ofNat, hX, hC] using h32.symm
  exact no_rational_model hn hs h32 h33 hd φ hS hX hC

section Recovery

variable {R : Type*} [CommRing R]

private def denominator (s u a b : R) : R := u ^ 2 * (s - 2) * a * (a + 2 * b) ^ 2 * b

private def numerator (s u a b l : R) : R :=
  let c := a + 2 * b
  let e := a * b
  u ^ 2 * (s - 2) * ((s - 2) * b ^ 4 - 4 * b ^ 2 * e - e ^ 2 + c ^ 2 * e) -
    b ^ 4 * (l - 2)

/-- Reducing the fourth power of `bt` modulo its quadratic equation recovers the
coordinate `t` from the two traces `s` and `l`. -/
private theorem recover_t {s t u a b l : R}
    (hq : b * t ^ 2 - (a + 2 * b) * t + a = 0)
    (hl : l = 2 + u ^ 2 * (s - 2) * (s - 2 + 4 * t ^ 2 - t ^ 4)) :
    denominator s u a b * t = numerator s u a b l := by
  let c := a + 2 * b
  let e := a * b
  let z := b * t
  have h2 : z ^ 2 - c * z + e = 0 := by dsimp [z, c, e]; linear_combination b * hq
  have h4 : z ^ 4 - (c ^ 3 - 2 * c * e) * z - (e ^ 2 - c ^ 2 * e) = 0 := by
    linear_combination (z ^ 2 + c * z + c ^ 2 - e) * h2
  rw [hl]
  dsimp only [denominator, numerator]
  linear_combination (norm := (simp only [z, c, e]; ring))
    u ^ 2 * (s - 2) * (4 * b ^ 2 * h2 - h4)

end Recovery

/-- **I.18, longitude trace.** The trace formula for the preferred longitude
is transcendental on every component with transcendental `s`. Indeed `s` and
this trace recover `t` rationally. -/
theorem transcendental_longitudeTrace {n : ℤ} (hn : 5 ≤ n.natAbs) {s t c2 : K}
    (hs : Transcendental k s) (h32 : s = 2 + t ^ 2 * ((t - 2) * (t + 2 - c2)))
    (h33 : (Chebyshev.S K (n - 2)).eval s =
      (Chebyshev.S K (n - 1)).eval s * (1 - t * (t - 1) * (t + 2 - c2)))
    (hd : (t - 2) * (t + 2 - c2) ≠ 0) :
    Transcendental k (2 + (Chebyshev.S K (n - 1)).eval s ^ 2 * (s - 2) *
      (s - 2 + 4 * t ^ 2 - t ^ 4)) := by
  intro halg
  obtain ⟨l, hl⟩ := TauCeti.isIntegrallyClosedIn_iff_forall_isAlgebraic.mp
    (TauCeti.isIntegrallyClosedIn_of_isAlgClosed (k := k) (A := K)) _ halg
  let U := Chebyshev.S k (n - 1)
  let V := Chebyshev.S k (n - 2)
  let A := (X - 2) * U
  let B := U - V
  have hU : aeval s U ≠ 0 := by simpa only [U, Chebyshev.aeval_S] using S_eval_ne_zero h33
  have hs2 := sub_ne_zero.mpr (s_ne_two h32 h33 hd)
  have hA : aeval s A ≠ 0 := by
    simpa only [A, map_mul, map_sub, aeval_X, map_ofNat] using mul_ne_zero hs2 hU
  have hB2 : B.eval 2 = 1 := by
    simp only [B, U, V, eval_sub, Chebyshev.S_eval_two]
    push_cast
    ring
  have hB : aeval s B ≠ 0 := by
    intro h
    exact hs ⟨B, fun h0 ↦ by simp [h0] at hB2, h⟩
  have hC : aeval s (A + 2 * B) ≠ 0 := by
    intro h
    apply hs ⟨_, ?_, h⟩
    intro h0
    have he := congrArg (Polynomial.eval (2 : k)) h0
    simp [A, hB2] at he
  have hq : aeval s B * t ^ 2 - (aeval s A + 2 * aeval s B) * t + aeval s A = 0 := by
    have ha : aeval s A = t ^ 2 * ((t - 2) * (t + 2 - c2)) * aeval s U := by
      simp only [A, map_mul, map_sub, aeval_X, map_ofNat]
      linear_combination aeval s U * h32
    have hb : aeval s B = aeval s U * (t * (t - 1) * (t + 2 - c2)) := by
      simp only [B, U, V, map_sub, Chebyshev.aeval_S]
      linear_combination -h33
    rw [ha, hb]
    ring
  let D := denominator X U A B
  let N := numerator X U A B (Polynomial.C l)
  have hrec : aeval s D * t = aeval s N := by
    have h := recover_t hq (u := aeval s U) (by simpa only [U, Chebyshev.aeval_S] using hl)
    simpa only [D, N, denominator, numerator, map_pow, map_mul, map_sub, map_add, aeval_X,
      aeval_C, map_ofNat] using h
  have hD : aeval s D ≠ 0 := by
    simp only [D, denominator, map_mul, map_pow, map_sub, map_add, aeval_X, map_ofNat] at hC ⊢
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hU) hs2) hA)
      (pow_ne_zero _ hC)) hB
  have hmem (P : k[X]) : aeval s P ∈ k⟮s⟯ :=
    algebra_adjoin_le_adjoin k {s} (P.aeval_mem_adjoin_singleton k s)
  apply not_mem_traceField hn hs h32 h33 hd
  rw [show t = aeval s N / aeval s D from (eq_div_iff hD).mpr ((mul_comm _ _).trans hrec)]
  exact k⟮s⟯.div_mem (hmem N) (hmem D)

omit [IsAlgClosed k] in
/-- Every transcendental value of the word trace lifts to a point of the irreducible
locus when the ambient field is algebraically closed. -/
theorem exists_generic_coordinates [IsAlgClosed K] {n : ℤ} (hn : n ≠ 0) {s : K}
    (hs : Transcendental k s) :
    ∃ t c2 : K, s = 2 + t ^ 2 * ((t - 2) * (t + 2 - c2)) ∧
      (Chebyshev.S K (n - 2)).eval s =
        (Chebyshev.S K (n - 1)).eval s * (1 - t * (t - 1) * (t + 2 - c2)) ∧
      (t - 2) * (t + 2 - c2) ≠ 0 := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  let U := (Chebyshev.S K (n - 1)).eval s
  let V := (Chebyshev.S K (n - 2)).eval s
  have hU : U ≠ 0 := by
    intro h
    apply hs ⟨Chebyshev.S k (n - 1), ?_, by simpa only [Chebyshev.aeval_S] using h⟩
    intro he
    have h2 := congrArg (Polynomial.eval (2 : k)) he
    rw [Chebyshev.S_eval_two, eval_zero] at h2
    exact hn (by exact_mod_cast (show (n : k) = 0 by push_cast at h2; linear_combination h2))
  have hUV : U - V ≠ 0 := by
    intro h
    apply hs ⟨Chebyshev.S k (n - 1) - Chebyshev.S k (n - 2), ?_, ?_⟩
    · intro he
      have h2 := congrArg (Polynomial.eval (2 : k)) he
      simp only [eval_sub, Chebyshev.S_eval_two, eval_zero] at h2
      push_cast at h2
      exact one_ne_zero (α := k) (by linear_combination h2)
    · simpa only [map_sub, Chebyshev.aeval_S] using h
  have hs2 : s ≠ 2 := by
    rintro rfl
    exact hs (by simpa only [map_ofNat] using (isAlgebraic_algebraMap (A := K) (2 : k)))
  let L := (1 - V / U) / (s - 2)
  have hL : L ≠ 0 := by
    apply div_ne_zero _ (sub_ne_zero.mpr hs2)
    intro h
    have he := (div_eq_iff hU).mp (sub_eq_zero.mp h).symm
    exact hUV (by linear_combination -he)
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq ((1 + 2 * L) ^ 2 - 4 * L) (n := 2) (by decide)
  let y := (1 + 2 * L + d) / 2
  have hy : y ^ 2 - (1 + 2 * L) * y + L = 0 := by
    dsimp only [y]
    linear_combination hd / 4
  have hy0 : y ≠ 0 := by intro h; simp [h, hL] at hy
  have ht2 : y⁻¹ ≠ 2 := by
    intro h
    have he : y = (2 : K)⁻¹ := by rw [← h, inv_inv]
    rw [he] at hy
    have : (1 : K) = 0 := by linear_combination -4 * hy
    exact one_ne_zero this
  let t := y⁻¹
  let c2 := t + 2 - (s - 2) / (t ^ 2 * (t - 2))
  have ht0 : t ≠ 0 := inv_ne_zero hy0
  obtain ⟨h32, h33⟩ := relation_of_curve (s := s) (t := t) (c2 := c2) ht0 ht2 hs2 hU
    (by simpa only [t, inv_inv] using hy) rfl
  refine ⟨t, c2, h32, h33, ?_⟩
  intro h
  rw [h, mul_zero, add_zero] at h32
  exact hs2 h32

end ExoticS4.Characters.DoubleTwist
