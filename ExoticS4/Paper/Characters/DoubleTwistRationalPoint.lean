module

public import ExoticS4.Paper.Characters.DoubleTwist
public import ExoticS4.Paper.Characters.DoubleTwistDiscriminant
public import Mathlib.FieldTheory.RatFunc.IntermediateField
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree
public import TauCeti.FieldTheory.FunctionField.Consequences.GenusZero
public import TauCeti.FieldTheory.FunctionField.Hyperelliptic.Genus.Basic

/-!
# Rational points on the double-twist character curve

Equations (3.2) and (3.3) give a point on the squarefree model of the double cover.
When its first coordinate is constant, equation (3.4) recovers the other coordinates
as constants.
-/

@[expose] public section

open Polynomial

namespace ExoticS4.Characters.DoubleTwist

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

private theorem discriminant_square_of_relation {s t c2 : K} {n : ℤ}
    (h32 : s = 2 + t ^ 2 * ((t - 2) * (t + 2 - c2)))
    (h33 : (Chebyshev.S K (n - 2)).eval s =
      (Chebyshev.S K (n - 1)).eval s * (1 - t * (t - 1) * (t + 2 - c2)))
    (hd : (t - 2) * (t + 2 - c2) ≠ 0) :
    ∃ z : K, z ^ 2 = aeval s
      (((X - 2) * Chebyshev.S k (n - 1)) ^ 2 +
        (Chebyshev.C k n - (X - 2) * Chebyshev.S k (n - 1)) ^ 2) := by
  let S1 := (Chebyshev.S K (n - 1)).eval s
  let S2 := (Chebyshev.S K (n - 2)).eval s
  let A := (s - 2) * S1
  let B := S1 - S2
  have hs := s_ne_two h32 h33 hd
  have h1 := S_eval_ne_zero h33
  have hA : A ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hs) h1
  have hL : (1 - S2 / S1) / (s - 2) = B / A := by
    change (1 - S2 / S1) / (s - 2) = (S1 - S2) / ((s - 2) * S1)
    field_simp [show S1 ≠ 0 from h1, sub_ne_zero.mpr hs]
  obtain ⟨hq, _⟩ := curve_of_relation h32 h33 h1 hs
  rw [hL] at hq
  have hq' : A * t⁻¹ ^ 2 - (A + 2 * B) * t⁻¹ + B = 0 := by
    have hclear (y : K) : A * y ^ 2 - (A + 2 * B) * y + B =
        A * (y ^ 2 - (1 + 2 * (B / A)) * y + B / A) := by
      field_simp [hA]
    rw [hclear, hq, mul_zero]
  have hC : (Chebyshev.C K n).eval s - A = 2 * B := by
    have hr := congrArg (Polynomial.eval s) (Chebyshev.S_eq K n)
    rw [Chebyshev.C_eq_S_sub_X_mul_S]
    simp only [eval_sub, eval_mul, eval_X, eval_ofNat] at hr ⊢
    dsimp only [A, B, S1, S2]
    linear_combination 2 * hr
  refine ⟨2 * A * t⁻¹ - A - 2 * B, ?_⟩
  simp only [map_add, map_sub, map_pow, map_mul, aeval_X, map_ofNat, Chebyshev.aeval_S,
    Chebyshev.aeval_C]
  change _ = A ^ 2 + ((Chebyshev.C K n).eval s - A) ^ 2
  rw [hC]
  linear_combination 4 * A * hq'

/-- A solution with transcendental first coordinate gives a point on a squarefree
hyperelliptic model of degree at least `|n| - 2`. -/
theorem exists_squarefree_model_point [IsAlgClosed k] [CharZero k] {s t c2 : K} {n : ℤ}
    (hn : n ≠ 0) (hs : Transcendental k s)
    (h32 : s = 2 + t ^ 2 * ((t - 2) * (t + 2 - c2)))
    (h33 : (Chebyshev.S K (n - 2)).eval s =
      (Chebyshev.S K (n - 1)).eval s * (1 - t * (t - 1) * (t + 2 - c2)))
    (hd : (t - 2) * (t + 2 - c2) ≠ 0) :
    ∃ (f : k[X]) (y : K), Squarefree f ∧ n.natAbs ≤ f.natDegree + 2 ∧
      y ^ 2 = aeval s f := by
  obtain ⟨z, hz⟩ := discriminant_square_of_relation (k := k) h32 h33 hd
  obtain ⟨g, f, hg, hf, hdegree, hgf⟩ := exists_squarefree_discriminant (k := k) hn
  rw [hgf, map_mul, map_pow] at hz
  have hgs : aeval s g ≠ 0 := fun h ↦ hs ⟨g, hg, h⟩
  refine ⟨f, z / aeval s g, hf, hdegree, ?_⟩
  field_simp [hgs]
  linear_combination hz

/-- Once `s` is constant, the reciprocal of `t` satisfies a quadratic equation
over the constant field, and (3.4) then expresses `c²` in the constants. -/
theorem remaining_coordinates_constant {s t c2 : RatFunc k} {n : ℤ} {s₀ : k}
    (hs₀ : s = RatFunc.C s₀)
    (h32 : s = 2 + t ^ 2 * ((t - 2) * (t + 2 - c2)))
    (h33 : (Chebyshev.S (RatFunc k) (n - 2)).eval s =
      (Chebyshev.S (RatFunc k) (n - 1)).eval s * (1 - t * (t - 1) * (t + 2 - c2)))
    (hd : (t - 2) * (t + 2 - c2) ≠ 0) :
    ∃ t₀ c₀ : k, t = RatFunc.C t₀ ∧ c2 = RatFunc.C c₀ := by
  have hs := s_ne_two h32 h33 hd
  obtain ⟨hq, hc⟩ := curve_of_relation h32 h33 (S_eval_ne_zero h33) hs
  let L := (1 - (Chebyshev.S k (n - 2)).eval s₀ / (Chebyshev.S k (n - 1)).eval s₀) / (s₀ - 2)
  have hL : (1 - (Chebyshev.S (RatFunc k) (n - 2)).eval s /
      (Chebyshev.S (RatFunc k) (n - 1)).eval s) / (s - 2) = RatFunc.C L := by
    have hS (j : ℤ) : (Chebyshev.S (RatFunc k) j).eval s =
        RatFunc.C ((Chebyshev.S k j).eval s₀) := by
      rw [← Chebyshev.aeval_S (R := k), hs₀]
      exact aeval_algebraMap_apply_eq_algebraMap_eval s₀ _
    rw [hS, hS, hs₀]
    simp only [L, map_sub, map_div₀, map_one, map_ofNat]
  rw [hL] at hq
  have hconst : ∃ c : k, t⁻¹ = RatFunc.C c := by
    by_contra he
    apply RatFunc.transcendental_of_ne_C _ he
    let Q := Polynomial.C (1 : k) * X ^ 2 + Polynomial.C (-(1 + 2 * L)) * X + Polynomial.C L
    have hdeg : Q.natDegree = 2 := natDegree_quadratic one_ne_zero
    refine ⟨Q, ne_zero_of_natDegree_gt (n := 0) (by omega), ?_⟩
    simp only [Q, map_add, map_mul, map_pow, aeval_C, map_one, one_mul, aeval_X, map_neg,
      map_ofNat, RatFunc.algebraMap_eq_C]
    linear_combination hq
  obtain ⟨c, hy⟩ := hconst
  have ht : t = RatFunc.C c⁻¹ := by rw [map_inv₀, ← hy, inv_inv]
  refine ⟨c⁻¹, c⁻¹ + 2 - (s₀ - 2) / ((c⁻¹)^2 * (c⁻¹ - 2)), ht, ?_⟩
  rw [hc, ht, hs₀]
  simp only [map_sub, map_add, map_ofNat, map_div₀, map_mul, map_pow]

open IntermediateField TauCeti in
private theorem not_transcendental_of_hyperelliptic [CharZero k] {f : k[X]} (hf : Squarefree f)
    (hdeg : 3 ≤ f.natDegree) {s y : RatFunc k} (hy : y ^ 2 = aeval s f) :
    ¬ Transcendental k s := by
  intro hs
  let F := k⟮y, s⟯
  let Y : F := AdjoinPair.gen₁ k y s
  let S : F := AdjoinPair.gen₂ k y s
  have hS : Transcendental k S := (transcendental_algHom_iff F.val F.val.injective).mp
    (show Transcendental k (F.val S) from hs)
  have hgen : k⟮Y, S⟯ = ⊤ := by
    apply lift_injective F
    rw [lift_adjoin, lift_top, Set.image_insert_eq, Set.image_singleton]
    rfl
  let := ratFuncAlgebraOfTranscendental hS
  let := isScalarTower_ratFuncAlgebraOfTranscendental hS
  have heq : Y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f) := by
    rw [← RatFunc.aeval_X_left_eq_algebraMap, ← Polynomial.aeval_algebraMap_apply,
      algebraMap_ratFuncAlgebraOfTranscendental_X hS]
    apply F.val.injective
    change F.val (Y ^ 2) = F.val (aeval S f)
    rw [map_pow, ← aeval_algHom_apply F.val S f]
    exact hy
  have hg := genus_eq_of_sq_eq (by norm_num : (2 : k) ≠ 0) hf (by omega)
    (adjoin_eq_top_ratFunc_of_adjoin_pair_eq_top hS hgen) heq
  rw [genus_eq_zero_of_algHom_ratFunc F.val] at hg
  omega

/-- Every rational point in the irreducible locus is constant when `|n| ≥ 5`.
The squarefree model has positive genus, whereas a subfield of `k(τ)` has genus zero. -/
theorem rational_constant_of_natAbs [IsAlgClosed k] [CharZero k] {n : ℤ} (hn : 5 ≤ n.natAbs)
    {s t c2 : RatFunc k} (h32 : s = 2 + t ^ 2 * ((t - 2) * (t + 2 - c2)))
    (h33 : (Chebyshev.S (RatFunc k) (n - 2)).eval s =
      (Chebyshev.S (RatFunc k) (n - 1)).eval s * (1 - t * (t - 1) * (t + 2 - c2)))
    (hd : (t - 2) * (t + 2 - c2) ≠ 0) :
    ∃ s₀ t₀ c₀ : k, s = RatFunc.C s₀ ∧ t = RatFunc.C t₀ ∧ c2 = RatFunc.C c₀ := by
  have hconst : ∃ c : k, s = RatFunc.C c := by
    by_contra h
    have hs := RatFunc.transcendental_of_ne_C s h
    obtain ⟨f, y, hf, hdegree, hy⟩ := exists_squarefree_model_point (by rintro rfl; simp at hn)
      hs h32 h33 hd
    exact not_transcendental_of_hyperelliptic hf (by omega) hy hs
  obtain ⟨s₀, hs₀⟩ := hconst
  obtain ⟨t₀, c₀, ht, hc⟩ := remaining_coordinates_constant hs₀ h32 h33 hd
  exact ⟨s₀, t₀, c₀, hs₀, ht, hc⟩

end ExoticS4.Characters.DoubleTwist
