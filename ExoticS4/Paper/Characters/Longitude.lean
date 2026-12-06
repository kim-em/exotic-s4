module

public import ExoticS4.Paper.Characters.DoubleTwist
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# A nontrivial longitude on the double-twist character curve

At `s = tr w = -2`, the relator reduces to a quadratic equation in
`t = tr (u v⁻¹)`. A real root gives an irreducible complex representation.
Its longitude has real trace `2 + 4n²(t² - 2)² > 2`. This realizes the
nonvanishing required in X, Section 3.2, for every nonzero power of the longitude.
-/

@[expose] public section

namespace ExoticS4.Characters.DoubleTwist

open Matrix Polynomial SL2

local notation "SL₂" => Matrix.SpecialLinearGroup (Fin 2)

section Traces

variable {R : Type*} [CommRing R]

private abbrev defect (a b : SL₂ R) : R := tr (a * b * a⁻¹ * b⁻¹) - 2

private theorem defect_symm (a b : SL₂ R) : defect a b = defect b a := by
  have h : a * b * a⁻¹ * b⁻¹ = (b * a * b⁻¹ * a⁻¹)⁻¹ := by group
  simp only [defect, h, tr_inv]

private theorem defect_zpow_right (a b : SL₂ R) (n : ℤ) :
    defect a (b ^ n) = ((Chebyshev.S R (n - 1)).eval (tr b)) ^ 2 * defect a b := by
  let k := (Chebyshev.S R (n - 1)).eval (tr b)
  have h : a.val * (b ^ n).val - (b ^ n).val * a.val =
      k • (a.val * b.val - b.val * a.val) := by
    rw [coe_zpow]
    simp only [k, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul, smul_sub]
    abel
  rw [defect, defect, trace_commutator_sub_two, trace_commutator_sub_two, h, det_smul]
  simp [k, Fintype.card_fin]

private theorem defect_sq_right (a b : SL₂ R) :
    defect a (b ^ 2) = tr b ^ 2 * defect a b := by
  simpa using defect_zpow_right a b 2

/-- Trace of the preferred longitude, expressed in the two coordinates `s = tr w`
and `t = tr (u v⁻¹)` of the double-twist curve. -/
theorem longitude_trace (u v : SL₂ R) (hc : tr u = tr v) (n : ℤ) :
    let s := tr (w u v)
    let t := tr (u * v⁻¹)
    tr (w v u ^ n * w u v ^ n) =
      2 + ((Chebyshev.S R (n - 1)).eval s) ^ 2 * (s - 2) * (s - 2 + 4*t^2 - t^4) := by
  let a := v * u⁻¹
  let b := v⁻¹ * u
  let t := tr (u * v⁻¹)
  let d := defect u v
  have hat : tr a = t := by
    change tr (v * u⁻¹) = tr (u * v⁻¹)
    rw [← tr_inv (u * v⁻¹), _root_.mul_inv_rev, inv_inv]
  have hbt : tr b = t := tr_mul_comm _ _
  have hab : tr (a * b) = d + 2 := by
    have h : a * b = (v * u⁻¹ * v⁻¹) * u := by simp [a, b, mul_assoc]
    rw [h, tr_mul_comm]
    simp only [d, defect, mul_assoc, sub_add_cancel]
  have hd : defect a b = d * (d + 4 - t ^ 2) := by
    rw [defect, trace_commutator, hat, hbt, hab]
    ring
  have hs : tr (w u v) - 2 = t ^ 2 * d := by
    rw [tr_w hc rfl, show d = (t - 2) * (t + 2 - tr v ^ 2) from trace_commutator_eq hc rfl]
    dsimp [t]
    ring
  have hw : w v u = (a ^ 2)⁻¹ * (w u v)⁻¹ * ((a ^ 2)⁻¹)⁻¹ := by
    have ha : u * v⁻¹ = a⁻¹ := by simp [a, _root_.mul_inv_rev]
    have hb : u⁻¹ * v = b⁻¹ := by simp [b, _root_.mul_inv_rev]
    change (u * v⁻¹)^2 * (u⁻¹ * v)^2 = (a^2)⁻¹ * (a^2 * b^2)⁻¹ * ((a^2)⁻¹)⁻¹
    calc
      _ = (a ^ 2)⁻¹ * (b ^ 2)⁻¹ :=
        congrArg₂ (· * ·) ((congrArg (· ^ 2) ha).trans (_root_.inv_pow _ _))
          ((congrArg (· ^ 2) hb).trans (_root_.inv_pow _ _))
      _ = _ := by rw [_root_.mul_inv_rev (a ^ 2) (b ^ 2)]; group
  have hconj : tr (w v u ^ n * w u v ^ n) - 2 = defect (a ^ 2) (w u v ^ n) := by
    rw [hw, conj_zpow, inv_inv, _root_.inv_zpow]
    let x := a ^ 2
    let y := w u v ^ n
    change tr (x⁻¹ * y⁻¹ * x * y) - 2 = defect x y
    have e : x⁻¹ * y⁻¹ * x * y =
        (x*y)⁻¹ * (x*y*x⁻¹*y⁻¹) * ((x*y)⁻¹)⁻¹ := by group
    rw [e, tr_conj]
  have hww : defect (a ^ 2) (w u v) = defect (a ^ 2) (b ^ 2) := by
    exact congrArg (· - 2) (trace_commutator_mul_self (a ^ 2) (b ^ 2))
  rw [defect_zpow_right, hww, defect_sq_right, defect_symm (a ^ 2) b, defect_sq_right,
    ← defect_symm a b, hbt, hat, hd] at hconj
  dsimp only
  rw [hs]
  linear_combination hconj

end Traces

/-- The two scalar equations at `s = -2`. Here `x` will be the twist exponent. -/
private theorem real_parameters (x : ℝ) (hx : x ≠ 0) :
    ∃ t c2 : ℝ, t ^ 2 ≠ 2 ∧ c2 ≠ 4 ∧
      -2 = 2 + t ^ 2 * ((t - 2) * (t + 2 - c2)) ∧
      x - 1 = -x * (1 - t * (t - 1) * (t + 2 - c2)) := by
  let D := (2*x)^2 + (2*x - 1)^2
  have hD : 0 ≤ D := add_nonneg (sq_nonneg _) (sq_nonneg _)
  let t := 4*x / (1 + Real.sqrt D)
  have hpos : 0 < 1 + Real.sqrt D := by positivity
  have hsqrt := Real.sq_sqrt hD
  have hquad : (2*x - 1)*t^2 + 2*t - 4*x = 0 := by
    dsimp only [t]
    field_simp [hpos.ne']
    dsimp only [D] at hsqrt ⊢
    linear_combination -4*x*hsqrt
  have ht0 : t ≠ 0 := by intro h; rw [h] at hquad; apply hx; linarith
  have ht2 : t - 2 ≠ 0 := by
    intro h
    rw [sub_eq_zero.mp h] at hquad
    apply hx
    linarith
  have htt : t ^ 2 ≠ 2 := by
    intro h
    rw [h] at hquad
    have ht : t = 1 := by linarith
    norm_num [ht] at h
  let c2 := t + 2 + 4 / (t ^ 2 * (t - 2))
  have hprod : t ^ 2 * ((t - 2) * (t + 2 - c2)) = -4 := by
    dsimp only [c2]
    field_simp [ht0, ht2]
    ring
  have hc : c2 ≠ 4 := by
    intro h
    rw [h] at hprod
    nlinarith [sq_nonneg (t*(t-2))]
  refine ⟨t, c2, htt, hc, by linarith, ?_⟩
  apply mul_right_cancel₀ (mul_ne_zero ht0 ht2)
  linear_combination hquad - x*(t-1)*hprod

/-- A squared trace away from four has a regular semisimple eigenvalue parameter. -/
theorem exists_trace_parameter {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    {c2 : K} (hc : c2 ≠ 4) :
    ∃ q : K, q ≠ 0 ∧ q ^ 2 ≠ 1 ∧ (q + q⁻¹) ^ 2 = c2 := by
  obtain ⟨c, hc2⟩ := IsAlgClosed.exists_pow_nat_eq c2 (n := 2) (by decide)
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (c^2 - 4) (n := 2) (by decide)
  let q := (c+d)/2
  have he : q^2 - c*q + 1 = 0 := by dsimp only [q]; linear_combination hd/4
  have hq : q ≠ 0 := by intro h; norm_num [h] at he
  have hqc : q + q⁻¹ = c := by field_simp [hq]; linear_combination he
  refine ⟨q, hq, ?_, by rw [hqc, hc2]⟩
  intro h
  have e : c*q = 2 := by linear_combination h - he
  apply hc
  calc
    c2 = c ^ 2 * q ^ 2 := by rw [h, mul_one, hc2]
    _ = (c*q) ^ 2 := by ring
    _ = 4 := by rw [e]; norm_num

/-- A real trace greater than two stays greater than two at every positive power.
The recurrence is the two-dimensional trace identity. -/
private theorem pow_trace_increasing {g : SL₂ ℂ} {s : ℝ} (hs : 2 < s) (hg : tr g = (s : ℂ))
    (k : ℕ) : ∃ a b : ℝ, tr (g ^ k) = (a : ℂ) ∧ tr (g ^ (k+1)) = (b : ℂ) ∧ 2 ≤ a ∧ a < b := by
  induction k with
  | zero => exact ⟨2, s, by simp, by simpa using hg, le_rfl, hs⟩
  | succ k ih =>
    obtain ⟨a, b, ha, hb, ha2, hab⟩ := ih
    have hrec := trace_mul_add_trace_mul_inv (g ^ (k+1)) g
    rw [← pow_succ, show g ^ (k+1) * g⁻¹ = g^k by rw [pow_succ, mul_assoc, mul_inv_cancel, mul_one],
      ha, hb, hg] at hrec
    refine ⟨b, b*s-a, hb, ?_, ha2.trans hab.le, ?_⟩
    · push_cast
      linear_combination hrec
    · nlinarith [mul_pos (by linarith : 0 < b) (sub_pos.mpr hs)]

private theorem zpow_trace_sq_ne_four {g : SL₂ ℂ} {s : ℝ} (hs : 2 < s) (hg : tr g = (s : ℂ))
    {m : ℤ} (hm : m ≠ 0) : tr (g^m)^2 ≠ 4 := by
  have hpos (k : ℕ) : tr (g^(k+1))^2 ≠ 4 := by
    obtain ⟨a, b, _, hb, ha2, hab⟩ := pow_trace_increasing hs hg k
    rw [hb]
    exact_mod_cast (show b^2 ≠ 4 by nlinarith [sq_nonneg (b-2)])
  cases m with
  | ofNat k =>
    cases k with
    | zero => exact (hm rfl).elim
    | succ k => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using hpos k
  | negSucc k => simpa [zpow_negSucc] using hpos k

/-- For every even nonzero twist exponent there is one irreducible representation at
which every nonzero power of the preferred longitude has squared trace different from four. -/
theorem exists_longitude_trace_ne {n : ℤ} (hn : n ≠ 0) (heven : Even n) :
    ∃ u v : SL₂ ℂ, tr u = tr v ∧ w u v ^ n * u * (w u v ^ n)⁻¹ = v ∧
      tr (u * v * u⁻¹ * v⁻¹) ≠ 2 ∧ ∀ m : ℤ, m ≠ 0 →
        tr ((w v u ^ n * w u v ^ n) ^ m) ^ 2 ≠ 4 := by
  obtain ⟨t, c2, ht, hc, h32, h33⟩ := real_parameters (n : ℝ) (by exact_mod_cast hn)
  obtain ⟨q, hq, hq1, hqt⟩ := exists_trace_parameter (c2 := (c2 : ℂ)) (by exact_mod_cast hc)
  have hS1 : (Chebyshev.S ℂ (n-1)).eval (-2) = -(n : ℂ) := by
    obtain ⟨j, hj⟩ := heven
    have ho : Odd (n-1) := ⟨j-1, by omega⟩
    rw [Chebyshev.S_eval_neg_two, Int.negOnePow_odd _ ho]
    push_cast
    ring
  have hS2 : (Chebyshev.S ℂ (n-2)).eval (-2) = (n : ℂ) - 1 := by
    obtain ⟨j, hj⟩ := heven
    have he : Even (n-2) := ⟨j-1, by omega⟩
    rw [Chebyshev.S_eval_neg_two, Int.negOnePow_even _ he]
    push_cast
    ring
  obtain ⟨u, v, _, hu, hv, htuv, hsw, hrel⟩ :=
    exists_representation (n := n) (s := -2) (t := (t : ℂ)) hq hq1
      (by rw [hqt]; exact_mod_cast h32)
      (by rw [hS1, hS2, hqt]; exact_mod_cast h33)
  have huv := hu.trans hv.symm
  refine ⟨u, v, huv, hrel, ?_, ?_⟩
  · intro h
    have e := trace_commutator_eq hu hv
    rw [h, sub_self, htuv, hqt] at e
    have eqn : (-2 : ℂ) = 2 + (t : ℂ)^2 * ((t-2)*(t+2-c2) : ℝ) := by exact_mod_cast h32
    push_cast at eqn
    rw [← e] at eqn
    norm_num at eqn
  · let s := 2 + 4*(n : ℝ)^2*(t^2 - 2)^2
    have hs : 2 < s := by
      have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
      dsimp only [s]
      have h := mul_pos (sq_pos_of_ne_zero hn') (sq_pos_of_ne_zero (sub_ne_zero.mpr ht))
      linarith
    have hg : tr (w v u ^ n * w u v ^ n) = (s : ℂ) := by
      rw [longitude_trace u v huv n]
      rw [hsw, htuv, hS1]
      dsimp only [s]
      push_cast
      ring
    exact fun m hm => zpow_trace_sq_ne_four hs hg hm

end ExoticS4.Characters.DoubleTwist
