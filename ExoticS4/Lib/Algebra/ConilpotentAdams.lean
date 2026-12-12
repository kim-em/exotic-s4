/-
Convolution log/exp and generalized Adams operations `Ψ_s` on conilpotent / connected-filtered
bialgebras (Paper F Lemma 6.5, l.3895, l.3981–4008).
-/
module

public import ExoticS4.Lib.Algebra.ConilpotentPowerSeries

/-!
# Generalized Adams Operations on Conilpotent Bialgebras

Continuing `ExoticS4.Lib.Algebra.ConilpotentPowerSeries` (Paper F Lemma 6.5, l.3895, l.3981–4008):
constructs `adamsOp`, `convLog`, `convExp`, and proves invertibility `adamsOp_bijective_of_ne_zero`,
`adamsAlgEquiv`, and `adamsBialgEquiv` for every `d ≠ 0`.
-/

@[expose] public noncomputable section

namespace ExoticS4.ConilpotentAdamsTor

open TensorProduct Coalgebra Bialgebra WithConv
open ExoticS4.ConilpotentCoalgebra
open scoped Polynomial PowerSeries

/-! ### Section 4: Convolution log/exp and Adams operations `Ψ_s` (Paper F Lemma 6.5) -/

section AdamsOperations

/-- Power series identity over any `ℚ`-algebra: `(1 + X)^s = exp(s • log(1 + X))`. -/
theorem binomialSeries_eq_exp_subst_smul_log (k : Type*) [CommRing k] [Algebra ℚ k] (s : ℚ) :
    PowerSeries.binomialSeries k s =
      (PowerSeries.exp k).subst (algebraMap ℚ k s • PowerSeries.log k) := by
  have hconst_log : PowerSeries.constantCoeff (algebraMap ℚ k s • PowerSeries.log k) = 0 := by
    simp
  have hlog : PowerSeries.HasSubst (algebraMap ℚ k s • PowerSeries.log k) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' hconst_log
  have hderiv_smul :
      PowerSeries.derivative (algebraMap ℚ k s • PowerSeries.log k) =
        algebraMap ℚ k s • PowerSeries.derivative (PowerSeries.log k) :=
    PowerSeries.derivative.toLinearMap.map_smul (algebraMap ℚ k s) (PowerSeries.log k)
  have hderiv_rhs :
      PowerSeries.derivative ((PowerSeries.exp k).subst (algebraMap ℚ k s • PowerSeries.log k)) *
        (1 + PowerSeries.X) =
      algebraMap ℚ k s • ((PowerSeries.exp k).subst (algebraMap ℚ k s • PowerSeries.log k)) := by
    rw [PowerSeries.derivative_subst hlog, PowerSeries.derivative_exp, hderiv_smul,
      mul_smul_comm, smul_mul_assoc, mul_assoc, PowerSeries.derivative_log_mul_one_add_X, mul_one]
  have hconst_rhs :
      PowerSeries.constantCoeff
        ((PowerSeries.exp k).subst (algebraMap ℚ k s • PowerSeries.log k)) = 1 := by
    rw [PowerSeries.constantCoeff_eq,
      PowerSeries.constantCoeff_subst_of_constantCoeff_zero (by
        rw [← PowerSeries.constantCoeff_eq]; exact hconst_log),
      PowerSeries.constantCoeff_exp, map_one]
  ext n
  induction n with
  | zero =>
    rw [PowerSeries.binomialSeries_coeff, Ring.choose_zero_right, one_smul,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hconst_rhs]
  | succ n ih =>
    have hcoeff := congr_arg (PowerSeries.coeff n) hderiv_rhs
    have hmul : ∀ P : PowerSeries k,
        PowerSeries.coeff n (P * (1 + PowerSeries.X)) =
          PowerSeries.coeff n P + (if n = 0 then 0 else PowerSeries.coeff (n - 1) P) := by
      intro P
      rw [mul_add, mul_one, map_add]
      cases n with
      | zero => simp [PowerSeries.coeff_zero_mul_X]
      | succ m => simp [PowerSeries.coeff_succ_mul_X]
    rw [hmul, PowerSeries.coeff_derivative, PowerSeries.coeff_smul, smul_eq_mul] at hcoeff
    have hprev :
        (if n = 0 then 0 else PowerSeries.coeff (n - 1) (PowerSeries.derivative
          ((PowerSeries.exp k).subst (algebraMap ℚ k s • PowerSeries.log k)))) =
        (n : k) * PowerSeries.coeff n
          ((PowerSeries.exp k).subst (algebraMap ℚ k s • PowerSeries.log k)) := by
      cases n with
      | zero => simp
      | succ m =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel, PowerSeries.coeff_derivative, Nat.cast_add, Nat.cast_one]
        ring
    rw [hprev] at hcoeff
    have hstep :
        ((n + 1 : ℕ) : k) * PowerSeries.coeff (n + 1)
          ((PowerSeries.exp k).subst (algebraMap ℚ k s • PowerSeries.log k)) =
        (algebraMap ℚ k s - (n : k)) * PowerSeries.coeff n
          ((PowerSeries.exp k).subst (algebraMap ℚ k s • PowerSeries.log k)) := by
      rw [Nat.cast_add, Nat.cast_one]
      linear_combination hcoeff
    have hbinom_step :
        ((n + 1 : ℕ) : k) * PowerSeries.coeff (n + 1) (PowerSeries.binomialSeries k s) =
        (algebraMap ℚ k s - (n : k)) * PowerSeries.coeff n (PowerSeries.binomialSeries k s) := by
      simp only [PowerSeries.binomialSeries_coeff, Algebra.smul_def, mul_one]
      have hq : ((n + 1 : ℕ) : ℚ) * Ring.choose s (n + 1) = (s - (n : ℚ)) * Ring.choose s n := by
        rw [Ring.choose_eq_smul, Ring.choose_eq_smul, smul_eq_mul, smul_eq_mul]
        have hpoch :
            (descPochhammer ℤ (n + 1)).smeval s =
              (descPochhammer ℤ n).smeval s * (s - (n : ℚ)) := by
          rw [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
            Polynomial.smeval_X, Polynomial.smeval_natCast, pow_one, pow_zero, nsmul_eq_mul,
            mul_one]
        rw [hpoch, Nat.factorial_succ, Nat.cast_mul, mul_inv]
        have hne : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
        field_simp [hne]
      have hmap := congr_arg (algebraMap ℚ k) hq
      simpa only [map_mul, map_sub, map_natCast] using hmap
    rw [ih] at hbinom_step
    have heq :
        ((n + 1 : ℕ) : k) * PowerSeries.coeff (n + 1) (PowerSeries.binomialSeries k s) =
        ((n + 1 : ℕ) : k) * PowerSeries.coeff (n + 1)
          ((PowerSeries.exp k).subst (algebraMap ℚ k s • PowerSeries.log k)) :=
      hbinom_step.trans hstep.symm
    have hinv : algebraMap ℚ k ((n + 1 : ℕ) : ℚ)⁻¹ * ((n + 1 : ℕ) : k) = 1 := by
      have : ((n + 1 : ℕ) : k) = algebraMap ℚ k ((n + 1 : ℕ) : ℚ) := by simp
      rw [this, ← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)), map_one]
    have := congr_arg (algebraMap ℚ k ((n + 1 : ℕ) : ℚ)⁻¹ * ·) heq
    simpa only [← mul_assoc, hinv, one_mul] using this

variable {k H : Type*} [CommRing k] [Algebra ℚ k] [Ring H] [Bialgebra k H]

/-- The generalized Adams operation `Ψ_s` for any rational `s : ℚ` on a connected-filtered
bialgebra `(H, F)`: `Ψ_s(x) = ∑_j choose(s, j) • J^{* j}(x)`. -/
def adamsOp (F : ConnectedFiltration k H) (s : ℚ) : H →ₗ[k] H :=
  convEval F (PowerSeries.binomialSeries k s) (augProjEnd k H) augProjEnd_one

/-- The convolution logarithm `convLog F = ∑_{j ≥ 1} ((-1)^(j - 1) / j) • J^{* j}`. -/
def convLog (F : ConnectedFiltration k H) : H →ₗ[k] H :=
  convEval F (PowerSeries.log k) (augProjEnd k H) augProjEnd_one

/-- The convolution exponential `convExp F f hf = ∑_{j ≥ 0} (1 / j!) • f^{* j}` for `f 1 = 0`. -/
def convExp (F : ConnectedFiltration k H) (f : H →ₗ[k] H) (hf : f 1 = 0) : H →ₗ[k] H :=
  convEval F (PowerSeries.exp k) f hf

/-- Explicit finite-sum formula for `adamsOp F s` on `F.fil n` for any cutoff `N > n`. -/
theorem adamsOp_apply_of_mem_fil (F : ConnectedFiltration k H) (s : ℚ) {n N : ℕ} (hN : n < N)
    {x : H} (hx : x ∈ F.fil n) :
    adamsOp F s x =
      ∑ j ∈ Finset.range N, (algebraMap ℚ k (Ring.choose s j)) • augProjPow k H j x := by
  rw [adamsOp, convEval_apply_of_mem_fil F _ augProjEnd_one hN hx]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [PowerSeries.binomialSeries_coeff, Algebra.smul_def, mul_one, augProjPow]

theorem convLog_apply_of_mem_fil (F : ConnectedFiltration k H) {n N : ℕ} (hN : n < N)
    {x : H} (hx : x ∈ F.fil n) :
    convLog F x =
      ∑ j ∈ Finset.range N,
        (if j = 0 then (0 : k) else algebraMap ℚ k ((-1 : ℚ) ^ (j + 1) / j)) •
          augProjPow k H j x := by
  rw [convLog, convEval_apply_of_mem_fil F _ augProjEnd_one hN hx]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [PowerSeries.coeff_log, augProjPow]

theorem convExp_apply_of_mem_fil (F : ConnectedFiltration k H) {f : H →ₗ[k] H} (hf : f 1 = 0)
    {n N : ℕ} (hN : n < N) {x : H} (hx : x ∈ F.fil n) :
    convExp F f hf x =
      ∑ j ∈ Finset.range N,
        (algebraMap ℚ k ((j.factorial : ℚ)⁻¹)) • (toConv f ^ j).ofConv x := by
  rw [convExp, convEval_apply_of_mem_fil F _ hf hN hx]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [PowerSeries.coeff_exp]
  congr 1
  simp

theorem adamsOp_eq_of_connectedFiltration (F₁ F₂ : ConnectedFiltration k H) (s : ℚ) :
    adamsOp F₁ s = adamsOp F₂ s :=
  convEval_eq_of_connectedFiltration F₁ F₂ _ augProjEnd_one

theorem convLog_eq_of_connectedFiltration (F₁ F₂ : ConnectedFiltration k H) :
    convLog F₁ = convLog F₂ :=
  convEval_eq_of_connectedFiltration F₁ F₂ _ augProjEnd_one

@[simp]
theorem convLog_one (F : ConnectedFiltration k H) : convLog F 1 = 0 :=
  convEval_apply_one_eq_zero F PowerSeries.constantCoeff_log augProjEnd_one

@[simp]
theorem adamsOp_zero (F : ConnectedFiltration k H) :
    toConv (adamsOp F 0) = 1 := by
  rw [adamsOp, PowerSeries.binomialSeries_zero, convEval_one]

theorem adamsOp_zero_apply (F : ConnectedFiltration k H) (x : H) :
    adamsOp F 0 x = algebraMap k H (Coalgebra.counit (R := k) x) := by
  have h := congr_arg WithConv.ofConv (adamsOp_zero F)
  exact LinearMap.congr_fun h x

@[simp]
theorem adamsOp_one (F : ConnectedFiltration k H) :
    adamsOp F 1 = LinearMap.id := by
  apply WithConv.toConv_injective
  rw [adamsOp]
  have h1 : PowerSeries.binomialSeries k (1 : ℚ) = 1 + PowerSeries.X := by
    simpa using PowerSeries.binomialSeries_nat (R := ℚ) (A := k) 1
  rw [h1]
  change convEvalAlgHom F (augProjEnd k H) augProjEnd_one (1 + PowerSeries.X) = _
  rw [map_add, map_one]
  have hX : convEvalAlgHom F (augProjEnd k H) augProjEnd_one PowerSeries.X =
      toConv (augProjEnd k H) :=
    WithConv.ext (convEval_X F augProjEnd_one)
  rw [hX, toConv_id_eq_one_add_augProjEnd]

/-- For every `n : ℕ`, `adamsOp F n` is the `n`-th convolution power `id^{* n}`. -/
theorem adamsOp_nat (F : ConnectedFiltration k H) (n : ℕ) :
    toConv (adamsOp F (n : ℚ)) = toConv (LinearMap.id : H →ₗ[k] H) ^ n := by
  rw [adamsOp, PowerSeries.binomialSeries_nat]
  change convEvalAlgHom F (augProjEnd k H) augProjEnd_one ((1 + PowerSeries.X) ^ n) = _
  rw [map_pow, map_add, map_one]
  have hX : convEvalAlgHom F (augProjEnd k H) augProjEnd_one PowerSeries.X =
      toConv (augProjEnd k H) :=
    WithConv.ext (convEval_X F augProjEnd_one)
  rw [hX, ← toConv_id_eq_one_add_augProjEnd]

/-- Additive convolution law: `Ψ_{s + t} = Ψ_s ⋆ Ψ_t` for all `s, t : ℚ`. -/
theorem adamsOp_add_eq_convMul (F : ConnectedFiltration k H) (s t : ℚ) :
    toConv (adamsOp F (s + t)) = toConv (adamsOp F s) * toConv (adamsOp F t) := by
  rw [adamsOp, PowerSeries.binomialSeries_add, convEval_mul]
  rfl

/-- Takeuchi's antipode: `Ψ_{-1}` is the two-sided convolution inverse of `id_H`. -/
theorem adamsOp_neg_one_eq_antipode (F : ConnectedFiltration k H) :
    toConv (adamsOp F (-1)) * toConv (LinearMap.id : H →ₗ[k] H) = 1 ∧
      toConv (LinearMap.id : H →ₗ[k] H) * toConv (adamsOp F (-1)) = 1 := by
  constructor
  · rw [← adamsOp_one F, ← adamsOp_add_eq_convMul, neg_add_cancel, adamsOp_zero]
  · rw [← adamsOp_one F, ← adamsOp_add_eq_convMul, add_neg_cancel, adamsOp_zero]

/-- Exponential-logarithm formula: `Ψ_s = convExp (s • convLog)`. -/
theorem adamsOp_eq_convExp_smul_convLog (F : ConnectedFiltration k H) (s : ℚ) :
    adamsOp F s =
      convExp F (algebraMap ℚ k s • convLog F)
        (by rw [LinearMap.smul_apply, convLog_one, smul_zero]) := by
  rw [adamsOp, binomialSeries_eq_exp_subst_smul_log k s,
    convEval_subst F (PowerSeries.exp k) (algebraMap ℚ k s • PowerSeries.log k)
      (by simp) augProjEnd_one]
  have hsmul :
      convEval F (algebraMap ℚ k s • PowerSeries.log k) (augProjEnd k H) augProjEnd_one =
      algebraMap ℚ k s • convLog F := by
    have h := map_smul (convEvalAlgHom F (augProjEnd k H) augProjEnd_one)
      (algebraMap ℚ k s) (PowerSeries.log k)
    exact congr_arg WithConv.ofConv h
  simp only [convExp, hsmul]

theorem convExp_convLog (F : ConnectedFiltration k H) :
    convExp F (convLog F) (convLog_one F) = LinearMap.id := by
  have h := adamsOp_eq_convExp_smul_convLog F 1
  simpa [adamsOp_one] using h.symm

theorem convLog_convExp (F : ConnectedFiltration k H) {f : H →ₗ[k] H} (hf : f 1 = 0) :
    convEval F (PowerSeries.log k)
      (convExp F f hf - (1 : WithConv (H →ₗ[k] H)).ofConv)
      (by simp [convExp, convEval_apply_one]) = f := by
  have hsub :
      convExp F f hf - (1 : WithConv (H →ₗ[k] H)).ofConv =
      convEval F (PowerSeries.exp k - 1) f hf := by
    apply WithConv.toConv_injective
    change convEvalAlgHom F f hf (PowerSeries.exp k) - 1 =
      convEvalAlgHom F f hf (PowerSeries.exp k - 1)
    rw [map_sub, map_one]
  have h0 : PowerSeries.constantCoeff (PowerSeries.exp k - 1) = 0 := by
    simp [PowerSeries.constantCoeff_exp]
  have heval :
      convEval F (PowerSeries.log k) (convEval F (PowerSeries.exp k - 1) f hf)
        (convEval_apply_one_eq_zero F h0 hf) = f := by
    rw [← convEval_subst F (PowerSeries.log k) (PowerSeries.exp k - 1) h0 hf,
      PowerSeries.subst_log_exp_sub_one k, convEval_X F hf]
  simpa only [hsub] using heval

@[simp]
theorem counit_comp_adamsOp (F : ConnectedFiltration k H) (s : ℚ) :
    (Coalgebra.counit (R := k) (A := H)).comp (adamsOp F s) =
      Coalgebra.counit (R := k) (A := H) := by
  ext x
  obtain ⟨n, hx⟩ := F.exists_mem x
  rw [LinearMap.comp_apply, adamsOp_apply_of_mem_fil F s (Nat.lt_succ_self n) hx, map_sum]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    have hpos : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj
    rw [map_smul, ← LinearMap.comp_apply, counit_comp_augProjPow_eq_zero hpos,
      LinearMap.zero_apply, smul_zero]
  · intro h0
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h0

@[simp]
theorem counit_comp_convLog (F : ConnectedFiltration k H) :
    (Coalgebra.counit (R := k) (A := H)).comp (convLog F) = 0 := by
  ext x
  obtain ⟨n, hx⟩ := F.exists_mem x
  rw [LinearMap.comp_apply, convLog_apply_of_mem_fil F (Nat.lt_succ_self n) hx, map_sum,
    LinearMap.zero_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : j = 0
  · simp [hj]
  · have hpos : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj
    rw [map_smul, ← LinearMap.comp_apply, counit_comp_augProjPow_eq_zero hpos,
      LinearMap.zero_apply, smul_zero]

@[simp]
theorem adamsOp_map_one (F : ConnectedFiltration k H) (s : ℚ) :
    adamsOp F s 1 = 1 := by
  rw [adamsOp, convEval_apply_one, PowerSeries.binomialSeries_constantCoeff, map_one]

end AdamsOperations

section CommutativeAdams

variable {k H : Type*} [CommRing k] [Algebra ℚ k] [CommRing H] [Bialgebra k H]

/-- Over a commutative conilpotent bialgebra, every `adamsOp F s` is multiplicative. -/
theorem adamsOp_map_mul (F : ConnectedFiltration k H) (s : ℚ) (x y : H) :
    adamsOp F s (x * y) = adamsOp F s x * adamsOp F s y := by
  let : Module ℚ H := Module.compHom H (algebraMap ℚ k)
  obtain ⟨nx, hx⟩ := F.exists_mem x
  obtain ⟨ny, hy⟩ := F.exists_mem y
  obtain ⟨nxy, hxy⟩ := F.exists_mem (x * y)
  set N := max (max nx ny) nxy + 1
  have hsub : ∀ t : ℚ,
      adamsOp F t (x * y) - adamsOp F t x * adamsOp F t y =
      ∑ a ∈ (Finset.range N).disjSum (Finset.range N ×ˢ Finset.range N),
        (Sum.elim (fun j => binomPoly j) (fun ij => binomPoly ij.1 * binomPoly ij.2) a).eval t •
        Sum.elim (fun j => augProjPow k H j (x * y))
          (fun ij => -(augProjPow k H ij.1 x * augProjPow k H ij.2 y)) a := by
    intro t
    rw [Finset.sum_disjSum, Finset.sum_product]
    have hL : adamsOp F t (x * y) =
        ∑ j ∈ Finset.range N, (binomPoly j).eval t • augProjPow k H j (x * y) := by
      rw [adamsOp_apply_of_mem_fil F t (N := N) (by omega) hxy]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [binomPoly_eval]
      rfl
    have hR : adamsOp F t x * adamsOp F t y =
        ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
          ((binomPoly i).eval t * (binomPoly j).eval t) •
            (augProjPow k H i x * augProjPow k H j y) := by
      rw [adamsOp_apply_of_mem_fil F t (N := N) (by omega) hx,
        adamsOp_apply_of_mem_fil F t (N := N) (by omega) hy,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [binomPoly_eval, binomPoly_eval, smul_mul_smul_comm, ← map_mul]
      rfl
    rw [hL, hR, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Polynomial.eval_mul, smul_neg]
  have hnat : ∀ n : ℕ,
      adamsOp F (n : ℚ) (x * y) - adamsOp F (n : ℚ) x * adamsOp F (n : ℚ) y = 0 := by
    intro n
    have hφ : adamsOp F (n : ℚ) = ((toConv (AlgHom.id k H) ^ n).ofConv).toLinearMap := by
      apply WithConv.toConv_injective
      rw [adamsOp_nat, AlgHom.toLinearMap_convPow]
      rfl
    rw [hφ]
    change ((toConv (AlgHom.id k H) ^ n).ofConv) (x * y) -
      ((toConv (AlgHom.id k H) ^ n).ofConv) x * ((toConv (AlgHom.id k H) ^ n).ofConv) y = 0
    rw [map_mul, sub_self]
  have h0 := ratPolyFun_eq_zero_of_nat
    ((Finset.range N).disjSum (Finset.range N ×ˢ Finset.range N))
    (Sum.elim (fun j => binomPoly j) (fun ij => binomPoly ij.1 * binomPoly ij.2))
    (Sum.elim (fun j => augProjPow k H j (x * y))
      (fun ij => -(augProjPow k H ij.1 x * augProjPow k H ij.2 y)))
    (fun n => by rw [← hsub (n : ℚ)]; exact hnat n) s
  rw [← hsub s] at h0
  exact sub_eq_zero.mp h0

/-- The Adams operation `Ψ_s` bundled as a `k`-algebra endomorphism (for commutative `H`). -/
def adamsAlgHom (F : ConnectedFiltration k H) (s : ℚ) : H →ₐ[k] H where
  toFun := adamsOp F s
  map_one' := adamsOp_map_one F s
  map_mul' := adamsOp_map_mul F s
  map_zero' := map_zero (adamsOp F s)
  map_add' := map_add (adamsOp F s)
  commutes' r := by
    simp only [Algebra.algebraMap_eq_smul_one, map_smul, adamsOp_map_one]

@[simp]
theorem adamsAlgHom_toLinearMap (F : ConnectedFiltration k H) (s : ℚ) :
    (adamsAlgHom F s).toLinearMap = adamsOp F s :=
  rfl

@[simp]
theorem adamsAlgHom_apply (F : ConnectedFiltration k H) (s : ℚ) (x : H) :
    adamsAlgHom F s x = adamsOp F s x :=
  rfl

/-- Multiplicative composition law: `Ψ_s ∘ Ψ_t = Ψ_{s * t}` for all `s, t : ℚ`
(commutative conilpotent bialgebra). -/
theorem adamsOp_comp_adamsOp (F : ConnectedFiltration k H) (s t : ℚ) :
    (adamsOp F s).comp (adamsOp F t) = adamsOp F (s * t) := by
  let : Module ℚ H := Module.compHom H (algebraMap ℚ k)
  have hpow_adams : ∀ n : ℕ, toConv (adamsOp F s) ^ n = toConv (adamsOp F (s * (n : ℚ))) := by
    intro n
    induction n with
    | zero =>
      simp [adamsOp_zero]
    | succ m ih =>
      rw [pow_succ, ih, Nat.cast_succ, mul_add, mul_one, adamsOp_add_eq_convMul]
  have hnat : ∀ n : ℕ, (adamsOp F s).comp (adamsOp F (n : ℚ)) = adamsOp F (s * (n : ℚ)) := by
    intro n
    apply WithConv.toConv_injective
    have hpost :
        toConv ((adamsOp F s).comp (adamsOp F (n : ℚ))) =
        (adamsAlgHom F s).convPostcomp (toConv (adamsOp F (n : ℚ))) := rfl
    rw [hpost, adamsOp_nat, map_pow]
    have hid : (adamsAlgHom F s).convPostcomp (toConv (LinearMap.id : H →ₗ[k] H)) =
        toConv (adamsOp F s) := by
      apply WithConv.ext
      ext x
      rfl
    rw [hid, hpow_adams]
  ext x
  obtain ⟨n, hx⟩ := F.exists_mem x
  set N := n + 1
  have hpoly : ∀ u : ℚ,
      adamsOp F s (adamsOp F u x) - adamsOp F (s * u) x =
      ∑ a ∈ (Finset.range N).disjSum (Finset.range N),
        (Sum.elim (fun j => binomPoly j)
          (fun j => (binomPoly j).comp (Polynomial.C s * Polynomial.X)) a).eval u •
        Sum.elim (fun j => adamsOp F s (augProjPow k H j x))
          (fun j => -(augProjPow k H j x)) a := by
    intro u
    rw [Finset.sum_disjSum]
    have hL : adamsOp F s (adamsOp F u x) =
        ∑ j ∈ Finset.range N, (binomPoly j).eval u • adamsOp F s (augProjPow k H j x) := by
      rw [adamsOp_apply_of_mem_fil F u (Nat.lt_succ_self n) hx, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, binomPoly_eval]
      rfl
    have hR : adamsOp F (s * u) x =
        ∑ j ∈ Finset.range N,
          ((binomPoly j).comp (Polynomial.C s * Polynomial.X)).eval u • augProjPow k H j x := by
      rw [adamsOp_apply_of_mem_fil F (s * u) (Nat.lt_succ_self n) hx]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        binomPoly_eval]
      rfl
    rw [hL, hR, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [smul_neg]
  have h0 := ratPolyFun_eq_zero_of_nat
    ((Finset.range N).disjSum (Finset.range N))
    (Sum.elim (fun j => binomPoly j)
      (fun j => (binomPoly j).comp (Polynomial.C s * Polynomial.X)))
    (Sum.elim (fun j => adamsOp F s (augProjPow k H j x))
      (fun j => -(augProjPow k H j x)))
    (fun m => by
      rw [← hpoly (m : ℚ)]
      have hm := LinearMap.congr_fun (hnat m) x
      exact sub_eq_zero.mpr hm) t
  rw [← hpoly t] at h0
  exact sub_eq_zero.mp h0

theorem adamsOp_comp_adamsOp_apply (F : ConnectedFiltration k H) (s t : ℚ) (x : H) :
    adamsOp F s (adamsOp F t x) = adamsOp F (s * t) x :=
  LinearMap.congr_fun (adamsOp_comp_adamsOp F s t) x

/-- **Paper F Lemma 6.5**: For any nonzero rational `d : ℚ`, the Adams operation `Ψ_d` is
bijective with explicit two-sided inverse `Ψ_{d⁻¹}`. -/
theorem adamsOp_bijective_of_ne_zero (F : ConnectedFiltration k H) {d : ℚ} (hd : d ≠ 0) :
    Function.Bijective (adamsOp F d) := by
  refine ⟨Function.LeftInverse.injective (g := adamsOp F d⁻¹) fun x => ?_,
    Function.RightInverse.surjective (g := adamsOp F d⁻¹) fun x => ?_⟩
  · rw [adamsOp_comp_adamsOp_apply, inv_mul_cancel₀ hd, adamsOp_one, LinearMap.id_apply]
  · rw [adamsOp_comp_adamsOp_apply, mul_inv_cancel₀ hd, adamsOp_one, LinearMap.id_apply]

/-- For `d ≠ 0`, `Ψ_d` is a `k`-algebra automorphism of `H` with inverse `Ψ_{d⁻¹}`. -/
def adamsAlgEquiv (F : ConnectedFiltration k H) (d : ℚ) (hd : d ≠ 0) : H ≃ₐ[k] H :=
  AlgEquiv.ofAlgHom (adamsAlgHom F d) (adamsAlgHom F d⁻¹)
    (AlgHom.toLinearMap_injective (by
      change (adamsOp F d).comp (adamsOp F d⁻¹) = LinearMap.id
      rw [adamsOp_comp_adamsOp, mul_inv_cancel₀ hd, adamsOp_one]))
    (AlgHom.toLinearMap_injective (by
      change (adamsOp F d⁻¹).comp (adamsOp F d) = LinearMap.id
      rw [adamsOp_comp_adamsOp, inv_mul_cancel₀ hd, adamsOp_one]))

@[simp]
theorem adamsAlgEquiv_apply (F : ConnectedFiltration k H) (d : ℚ) (hd : d ≠ 0) (x : H) :
    adamsAlgEquiv F d hd x = adamsOp F d x :=
  rfl

@[simp]
theorem adamsAlgEquiv_symm_apply (F : ConnectedFiltration k H) (d : ℚ) (hd : d ≠ 0) (x : H) :
    (adamsAlgEquiv F d hd).symm x = adamsOp F d⁻¹ x :=
  rfl

/-- `convLog` is a derivation at the counit:
`convLog (x * y) = ε(x) • convLog y + ε(y) • convLog x`. -/
theorem convLog_mul (F : ConnectedFiltration k H) (x y : H) :
    convLog F (x * y) =
      Coalgebra.counit (R := k) x • convLog F y + Coalgebra.counit (R := k) y • convLog F x := by
  let : Module ℚ H := Module.compHom H (algebraMap ℚ k)
  obtain ⟨nx, hx⟩ := F.exists_mem x
  obtain ⟨ny, hy⟩ := F.exists_mem y
  obtain ⟨nxy, hxy⟩ := F.exists_mem (x * y)
  set N := max (max nx ny) nxy + 2
  let c : H → ℕ → H := fun z j =>
    algebraMap ℚ k ((j.factorial : ℚ)⁻¹) • (toConv (convLog F) ^ j).ofConv z
  have hexp : ∀ z : H, ∀ hz : z ∈ F.fil (N - 2), ∀ s : ℚ,
      adamsOp F s z = ∑ j ∈ Finset.range N, s ^ j • c z j := by
    intro z hz s
    rw [adamsOp_eq_convExp_smul_convLog,
      convExp_apply_of_mem_fil F (by rw [LinearMap.smul_apply, convLog_one, smul_zero])
        (by omega : N - 2 < N) hz]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hpow :
        (toConv (algebraMap ℚ k s • convLog F) ^ j).ofConv z =
        (algebraMap ℚ k s ^ j) • (toConv (convLog F) ^ j).ofConv z := by
      have hsc : (toConv (algebraMap ℚ k s • convLog F) : WithConv (H →ₗ[k] H)) =
          algebraMap ℚ k s • toConv (convLog F) := rfl
      rw [hsc, smul_pow]
      rfl
    rw [hpow, smul_comm, ← map_pow]
    rfl
  have hLHS : ∀ s : ℚ, adamsOp F s (x * y) = ∑ m ∈ Finset.range (2 * N), s ^ m •
      (if m < N then c (x * y) m else 0) := by
    intro s
    rw [hexp (x * y) (F.mono (by omega) hxy) s]
    symm
    have hite : ∀ m, s ^ m • (if m < N then c (x * y) m else 0) =
        if m < N then s ^ m • c (x * y) m else 0 := fun m => by split_ifs <;> simp
    simp_rw [hite, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext m
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  have hRHS : ∀ s : ℚ, adamsOp F s x * adamsOp F s y = ∑ m ∈ Finset.range (2 * N), s ^ m •
      (∑ p ∈ Finset.antidiagonal m, if p.1 < N ∧ p.2 < N then c x p.1 * c y p.2 else 0) := by
    intro s
    rw [hexp x (F.mono (by omega) hx) s, hexp y (F.mono (by omega) hy) s, Finset.sum_mul]
    simp_rw [Finset.mul_sum, smul_mul_smul_comm, ← pow_add]
    rw [sum_range_mul_eq_sum_antidiagonal N (fun i j => s ^ (i + j) • (c x i * c y j))]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    split_ifs <;> simp [Finset.mem_antidiagonal.mp hp]
  have h1 := poly_sum_coeff_eq (2 * N)
    (fun m => if m < N then c (x * y) m else 0)
    (fun m => ∑ p ∈ Finset.antidiagonal m, if p.1 < N ∧ p.2 < N then c x p.1 * c y p.2 else 0)
    (fun s => by rw [← hLHS s, ← hRHS s, adamsOp_map_mul]) 1 (by omega)
  have hN1 : 1 < N := by omega
  have hN0 : 0 < N := by omega
  have hanti1 : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
  rw [hanti1, Finset.sum_pair (by decide)] at h1
  simp only [hN0, hN1, and_self, ↓reduceIte, c, Nat.factorial_zero, Nat.factorial_one,
    Nat.cast_one, inv_one, map_one, one_smul, pow_zero, pow_one, WithConv.ofConv_toConv] at h1
  simpa only [LinearMap.convOne_apply, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
    one_mul, mul_smul_comm, mul_one] using h1

end CommutativeAdams

section CommCocommAdams

variable {k H : Type*} [CommRing k] [Algebra ℚ k] [CommRing H] [Bialgebra k H]
  [Coalgebra.IsCocomm k H]

/-- Over a commutative cocommutative conilpotent bialgebra, every `adamsOp F s` is a
coalgebra homomorphism. -/
theorem adamsOp_map_comul (F : ConnectedFiltration k H) (s : ℚ) (x : H) :
    TensorProduct.map (adamsOp F s) (adamsOp F s) (Coalgebra.comul (R := k) x) =
      Coalgebra.comul (R := k) (adamsOp F s x) := by
  let : Module ℚ (H ⊗[k] H) := Module.compHom (H ⊗[k] H) (algebraMap ℚ k)
  obtain ⟨n, hx⟩ := F.exists_mem x
  set N := n + 1
  rcases comul_mem_fil_tensor_fil F n hx with ⟨t, ht⟩
  have hpoly : ∀ u : ℚ,
      TensorProduct.map (adamsOp F u) (adamsOp F u) (Coalgebra.comul (R := k) x) -
        Coalgebra.comul (R := k) (adamsOp F u x) =
      ∑ a ∈ (Finset.range N ×ˢ Finset.range N).disjSum (Finset.range N),
        (Sum.elim (fun ij => binomPoly ij.1 * binomPoly ij.2) (fun j => binomPoly j) a).eval u •
        Sum.elim
          (fun ij => TensorProduct.map (augProjPow k H ij.1) (augProjPow k H ij.2)
            (Coalgebra.comul (R := k) x))
          (fun j => -(Coalgebra.comul (R := k) (augProjPow k H j x))) a := by
    intro u
    rw [Finset.sum_disjSum, Finset.sum_product]
    have hL :
        TensorProduct.map (adamsOp F u) (adamsOp F u) (Coalgebra.comul (R := k) x) =
        ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
          ((binomPoly i).eval u * (binomPoly j).eval u) •
            TensorProduct.map (augProjPow k H i) (augProjPow k H j)
              (Coalgebra.comul (R := k) x) := by
      rw [← ht]
      suffices hall : ∀ v : ↥(F.fil n) ⊗[k] ↥(F.fil n),
          TensorProduct.map (adamsOp F u) (adamsOp F u)
            (TensorProduct.map (F.fil n).subtype (F.fil n).subtype v) =
          ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
            ((binomPoly i).eval u * (binomPoly j).eval u) •
              TensorProduct.map (augProjPow k H i) (augProjPow k H j)
                (TensorProduct.map (F.fil n).subtype (F.fil n).subtype v) from hall t
      intro v
      induction v with
      | tmul a b =>
        simp only [TensorProduct.map_tmul, Submodule.coe_subtype]
        rw [adamsOp_apply_of_mem_fil F u (Nat.lt_succ_self n) a.property,
          adamsOp_apply_of_mem_fil F u (Nat.lt_succ_self n) b.property,
          TensorProduct.sum_tmul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul, mul_comm,
          binomPoly_eval, binomPoly_eval]
        change (algebraMap ℚ k (Ring.choose u i) * algebraMap ℚ k (Ring.choose u j)) • _ = _
        rw [← map_mul]
        rfl
      | add u₁ u₂ hu₁ hu₂ =>
        simp only [map_add, hu₁, hu₂, smul_add, Finset.sum_add_distrib]
    have hR : Coalgebra.comul (R := k) (adamsOp F u x) =
        ∑ j ∈ Finset.range N, (binomPoly j).eval u •
          Coalgebra.comul (R := k) (augProjPow k H j x) := by
      rw [adamsOp_apply_of_mem_fil F u (Nat.lt_succ_self n) hx, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, binomPoly_eval]
      rfl
    rw [hL, hR, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      change ((binomPoly i).eval u * (binomPoly j).eval u) • _ =
        (binomPoly i * binomPoly j).eval u • _
      rw [Polynomial.eval_mul]
      rfl
    · refine Finset.sum_congr rfl fun j _ => ?_
      change -((binomPoly j).eval u • _) = (binomPoly j).eval u • -(_)
      rw [smul_neg]
  have hnat : ∀ m : ℕ,
      TensorProduct.map (adamsOp F (m : ℚ)) (adamsOp F (m : ℚ)) (Coalgebra.comul (R := k) x) -
        Coalgebra.comul (R := k) (adamsOp F (m : ℚ) x) = 0 := by
    intro m
    let φ : H →ₐc[k] H := (toConv (BialgHom.id k H) ^ m).ofConv
    have hφ : adamsOp F (m : ℚ) = (φ : H →ₗ[k] H) := by
      apply WithConv.toConv_injective
      rw [adamsOp_nat]
      exact (BialgHom.toLinearMap_convPow (toConv (BialgHom.id k H)) m).symm
    rw [hφ, CoalgHomClass.map_comp_comul_apply φ x]
    exact sub_self (Coalgebra.comul (R := k) (φ x))
  have h0 := ratPolyFun_eq_zero_of_nat
    ((Finset.range N ×ˢ Finset.range N).disjSum (Finset.range N))
    (Sum.elim (fun ij => binomPoly ij.1 * binomPoly ij.2) (fun j => binomPoly j))
    (Sum.elim
      (fun ij => TensorProduct.map (augProjPow k H ij.1) (augProjPow k H ij.2)
        (Coalgebra.comul (R := k) x))
      (fun j => -(Coalgebra.comul (R := k) (augProjPow k H j x))))
    (fun m => by rw [← hpoly (m : ℚ)]; exact hnat m) s
  rw [← hpoly s] at h0
  exact sub_eq_zero.mp h0

/-- The Adams operation `Ψ_s` bundled as a `k`-bialgebra endomorphism (for commutative
cocommutative conilpotent `H`). -/
def adamsBialgHom (F : ConnectedFiltration k H) (s : ℚ) : H →ₐc[k] H where
  toLinearMap := adamsOp F s
  counit_comp := counit_comp_adamsOp F s
  map_comp_comul := by
    ext x
    exact adamsOp_map_comul F s x
  map_one' := adamsOp_map_one F s
  map_mul' := adamsOp_map_mul F s

@[simp]
theorem adamsBialgHom_apply (F : ConnectedFiltration k H) (s : ℚ) (x : H) :
    adamsBialgHom F s x = adamsOp F s x :=
  rfl

/-- **Paper F Lemma 6.5 (bialgebra form)**: for `d ≠ 0`, `Ψ_d` is a bialgebra automorphism
`H ≃ₐc[k] H` with inverse `Ψ_{d⁻¹}`. -/
def adamsBialgEquiv (F : ConnectedFiltration k H) (d : ℚ) (hd : d ≠ 0) : H ≃ₐc[k] H :=
  BialgEquiv.ofBijective (adamsBialgHom F d) (adamsOp_bijective_of_ne_zero F hd)

@[simp]
theorem adamsBialgEquiv_apply (F : ConnectedFiltration k H) (d : ℚ) (hd : d ≠ 0) (x : H) :
    adamsBialgEquiv F d hd x = adamsOp F d x :=
  rfl

/-- Over a commutative cocommutative conilpotent bialgebra, the convolution logarithm `convLog`
lands in `primitives k H`. -/
theorem convLog_mem_primitives (F : ConnectedFiltration k H) (x : H) :
    convLog F x ∈ primitives k H := by
  let : Module ℚ (H ⊗[k] H) := Module.compHom (H ⊗[k] H) (algebraMap ℚ k)
  rw [mem_primitives_iff]
  obtain ⟨n, hx⟩ := F.exists_mem x
  set N := n + 2
  rcases comul_mem_fil_tensor_fil F n hx with ⟨t, ht⟩
  let c : H → ℕ → H := fun z j =>
    algebraMap ℚ k ((j.factorial : ℚ)⁻¹) • (toConv (convLog F) ^ j).ofConv z
  have hexp : ∀ z : H, ∀ hz : z ∈ F.fil n, ∀ s : ℚ,
      adamsOp F s z = ∑ j ∈ Finset.range N, algebraMap ℚ k (s ^ j) • c z j := by
    intro z hz s
    rw [adamsOp_eq_convExp_smul_convLog,
      convExp_apply_of_mem_fil F (by rw [LinearMap.smul_apply, convLog_one, smul_zero])
        (by omega : n < N) hz]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hpow :
        (toConv (algebraMap ℚ k s • convLog F) ^ j).ofConv z =
        (algebraMap ℚ k s ^ j) • (toConv (convLog F) ^ j).ofConv z := by
      have hsc : (toConv (algebraMap ℚ k s • convLog F) : WithConv (H →ₗ[k] H)) =
          algebraMap ℚ k s • toConv (convLog F) := rfl
      rw [hsc, smul_pow]
      rfl
    rw [hpow, smul_comm, map_pow]
  let Lcoeff : ℕ → H ⊗[k] H := fun m =>
    if m < N then Coalgebra.comul (R := k) (c x m) else 0
  let Rcoeff : ℕ → H ⊗[k] H := fun m =>
    ∑ p ∈ Finset.antidiagonal m,
      if p.1 < N ∧ p.2 < N then
        TensorProduct.map
          (algebraMap ℚ k ((p.1.factorial : ℚ)⁻¹) • (toConv (convLog F) ^ p.1).ofConv)
          (algebraMap ℚ k ((p.2.factorial : ℚ)⁻¹) • (toConv (convLog F) ^ p.2).ofConv)
          (Coalgebra.comul (R := k) x)
      else 0
  have hLHS : ∀ s : ℚ,
      Coalgebra.comul (R := k) (adamsOp F s x) = ∑ m ∈ Finset.range (2 * N), s ^ m • Lcoeff m := by
    intro s
    rw [hexp x hx s, map_sum]
    symm
    have hite : ∀ m, s ^ m • Lcoeff m =
        if m < N then s ^ m • Coalgebra.comul (R := k) (c x m) else 0 := by
      intro m
      dsimp [Lcoeff]
      split_ifs <;> simp
    simp_rw [hite, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    have hfilt : (Finset.range (2 * N)).filter (· < N) = Finset.range N := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hfilt]
    refine Finset.sum_congr rfl fun j _ => ?_
    change algebraMap ℚ k (s ^ j) • Coalgebra.comul (R := k) (c x j) =
      Coalgebra.comul (R := k) (algebraMap ℚ k (s ^ j) • c x j)
    exact (map_smul (Coalgebra.comul (R := k) (A := H)) (algebraMap ℚ k (s ^ j)) (c x j)).symm
  have hRHS : ∀ s : ℚ,
      TensorProduct.map (adamsOp F s) (adamsOp F s) (Coalgebra.comul (R := k) x) =
      ∑ m ∈ Finset.range (2 * N), s ^ m • Rcoeff m := by
    intro s
    have hdouble :
        TensorProduct.map (adamsOp F s) (adamsOp F s) (Coalgebra.comul (R := k) x) =
        ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
          s ^ (i + j) •
            TensorProduct.map
              (algebraMap ℚ k ((i.factorial : ℚ)⁻¹) • (toConv (convLog F) ^ i).ofConv)
              (algebraMap ℚ k ((j.factorial : ℚ)⁻¹) • (toConv (convLog F) ^ j).ofConv)
              (Coalgebra.comul (R := k) x) := by
      rw [← ht]
      suffices hall : ∀ v : ↥(F.fil n) ⊗[k] ↥(F.fil n),
          TensorProduct.map (adamsOp F s) (adamsOp F s)
            (TensorProduct.map (F.fil n).subtype (F.fil n).subtype v) =
          ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
            s ^ (i + j) •
              TensorProduct.map
                (algebraMap ℚ k ((i.factorial : ℚ)⁻¹) • (toConv (convLog F) ^ i).ofConv)
                (algebraMap ℚ k ((j.factorial : ℚ)⁻¹) • (toConv (convLog F) ^ j).ofConv)
                (TensorProduct.map (F.fil n).subtype (F.fil n).subtype v) from hall t
      intro v
      induction v with
      | tmul a b =>
        simp only [TensorProduct.map_tmul, Submodule.coe_subtype]
        rw [hexp a.val a.property s, hexp b.val b.property s, TensorProduct.sum_tmul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        change (algebraMap ℚ k (s ^ i) • c a.val i) ⊗ₜ[k] (algebraMap ℚ k (s ^ j) • c b.val j) =
          algebraMap ℚ k (s ^ (i + j)) • (c a.val i ⊗ₜ[k] c b.val j)
        rw [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul, mul_comm, ← map_mul,
          ← pow_add]
      | add u₁ u₂ hu₁ hu₂ =>
        simp only [map_add, hu₁, hu₂, smul_add, Finset.sum_add_distrib]
    rw [hdouble, sum_range_mul_eq_sum_antidiagonal N]
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp [Rcoeff]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    split_ifs <;> simp [Finset.mem_antidiagonal.mp hp]
  have h1 := poly_sum_coeff_eq (2 * N) Lcoeff Rcoeff
    (fun s => by rw [← hLHS s, ← hRHS s, adamsOp_map_comul]) 1 (by omega)
  have hN1 : 1 < N := by omega
  have hN0 : 0 < N := by omega
  have hanti1 : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
  dsimp [Lcoeff, Rcoeff] at h1
  rw [hanti1, Finset.sum_pair (by decide)] at h1
  simp only [hN0, hN1, and_self, ↓reduceIte, c, Nat.factorial_zero, Nat.factorial_one,
    Nat.cast_one, inv_one, map_one, one_smul, pow_zero, pow_one, WithConv.ofConv_toConv] at h1
  have hterm1 :
      TensorProduct.map (1 : WithConv (H →ₗ[k] H)).ofConv (convLog F)
        (Coalgebra.comul (R := k) x) = 1 ⊗ₜ[k] convLog F x := by
    have hcomp :
        TensorProduct.map (Algebra.linearMap k H ∘ₗ Coalgebra.counit) (convLog F) =
        (TensorProduct.map (Algebra.linearMap k H) (convLog F)).comp
          ((Coalgebra.counit (R := k) (A := H)).rTensor H) := by
      rw [LinearMap.rTensor_def, ← TensorProduct.map_comp, LinearMap.comp_id]
    change TensorProduct.map (Algebra.linearMap k H ∘ₗ Coalgebra.counit) (convLog F)
      (Coalgebra.comul (R := k) x) = _
    rw [hcomp, LinearMap.comp_apply, Coalgebra.rTensor_counit_comul]
    simp
  have hterm2 :
      TensorProduct.map (convLog F) (1 : WithConv (H →ₗ[k] H)).ofConv
        (Coalgebra.comul (R := k) x) = convLog F x ⊗ₜ[k] 1 := by
    have hcomp :
        TensorProduct.map (convLog F) (Algebra.linearMap k H ∘ₗ Coalgebra.counit) =
        (TensorProduct.map (convLog F) (Algebra.linearMap k H)).comp
          ((Coalgebra.counit (R := k) (A := H)).lTensor H) := by
      rw [LinearMap.lTensor_def, ← TensorProduct.map_comp, LinearMap.comp_id]
    change TensorProduct.map (convLog F) (Algebra.linearMap k H ∘ₗ Coalgebra.counit)
      (Coalgebra.comul (R := k) x) = _
    rw [hcomp, LinearMap.comp_apply, Coalgebra.lTensor_counit_comul]
    simp
  rw [hterm1, hterm2, add_comm] at h1
  exact h1

end CommCocommAdams

section IsConilpotentAdams

variable {k H : Type*} [CommRing k] [Algebra ℚ k]

/-- Generalized Adams operation `Ψ_s` on a conilpotent `k`-bialgebra `H`. -/
def adamsOpOfConilpotent [Ring H] [Bialgebra k H] (hH : IsConilpotent k H) (s : ℚ) :
    H →ₗ[k] H :=
  adamsOp hH.connectedFiltration s

/-- Convolution logarithm on a conilpotent `k`-bialgebra `H`. -/
def convLogOfConilpotent [Ring H] [Bialgebra k H] (hH : IsConilpotent k H) :
    H →ₗ[k] H :=
  convLog hH.connectedFiltration

theorem adamsOpOfConilpotent_bijective_of_ne_zero [CommRing H] [Bialgebra k H]
    (hH : IsConilpotent k H) {d : ℚ} (hd : d ≠ 0) :
    Function.Bijective (adamsOpOfConilpotent hH d) :=
  adamsOp_bijective_of_ne_zero hH.connectedFiltration hd

/-- For `d ≠ 0`, `Ψ_d` is a `k`-algebra automorphism of any commutative conilpotent bialgebra. -/
def adamsAlgEquivOfConilpotent [CommRing H] [Bialgebra k H]
    (hH : IsConilpotent k H) (d : ℚ) (hd : d ≠ 0) : H ≃ₐ[k] H :=
  adamsAlgEquiv hH.connectedFiltration d hd

/-- For `d ≠ 0`, `Ψ_d` is a `k`-bialgebra automorphism of any commutative cocommutative
conilpotent bialgebra. -/
def adamsBialgEquivOfConilpotent [CommRing H] [Bialgebra k H] [Coalgebra.IsCocomm k H]
    (hH : IsConilpotent k H) (d : ℚ) (hd : d ≠ 0) : H ≃ₐc[k] H :=
  adamsBialgEquiv hH.connectedFiltration d hd

theorem convLogOfConilpotent_mem_primitives [CommRing H] [Bialgebra k H] [Coalgebra.IsCocomm k H]
    (hH : IsConilpotent k H) (x : H) :
    convLogOfConilpotent hH x ∈ primitives k H :=
  convLog_mem_primitives hH.connectedFiltration x

end IsConilpotentAdams

end ExoticS4.ConilpotentAdamsTor
