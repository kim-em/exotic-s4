module

public import ExoticS4.Lib.Gluing.SweepAlgebra.TraceRealization

/-!
# Finite dimensionality of the rank-two trace quotient

In the nondegenerate trace quotient, traceless orthogonal elements anticommute.
Two such elements of nonzero square and their product detect every remaining
traceless element. This proves finite dimensionality without requiring a finite
presentation of the group.
-/

@[expose] public section

namespace ExoticS4.SweepAlgebra.RankTwoTrace

open scoped MonoidAlgebra

variable {k A : Type*} [Field k] [CharZero k] [Ring A] [Algebra k A]

/-- A totally isotropic subspace of finite codimension in a nondegenerate
pairing embeds in the dual of the quotient. -/
private theorem finite_of_isotropic_kernel {E : Type*} [AddCommGroup E] [Module k E]
    [Module.Finite k E] (τ : A →ₗ[k] k) (p : A →ₗ[k] E)
    (cyc : ∀ x y, τ (x * y) = τ (y * x))
    (nd : ∀ x, (∀ y, τ (x * y) = 0) → x = 0)
    (iso : ∀ x, p x = 0 → τ (x * x) = 0) : Module.Finite k A := by
  have pair_zero (x y : A) (hx : p x = 0) (hy : p y = 0) : τ (x * y) = 0 := by
    have h := iso (x + y) (by simp [hx, hy])
    simp only [add_mul, mul_add, map_add, iso x hx, iso y hy, cyc y x] at h
    linear_combination h / 2
  let P := (LinearMap.mul k A).compr₂ τ
  let f : p.ker →ₗ[k] p.ker.dualAnnihilator :=
    (P.comp p.ker.subtype).codRestrict _ (fun x =>
      (p.ker.mem_dualAnnihilator _).mpr (fun y hy => pair_zero x y x.property hy))
  let _ : Module.Finite k (A ⧸ p.ker) :=
    FiniteDimensional.of_injective p.quotKerEquivRange.toLinearMap p.quotKerEquivRange.injective
  let _ : Module.Finite k p.ker.dualAnnihilator := Submodule.finite_dualAnnihilator_iff.mpr ‹_›
  let _ : Module.Finite k p.ker := FiniteDimensional.of_injective f (by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    apply Subtype.ext
    apply nd x
    exact fun y => congrArg (fun l : p.ker.dualAnnihilator => l.val y) hx)
  exact Module.Finite.of_submodule_quotient p.ker

private theorem finite_of_traceless_anticommutator (τ : A →ₗ[k] k)
    (cyc : ∀ x y, τ (x * y) = τ (y * x))
    (nd : ∀ x, (∀ y, τ (x * y) = 0) → x = 0)
    (ac : ∀ x y, τ x = 0 → τ y = 0 → x * y + y * x = τ (x * y) • 1) :
    Module.Finite k A := by
  classical
  by_cases hv : ∀ x, τ x = 0 → τ (x * x) = 0
  · exact finite_of_isotropic_kernel τ τ cyc nd hv
  push Not at hv
  obtain ⟨v, hvt, hvv⟩ := hv
  let t (a : A) := τ.comp (LinearMap.mulRight k a)
  let p := τ.prod (t v)
  by_cases hw : ∀ x, p x = 0 → τ (x * x) = 0
  · exact finite_of_isotropic_kernel τ p cyc nd hw
  push Not at hw
  obtain ⟨w, hwp, hww⟩ := hw
  have hwt : τ w = 0 := congrArg Prod.fst hwp
  have hvw : τ (v * w) = 0 := (cyc v w).trans (congrArg Prod.snd hwp)
  have unit (a : A) (ha : τ a = 0) (haa : τ (a * a) ≠ 0) : IsUnit a := by
    have he := ac a a ha ha
    rw [← two_smul k] at he
    have ha₂ : a * a = algebraMap k A ((2 : k)⁻¹ * τ (a * a)) := by
      calc
        _ = ((2 : k)⁻¹ * 2) • (a * a) := by simp
        _ = _ := by rw [← smul_smul, he, smul_smul, Algebra.smul_def, mul_one]
    have hu := (isUnit_iff_ne_zero.mpr (mul_ne_zero (inv_ne_zero (by norm_num : (2 : k) ≠ 0)) haa)
      ).map (algebraMap k A)
    exact (isUnit_pow_iff (by decide : 2 ≠ 0)).mp (by rwa [pow_two, ha₂])
  have anti (x y : A) (hx : τ x = 0) (hy : τ y = 0) (hxy : τ (x * y) = 0) :
      x * y = -(y * x) :=
    eq_neg_of_add_eq_zero_left (by simpa only [hxy, zero_smul] using ac x y hx hy)
  let F := p.prod ((t w).prod (t (v * w)))
  apply FiniteDimensional.of_injective F
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro z hz
  have hzt : τ z = 0 := congrArg (fun x => x.1.1) hz
  have hzv := anti z v hzt hvt (congrArg (fun x => x.1.2) hz)
  have hzw := anti z w hzt hwt (congrArg (fun x => x.2.1) hz)
  have hzvw := anti z (v * w) hzt hvw (congrArg (fun x => x.2.2) hz)
  have hcomm : z * (v * w) = (v * w) * z := by
    rw [← mul_assoc, hzv, neg_mul, mul_assoc, hzw, mul_neg, neg_neg, mul_assoc]
  have hzero : (2 : k) • (z * (v * w)) = 0 := by
    rw [two_smul]
    exact (congrArg₂ (· + ·) hzvw hcomm).trans (neg_add_cancel _)
  apply ((unit v hvt hvv).mul (unit w hwt hww)).mul_right_cancel
  simpa only [zero_mul] using (smul_eq_zero.mp hzero).resolve_left (by norm_num)

variable {Γ : Type*} [Group Γ]

omit [CharZero k] in
/-- Polarized Cayley–Hamilton in the nondegenerate trace quotient. Pairing
with a third element recovers the polarized trace identity (F 2609–2614,
X 2096–2101). -/
theorem polarized_cayleyHamilton (T : RankTwoTrace Γ k) (x y : T.TraceQuotient) :
    let τ := T.linearTrace.quotientTrace T.linearTrace_cyclic
    x * y + y * x =
      τ x • y + τ y • x + (τ (x * y) - τ x * τ y) • (1 : T.TraceQuotient) := by
  let τ := T.linearTrace.quotientTrace T.linearTrace_cyclic
  apply sub_eq_zero.mp
  apply T.linearTrace.quotientTrace_nondegenerate T.linearTrace_cyclic
  intro z
  change τ ((_ - _) * z) = 0
  simp only [sub_mul, add_mul, smul_mul_assoc, one_mul, map_sub, map_add, map_smul,
    smul_eq_mul, mul_assoc y x z]
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mkₐ_surjective k _ x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mkₐ_surjective k _ y
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mkₐ_surjective k _ z
  simp only [τ, ← map_mul, Ideal.Quotient.mkₐ_eq_mk, LinearMap.quotientTrace_mk]
  rw [T.linearTrace_cyclic b (a * c), T.linearTrace_cyclic a c]
  linear_combination T.linearTrace_polarized a b c

/-- Every normalized polarized rank-two trace has a finite-dimensional trace quotient. -/
theorem finite_traceQuotient (T : RankTwoTrace Γ k) : Module.Finite k T.TraceQuotient := by
  let τ := T.linearTrace.quotientTrace T.linearTrace_cyclic
  apply finite_of_traceless_anticommutator τ
    (T.linearTrace.quotientTrace_mul_comm T.linearTrace_cyclic)
    (T.linearTrace.quotientTrace_nondegenerate T.linearTrace_cyclic)
  intro x y hx hy
  simpa only [τ, hx, hy, zero_smul, zero_add, zero_mul, sub_zero] using
    T.polarized_cayleyHamilton x y

/-- Every ordinary rank-two trace in the sense of F:4.4 is the trace of a
two-dimensional group representation over an algebraically closed characteristic-zero field. -/
theorem exists_rep [IsAlgClosed k] (T : RankTwoTrace Γ k) :
    ∃ ρ : Γ →* (Matrix (Fin 2) (Fin 2) k)ˣ, ∀ g, (ρ g).val.trace = T.trace g := by
  let _ := T.finite_traceQuotient
  exact T.exists_rep_of_finite_traceQuotient

end ExoticS4.SweepAlgebra.RankTwoTrace
