module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Module.End
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Pi.Interval
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Ring

/-!
# Formal Taylor shift and horizontal collision algebra (Paper F, Lemma 3.7)

This file formalizes the characteristic-zero formal power series algebra underlying Paper F,
Lemma 3.7 (l. 2172–2203):

1. Formal partial derivatives `partialDeriv` on `n`-variable formal power series
   `FormalSeries n M := (Fin n → ℕ) → M` commute (`partialDeriv_comm`) and annihilate constant
   series (`partialDeriv_constSeries`).
2. Over a `ℚ`-module or a module over a `ℚ`-algebra `R`, a formal series whose partial derivatives
   all vanish is constant (`eq_const_of_forall_partialDeriv_eq_zero`,
   `eq_const_of_forall_partialDeriv_eq_zero_over`).
3. For pairwise commuting endomorphisms `D : Fin n → Module.End R M`, the formal Taylor shift
   operator `taylorShiftOp D ν = (∏ i, (ν i)!⁻¹) • ∏ i, (D i)^(ν i)` satisfies
   `partialDeriv_taylorShift` and the shift-additivity laws (`taylorShift_additive_choose`,
   `taylorShift_additive`).
4. Conversely (`eq_taylorShift_of_additive`), any family `E : (Fin n → ℕ) → Module.End R M` with
   `E 0 = 1` obeying the formal shift-additivity law automatically has pairwise commuting linear
   terms `D i = E (Pi.single i 1)` and equals `taylorShiftOp D`.
5. Horizontality (`taylorShift_eq_const_iff_horizontal`), uniqueness of horizontal sections with
   prescribed constant term (`eq_taylorShift_iff_forall_partialDeriv`), the Leibniz rule for
   Cauchy products (`partialDeriv_seriesMul`, `partialDeriv_seriesAct`), and the formal-flow
   composition and inverse laws (`taylorShiftOp_comp`, `taylorShift_comp`,
   `taylorShiftOp_mul_neg`).
-/

@[expose] public section

namespace ExoticS4.FormalTaylorShift

/-! ### Formal power series and partial derivatives -/

/-- `n`-variable formal power series with coefficients in `M`, indexed by `Fin n → ℕ`. -/
abbrev FormalSeries (n : ℕ) (M : Type*) : Type _ := (Fin n → ℕ) → M

variable {n : ℕ}

/-- The constant formal power series with constant term `m` and all higher coefficients zero. -/
def constSeries {M : Type*} [Zero M] (m : M) : FormalSeries n M :=
  fun ν => if ν = 0 then m else 0

@[simp]
theorem constSeries_zero {M : Type*} [Zero M] (m : M) :
    constSeries (n := n) m 0 = m := by
  simp [constSeries]

@[simp]
theorem constSeries_apply_ne {M : Type*} [Zero M] (m : M) {ν : Fin n → ℕ} (hν : ν ≠ 0) :
    constSeries m ν = 0 := by
  simp [constSeries, hν]

@[simp]
theorem constSeries_zero_val {M : Type*} [Zero M] :
    constSeries (n := n) (0 : M) = 0 := by
  ext ν; by_cases hν : ν = 0 <;> simp [constSeries, hν]

/-- `constSeries` is injective. -/
theorem constSeries_injective {M : Type*} [Zero M] :
    Function.Injective (constSeries (n := n) (M := M)) := fun _ _ h => by
  simpa using congr_fun h 0

/-- The `i`-th formal partial derivative `(∂_i f)_ν = (ν_i + 1) • f_{ν + e_i}`. -/
def partialDeriv {M : Type*} [AddCommMonoid M] (i : Fin n) (f : FormalSeries n M) :
    FormalSeries n M :=
  fun ν => (ν i + 1) • f (Function.update ν i (ν i + 1))

theorem partialDeriv_apply {M : Type*} [AddCommMonoid M] (i : Fin n) (f : FormalSeries n M)
    (ν : Fin n → ℕ) :
    partialDeriv i f ν = (ν i + 1) • f (Function.update ν i (ν i + 1)) := rfl

theorem partialDeriv_apply_natCast {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (i : Fin n) (f : FormalSeries n M) (ν : Fin n → ℕ) :
    partialDeriv i f ν = ((ν i + 1 : ℕ) : R) • f (Function.update ν i (ν i + 1)) := by
  rw [partialDeriv_apply, Nat.cast_smul_eq_nsmul]

@[simp]
theorem partialDeriv_zero {M : Type*} [AddCommMonoid M] (i : Fin n) :
    partialDeriv (n := n) (M := M) i 0 = 0 := by
  ext ν; simp [partialDeriv]

@[simp]
theorem partialDeriv_add {M : Type*} [AddCommMonoid M] (i : Fin n) (f g : FormalSeries n M) :
    partialDeriv i (f + g) = partialDeriv i f + partialDeriv i g := by
  ext ν; simp [partialDeriv, smul_add]

@[simp]
theorem partialDeriv_smul {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (i : Fin n) (r : R) (f : FormalSeries n M) :
    partialDeriv i (r • f) = r • partialDeriv i f := by
  ext ν
  rw [partialDeriv_apply, Pi.smul_apply, smul_comm, Pi.smul_apply, partialDeriv_apply]

/-- The `i`-th formal partial derivative as an `R`-linear endomorphism of `FormalSeries n M`. -/
def partialDerivLinearMap (R : Type*) {M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (i : Fin n) : FormalSeries n M →ₗ[R] FormalSeries n M where
  toFun := partialDeriv i
  map_add' := partialDeriv_add i
  map_smul' := partialDeriv_smul i

@[simp]
theorem partialDeriv_constSeries {M : Type*} [AddCommMonoid M] (i : Fin n) (m : M) :
    partialDeriv i (constSeries (n := n) m) = 0 := by
  ext ν
  have hne : Function.update ν i (ν i + 1) ≠ 0 := fun h => by
    have hi := congr_fun h i; simp at hi
  simp [partialDeriv, constSeries, hne]

/-- Formal partial derivatives commute: `∂_i (∂_j f) = ∂_j (∂_i f)`. -/
theorem partialDeriv_comm {M : Type*} [AddCommMonoid M] (i j : Fin n) (f : FormalSeries n M) :
    partialDeriv i (partialDeriv j f) = partialDeriv j (partialDeriv i f) := by
  ext ν
  by_cases hij : i = j
  · subst hij; rfl
  · simp only [partialDeriv, Function.update_of_ne (Ne.symm hij), Function.update_of_ne hij]
    rw [Function.update_comm hij, ← mul_nsmul, ← mul_nsmul, Nat.mul_comm]

/-! ### Multi-index helpers and characteristic-zero kernel of partial derivatives -/

private theorem add_single_one_eq_update (ν : Fin n → ℕ) (i : Fin n) :
    ν + Pi.single i 1 = Function.update ν i (ν i + 1) := by
  ext j
  by_cases hji : j = i
  · subst hji; simp
  · simp [Pi.single_eq_of_ne hji, Function.update_of_ne hji]

private theorem exists_dec_of_ne_zero {ν : Fin n → ℕ} (hν : ν ≠ 0) :
    ∃ (i : Fin n) (μ : Fin n → ℕ),
      ν i ≠ 0 ∧ μ i + 1 = ν i ∧ Function.update μ i (μ i + 1) = ν ∧ μ + Pi.single i 1 = ν := by
  have hex : ∃ i : Fin n, ν i ≠ 0 := by
    by_contra hall; push Not at hall; exact hν (funext hall)
  obtain ⟨i, hi⟩ := hex
  refine ⟨i, Function.update ν i (ν i - 1), hi, ?_, ?_, ?_⟩
  · simp only [Function.update_self]; exact Nat.sub_add_cancel (Nat.pos_of_ne_zero hi)
  · rw [Function.update_self, Nat.sub_add_cancel (Nat.pos_of_ne_zero hi)]; simp
  · rw [add_single_one_eq_update, Function.update_self,
      Nat.sub_add_cancel (Nat.pos_of_ne_zero hi)]; simp

private theorem sum_dec_eq {ν μ : Fin n → ℕ} {i : Fin n} {k : ℕ}
    (hsum : (∑ j : Fin n, ν j) = k + 1) (hadd : μ + Pi.single i 1 = ν) :
    (∑ j : Fin n, μ j) = k := by
  have h1 : (∑ j : Fin n, μ j) + 1 = ∑ j : Fin n, ν j := by
    have hstep := Finset.sum_add_distrib (s := Finset.univ) (f := μ) (g := Pi.single i 1)
    have hsingle : (∑ j : Fin n, Pi.single i (1 : ℕ) j) = 1 := by simp
    rw [← hsingle, ← hstep]
    exact Finset.sum_congr rfl fun j _ => congr_fun hadd j
  omega

private theorem eq_zero_of_nsmul_eq_zero_over (R : Type*) {M : Type*} [CommRing R] [Algebra ℚ R]
    [AddCommGroup M] [Module R M] {k : ℕ} (hk : k ≠ 0) {m : M} (hm : k • m = 0) : m = 0 := by
  have hinv : algebraMap ℚ R ((k : ℚ)⁻¹) * (k : R) = 1 := by
    rw [← map_natCast (algebraMap ℚ R), ← map_mul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hk), map_one]
  calc
    m = (1 : R) • m := (one_smul R m).symm
    _ = (algebraMap ℚ R ((k : ℚ)⁻¹) * (k : R)) • m := by rw [hinv]
    _ = algebraMap ℚ R ((k : ℚ)⁻¹) • ((k : R) • m) := mul_smul _ _ _
    _ = algebraMap ℚ R ((k : ℚ)⁻¹) • (k • m) := by rw [Nat.cast_smul_eq_nsmul]
    _ = 0 := by rw [hm, smul_zero]

private theorem eq_const_of_forall_partialDeriv_eq_zero_of_cancel {M : Type*} [AddCommMonoid M]
    (hcancel : ∀ k : ℕ, k ≠ 0 → ∀ m : M, k • m = 0 → m = 0)
    {f : FormalSeries n M} (hf : ∀ i, partialDeriv i f = 0) :
    f = constSeries (f 0) := by
  ext ν
  by_cases hν : ν = 0
  · subst hν; simp
  · rw [constSeries_apply_ne _ hν]
    obtain ⟨i, μ, hi, hμi, hupd, _⟩ := exists_dec_of_ne_zero hν
    have h0 := congr_fun (hf i) μ
    rw [partialDeriv_apply, Pi.zero_apply, hupd, hμi] at h0
    exact hcancel (ν i) hi (f ν) h0

/-- Over any `ℚ`-module `M`, a formal series whose partial derivatives all vanish is constant. -/
theorem eq_const_of_forall_partialDeriv_eq_zero {M : Type*} [AddCommGroup M] [Module ℚ M]
    {f : FormalSeries n M} (hf : ∀ i, partialDeriv i f = 0) :
    f = constSeries (f 0) :=
  eq_const_of_forall_partialDeriv_eq_zero_of_cancel
    (fun _ hk _ hm => eq_zero_of_nsmul_eq_zero_over ℚ hk hm) hf

/-- Over any module `M` over a `ℚ`-algebra `R`, a formal series whose partial derivatives all
vanish is constant (Paper F, Lemma 3.7). -/
theorem eq_const_of_forall_partialDeriv_eq_zero_over (R : Type*) {M : Type*} [CommRing R]
    [Algebra ℚ R] [AddCommGroup M] [Module R M] {f : FormalSeries n M}
    (hf : ∀ i, partialDeriv i f = 0) :
    f = constSeries (f 0) :=
  eq_const_of_forall_partialDeriv_eq_zero_of_cancel
    (fun _ hk _ hm => eq_zero_of_nsmul_eq_zero_over R hk hm) hf

theorem forall_partialDeriv_eq_zero_iff {M : Type*} [AddCommGroup M] [Module ℚ M]
    {f : FormalSeries n M} :
    (∀ i, partialDeriv i f = 0) ↔ f = constSeries (f 0) :=
  ⟨eq_const_of_forall_partialDeriv_eq_zero, fun h i => by rw [h, partialDeriv_constSeries]⟩

theorem forall_partialDeriv_eq_zero_iff_over (R : Type*) {M : Type*} [CommRing R] [Algebra ℚ R]
    [AddCommGroup M] [Module R M] {f : FormalSeries n M} :
    (∀ i, partialDeriv i f = 0) ↔ f = constSeries (f 0) :=
  ⟨eq_const_of_forall_partialDeriv_eq_zero_over R, fun h i => by rw [h, partialDeriv_constSeries]⟩

/-! ### Ordered products in noncommutative monoids -/

/-- Ordered product `f 0 * f 1 * ... * f (n - 1)` in an arbitrary monoid `A`. -/
def orderedProd {A : Type*} [Monoid A] (f : Fin n → A) : A :=
  ((List.finRange n).map f).prod

private theorem list_map_prod_eq_of_eq_one {ι A : Type*} [Monoid A]
    (l : List ι) (hl : l.Nodup) (i₀ : ι) (hi₀ : i₀ ∈ l) (f : ι → A)
    (hf : ∀ j ∈ l, j ≠ i₀ → f j = 1) :
    (l.map f).prod = f i₀ := by
  induction l with
  | nil => cases hi₀
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rcases List.mem_cons.mp hi₀ with rfl | hmem
    · have ht : ∀ x ∈ t.map f, x = 1 := by
        intro x hx; rcases List.mem_map.mp hx with ⟨j, hj, rfl⟩
        exact hf j (List.mem_cons_of_mem _ hj) (fun h => hl.1 (h ▸ hj))
      simp [List.prod_eq_one ht]
    · have ha : f a = 1 := hf a (List.mem_cons_self ..) (fun h => hl.1 (h ▸ hmem))
      simp [ha, ih hl.2 hmem (fun j hj => hf j (List.mem_cons_of_mem _ hj))]

private theorem list_map_prod_mul_of_commute {ι A : Type*} [Monoid A]
    (l : List ι) (f g : ι → A) (hfg : ∀ i ∈ l, ∀ j ∈ l, Commute (f i) (g j)) :
    (l.map (fun i => f i * g i)).prod = (l.map f).prod * (l.map g).prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [ih (fun i hi j hj => hfg i (List.mem_cons_of_mem _ hi) j (List.mem_cons_of_mem _ hj))]
    have hcomm : Commute (g a) (t.map f).prod := by
      refine Commute.list_prod_right _ _ fun x hx => ?_
      rcases List.mem_map.mp hx with ⟨j, hj, rfl⟩
      exact (hfg j (List.mem_cons_of_mem _ hj) a (List.mem_cons_self ..)).symm
    calc
      f a * g a * ((t.map f).prod * (t.map g).prod)
        = f a * (g a * (t.map f).prod) * (t.map g).prod := by simp [mul_assoc]
      _ = f a * ((t.map f).prod * g a) * (t.map g).prod := by rw [hcomm.eq]
      _ = f a * (t.map f).prod * (g a * (t.map g).prod) := by simp [mul_assoc]

theorem orderedProd_one {A : Type*} [Monoid A] :
    orderedProd (n := n) (fun _ => (1 : A)) = 1 :=
  List.prod_eq_one fun _ hx => by rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; rfl

theorem orderedProd_eq_single {A : Type*} [Monoid A] (i₀ : Fin n) (f : Fin n → A)
    (hf : ∀ j, j ≠ i₀ → f j = 1) : orderedProd f = f i₀ :=
  list_map_prod_eq_of_eq_one (List.finRange n) (List.nodup_finRange n) i₀
    (List.mem_finRange i₀) f (fun j _ hj => hf j hj)

theorem orderedProd_mul_of_commute {A : Type*} [Monoid A] {f g : Fin n → A}
    (hfg : ∀ i j, Commute (f i) (g j)) :
    orderedProd (fun i => f i * g i) = orderedProd f * orderedProd g :=
  list_map_prod_mul_of_commute (List.finRange n) f g (fun i _ j _ => hfg i j)

/-! ### Formal Cauchy product, action, and Leibniz rule -/

section Cauchy

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Cauchy product of operator-valued formal power series. -/
def seriesMul (F G : FormalSeries n (Module.End R M)) : FormalSeries n (Module.End R M) :=
  fun ν => ∑ α ∈ Finset.Iic ν, F α * G (ν - α)

/-- Cauchy action of an operator-valued formal series on a module-valued formal series. -/
def seriesAct (F : FormalSeries n (Module.End R M)) (f : FormalSeries n M) : FormalSeries n M :=
  fun ν => ∑ α ∈ Finset.Iic ν, F α (f (ν - α))

private theorem partialDeriv_cauchy_aux {A B C : Type*} [AddCommMonoid A] [AddCommMonoid B]
    [AddCommMonoid C] (mul : A → B → C)
    (hmul_nsmul_left : ∀ (k : ℕ) (a : A) (b : B), mul (k • a) b = k • mul a b)
    (hmul_nsmul_right : ∀ (k : ℕ) (a : A) (b : B), mul a (k • b) = k • mul a b)
    (F : FormalSeries n A) (G : FormalSeries n B) (i : Fin n) (ν : Fin n → ℕ) :
    (ν i + 1) • (∑ α ∈ Finset.Iic (Function.update ν i (ν i + 1)),
        mul (F α) (G (Function.update ν i (ν i + 1) - α))) =
      (∑ α ∈ Finset.Iic ν, mul (partialDeriv i F α) (G (ν - α))) +
        (∑ α ∈ Finset.Iic ν, mul (F α) (partialDeriv i G (ν - α))) := by
  let ν' : Fin n → ℕ := Function.update ν i (ν i + 1)
  have hν'_le : ν ≤ ν' := fun j => by
    by_cases hji : j = i
    · subst hji; simp [ν']
    · simp [ν', Function.update_of_ne hji]
  have hsplit :
      (ν i + 1) • (∑ α ∈ Finset.Iic ν', mul (F α) (G (ν' - α))) =
        (∑ α ∈ Finset.Iic ν', α i • mul (F α) (G (ν' - α))) +
          (∑ α ∈ Finset.Iic ν', (ν' - α) i • mul (F α) (G (ν' - α))) := by
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α hα => ?_
    have hαle : α i ≤ ν i + 1 := by simpa [ν'] using Finset.mem_Iic.mp hα i
    rw [← add_nsmul]
    congr 1; simp only [Pi.sub_apply, ν', Function.update_self]; omega
  rw [hsplit]
  congr 1
  · rw [← Finset.sum_filter_of_ne (p := fun α => α i ≠ 0) (fun _ _ hne h0 => hne (by simp [h0]))]
    symm
    refine Finset.sum_bij (fun β _ => Function.update β i (β i + 1)) ?_ ?_ ?_ ?_
    · intro β hβ
      rw [Finset.mem_filter, Finset.mem_Iic]
      refine ⟨fun j => ?_, by simp⟩
      have hβle := Finset.mem_Iic.mp hβ j
      by_cases hji : j = i
      · subst hji; simp [ν', hβle]
      · simp [ν', Function.update_of_ne hji, hβle]
    · intro β₁ _ β₂ _ heq
      ext j
      have hj := congr_fun heq j
      by_cases hji : j = i
      · subst hji; simp only [Function.update_self] at hj; omega
      · simpa [Function.update_of_ne hji] using hj
    · intro α hα
      rw [Finset.mem_filter, Finset.mem_Iic] at hα
      refine ⟨Function.update α i (α i - 1), Finset.mem_Iic.mpr fun j => ?_, ?_⟩
      · have hαj := hα.1 j
        by_cases hji : j = i
        · subst hji; simp only [ν', Function.update_self] at hαj ⊢; omega
        · simpa [ν', Function.update_of_ne hji] using hαj
      · ext j
        by_cases hji : j = i
        · subst hji; simp only [Function.update_self]
          exact Nat.sub_add_cancel (Nat.pos_of_ne_zero hα.2)
        · simp [Function.update_of_ne hji]
    · intro β _
      have hsub : ν' - Function.update β i (β i + 1) = ν - β := by
        ext j
        by_cases hji : j = i
        · subst hji; simp [ν']
        · simp [ν', Function.update_of_ne hji]
      rw [hsub, Function.update_self, partialDeriv_apply, hmul_nsmul_left]
  · rw [← Finset.sum_subset (Finset.Iic_subset_Iic.mpr hν'_le)]
    · refine Finset.sum_congr rfl fun α hα => ?_
      have hαi : α i ≤ ν i := Finset.mem_Iic.mp hα i
      have hsub : ν' - α = Function.update (ν - α) i ((ν - α) i + 1) := by
        ext j
        by_cases hji : j = i
        · subst hji
          simp only [Pi.sub_apply, ν', Function.update_self]
          exact Nat.sub_add_comm hαi
        · simp [ν', Function.update_of_ne hji]
      have hval : (ν' - α) i = (ν - α) i + 1 := by rw [hsub, Function.update_self]
      rw [hval, hsub, partialDeriv_apply, hmul_nsmul_right]
    · intro α hα hnot
      have hαle : α ≤ ν' := Finset.mem_Iic.mp hα
      have hαi : α i = ν i + 1 := by
        by_contra hne
        apply hnot; rw [Finset.mem_Iic]
        intro j; have hj := hαle j
        by_cases hji : j = i
        · subst hji
          simp only [ν', Function.update_self] at hj
          exact Nat.le_of_lt_succ (lt_of_le_of_ne hj hne)
        · simpa [ν', Function.update_of_ne hji] using hj
      simp [ν', hαi]

/-- Leibniz rule for `partialDeriv` on the Cauchy product of operator-valued formal series. -/
theorem partialDeriv_seriesMul (i : Fin n) (F G : FormalSeries n (Module.End R M)) :
    partialDeriv i (seriesMul F G) =
      seriesMul (partialDeriv i F) G + seriesMul F (partialDeriv i G) := by
  funext ν
  exact partialDeriv_cauchy_aux (· * ·) (fun _ _ _ => smul_mul_assoc _ _ _)
    (fun _ _ _ => mul_smul_comm _ _ _) F G i ν

/-- Leibniz rule for `partialDeriv` on the Cauchy action of an operator-valued series. -/
theorem partialDeriv_seriesAct (i : Fin n) (F : FormalSeries n (Module.End R M))
    (f : FormalSeries n M) :
    partialDeriv i (seriesAct F f) =
      seriesAct (partialDeriv i F) f + seriesAct F (partialDeriv i f) := by
  ext ν
  exact partialDeriv_cauchy_aux (fun A x => A x) (fun _ _ _ => rfl)
    (fun k A x => map_nsmul A k x) F f i ν

/-- Any operator family obeying the formal shift-additivity law is pairwise commuting. -/
theorem commute_of_additive {E : (Fin n → ℕ) → Module.End R M}
    (hadd : ∀ α β,
      (∏ i : Fin n, ((Nat.choose (α i + β i) (α i) : ℕ) : R)) • E (α + β) = E α * E β)
    (α β : Fin n → ℕ) : Commute (E α) (E β) := by
  unfold Commute SemiconjBy
  rw [← hadd α β, ← hadd β α, add_comm α β]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Nat.add_comm (β i) (α i), Nat.choose_symm_add]

end Cauchy

/-! ### Formal Taylor shift operators, additivity, converse, and flow laws -/

section TaylorShift

variable {R M : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup M] [Module R M]

/-- The `ν`-th coefficient operator of the formal Taylor shift `exp(∑_i t_i D_i)`:
`taylorShiftOp D ν = (∏ i, (ν i)!⁻¹) • ∏ i, (D i)^(ν i)`. -/
def taylorShiftOp (D : Fin n → Module.End R M) (ν : Fin n → ℕ) : Module.End R M :=
  (∏ i : Fin n, algebraMap ℚ R (((ν i).factorial : ℚ)⁻¹)) •
    orderedProd (fun i => (D i) ^ (ν i))

/-- The formal Taylor shift of `m : M` along `D : Fin n → Module.End R M`:
`taylorShift D m ν = taylorShiftOp D ν m`. -/
def taylorShift (D : Fin n → Module.End R M) (m : M) : FormalSeries n M :=
  fun ν => taylorShiftOp D ν m

@[simp]
theorem taylorShiftOp_zero (D : Fin n → Module.End R M) :
    taylorShiftOp D 0 = 1 := by
  simp [taylorShiftOp, orderedProd_one]

@[simp]
theorem taylorShift_zero_apply (D : Fin n → Module.End R M) (m : M) :
    taylorShift D m 0 = m := by
  simp [taylorShift]

@[simp]
theorem taylorShift_zero_elem (D : Fin n → Module.End R M) :
    taylorShift D (0 : M) = 0 := by
  ext ν; simp [taylorShift]

@[simp]
theorem taylorShiftOp_single (D : Fin n → Module.End R M) (i : Fin n) :
    taylorShiftOp D (Pi.single i 1) = D i := by
  unfold taylorShiftOp
  have hfac : ∀ j : Fin n, ((Pi.single i 1 : Fin n → ℕ) j).factorial = 1 := fun j => by
    by_cases hji : j = i
    · subst hji; simp
    · simp [Pi.single_eq_of_ne hji]
  have hprod : orderedProd (fun j => (D j) ^ ((Pi.single i 1 : Fin n → ℕ) j)) = D i := by
    rw [orderedProd_eq_single i]
    · simp
    · intro j hji; simp [Pi.single_eq_of_ne hji]
  simp [hfac, hprod]

@[simp]
theorem taylorShiftOp_zero_deriv :
    taylorShiftOp (R := R) (M := M) (0 : Fin n → Module.End R M) = constSeries 1 := by
  funext ν
  by_cases hν : ν = 0
  · subst hν; simp
  · rw [constSeries_apply_ne _ hν]
    obtain ⟨i, _, hi, _, _, _⟩ := exists_dec_of_ne_zero hν
    have hzero : orderedProd (fun j => (0 : Module.End R M) ^ (ν j)) = 0 := by
      unfold orderedProd
      exact List.prod_eq_zero (List.mem_map.mpr ⟨i, List.mem_finRange i, by simp [zero_pow hi]⟩)
    simp [taylorShiftOp, hzero]

private theorem rat_choose_mul_inv_factorial (a b : ℕ) :
    ((Nat.choose (a + b) a : ℕ) : ℚ) * (((a + b).factorial : ℚ)⁻¹) =
      ((a.factorial : ℚ)⁻¹) * ((b.factorial : ℚ)⁻¹) := by
  have hab : ((a + b).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have ha : (a.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hb : (b.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hq : ((Nat.choose (a + b) a : ℕ) : ℚ) * (a.factorial : ℚ) * (b.factorial : ℚ) =
      ((a + b).factorial : ℚ) := by
    have hnat : Nat.choose (a + b) a * a.factorial * b.factorial = (a + b).factorial := by
      rw [Nat.choose_symm_add]; exact Nat.add_choose_mul_factorial_mul_factorial a b
    exact_mod_cast hnat
  have h1 : ((Nat.choose (a + b) a : ℕ) : ℚ) * (((a + b).factorial : ℚ)⁻¹) *
      ((a.factorial : ℚ) * (b.factorial : ℚ)) = 1 := by
    calc
      ((Nat.choose (a + b) a : ℕ) : ℚ) * (((a + b).factorial : ℚ)⁻¹) *
          ((a.factorial : ℚ) * (b.factorial : ℚ))
        = (((Nat.choose (a + b) a : ℕ) : ℚ) * (a.factorial : ℚ) * (b.factorial : ℚ)) *
            (((a + b).factorial : ℚ)⁻¹) := by ring
      _ = ((a + b).factorial : ℚ) * (((a + b).factorial : ℚ)⁻¹) := by rw [hq]
      _ = 1 := mul_inv_cancel₀ hab
  have h2 : (a.factorial : ℚ) * (b.factorial : ℚ) *
      (((a.factorial : ℚ)⁻¹) * ((b.factorial : ℚ)⁻¹)) = 1 := by
    calc
      (a.factorial : ℚ) * (b.factorial : ℚ) *
          (((a.factorial : ℚ)⁻¹) * ((b.factorial : ℚ)⁻¹))
        = ((a.factorial : ℚ) * (a.factorial : ℚ)⁻¹) *
            ((b.factorial : ℚ) * (b.factorial : ℚ)⁻¹) := by ring
      _ = 1 := by rw [mul_inv_cancel₀ ha, mul_inv_cancel₀ hb, one_mul]
  calc
    ((Nat.choose (a + b) a : ℕ) : ℚ) * (((a + b).factorial : ℚ)⁻¹)
      = ((Nat.choose (a + b) a : ℕ) : ℚ) * (((a + b).factorial : ℚ)⁻¹) *
          ((a.factorial : ℚ) * (b.factorial : ℚ)) *
          (((a.factorial : ℚ)⁻¹) * ((b.factorial : ℚ)⁻¹)) := by rw [mul_assoc, h2, mul_one]
    _ = ((a.factorial : ℚ)⁻¹) * ((b.factorial : ℚ)⁻¹) := by rw [h1, one_mul]

/-- Denominator-free formal shift-additivity law for `taylorShiftOp` (Paper F, Lemma 3.7):
`(∏ i, C(α i + β i, α i)) • taylorShiftOp D (α + β) = taylorShiftOp D α * taylorShiftOp D β`. -/
theorem taylorShift_additive_choose {D : Fin n → Module.End R M}
    (hD : ∀ i j, Commute (D i) (D j)) (α β : Fin n → ℕ) :
    (∏ i : Fin n, ((Nat.choose (α i + β i) (α i) : ℕ) : R)) • taylorShiftOp D (α + β) =
      taylorShiftOp D α * taylorShiftOp D β := by
  unfold taylorShiftOp
  rw [smul_smul, smul_mul_smul_comm]
  have hscalar :
      (∏ i : Fin n, ((Nat.choose (α i + β i) (α i) : ℕ) : R)) *
          (∏ i : Fin n, algebraMap ℚ R ((((α + β) i).factorial : ℚ)⁻¹)) =
        (∏ i : Fin n, algebraMap ℚ R (((α i).factorial : ℚ)⁻¹)) *
          (∏ i : Fin n, algebraMap ℚ R (((β i).factorial : ℚ)⁻¹)) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [Pi.add_apply]
    rw [← map_natCast (algebraMap ℚ R), ← map_mul, ← map_mul, rat_choose_mul_inv_factorial]
  have hop :
      orderedProd (fun i => (D i) ^ ((α + β) i)) =
        orderedProd (fun i => (D i) ^ (α i)) * orderedProd (fun i => (D i) ^ (β i)) := by
    have hpow : (fun i => (D i) ^ ((α + β) i)) = fun i => (D i) ^ (α i) * (D i) ^ (β i) := by
      ext i : 1; exact pow_add (D i) (α i) (β i)
    rw [hpow]
    exact orderedProd_mul_of_commute fun i j => (hD i j).pow_pow (α i) (β j)
  rw [hscalar, hop]

/-- `ℚ`-scaled formal shift-additivity law for `taylorShiftOp` (Paper F, Lemma 3.7):
`taylorShiftOp D (α + β) = (∏ i, C(α i + β i, α i)⁻¹) • (taylorShiftOp D α * taylorShiftOp D β)`. -/
theorem taylorShift_additive {D : Fin n → Module.End R M}
    (hD : ∀ i j, Commute (D i) (D j)) (α β : Fin n → ℕ) :
    taylorShiftOp D (α + β) =
      (∏ i : Fin n, algebraMap ℚ R (((Nat.choose (α i + β i) (α i) : ℕ) : ℚ)⁻¹)) •
        (taylorShiftOp D α * taylorShiftOp D β) := by
  rw [← taylorShift_additive_choose hD α β, smul_smul]
  have hprod :
      (∏ i : Fin n, algebraMap ℚ R (((Nat.choose (α i + β i) (α i) : ℕ) : ℚ)⁻¹)) *
          (∏ i : Fin n, ((Nat.choose (α i + β i) (α i) : ℕ) : R)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [← map_natCast (algebraMap ℚ R), ← map_mul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right _ _)).ne'),
      map_one]
  rw [hprod, one_smul]

omit [Algebra ℚ R] in
private theorem prod_choose_add_single (ν : Fin n → ℕ) (i : Fin n) :
    (∏ j : Fin n, ((Nat.choose (ν j + (Pi.single i 1 : Fin n → ℕ) j) (ν j) : ℕ) : R)) =
      ((ν i + 1 : ℕ) : R) := by
  rw [Finset.prod_eq_single i]
  · simp [Nat.choose_succ_self_right]
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

theorem commute_taylorShiftOp_deriv {D : Fin n → Module.End R M}
    (hD : ∀ i j, Commute (D i) (D j)) (ν : Fin n → ℕ) (i : Fin n) :
    Commute (taylorShiftOp D ν) (D i) := by
  rw [← taylorShiftOp_single D i]
  exact commute_of_additive (taylorShift_additive_choose hD) ν (Pi.single i 1)

/-- Differentiating `taylorShift D m` in direction `i` applies `D i` to `m`. -/
theorem partialDeriv_taylorShift {D : Fin n → Module.End R M}
    (hD : ∀ i j, Commute (D i) (D j)) (i : Fin n) (m : M) :
    partialDeriv i (taylorShift D m) = taylorShift D (D i m) := by
  ext ν
  rw [partialDeriv_apply_natCast (R := R), ← add_single_one_eq_update]
  have hadd := taylorShift_additive_choose hD ν (Pi.single i 1)
  rw [prod_choose_add_single, taylorShiftOp_single] at hadd
  simpa [taylorShift, mul_apply_eq_comp] using congr_arg (fun f : Module.End R M => f m) hadd

/-- Differentiating `taylorShift D m` in direction `i` applies `D i` coefficientwise. -/
theorem partialDeriv_taylorShift_eq_apply {D : Fin n → Module.End R M}
    (hD : ∀ i j, Commute (D i) (D j)) (i : Fin n) (m : M) :
    partialDeriv i (taylorShift D m) = fun ν => D i (taylorShift D m ν) := by
  rw [partialDeriv_taylorShift hD i m]
  ext ν
  have hcomm := congr_arg (fun f : Module.End R M => f m) (commute_taylorShiftOp_deriv hD ν i).eq
  simpa [taylorShift, mul_apply_eq_comp] using hcomm

/-- Converse (Paper F, Lemma 3.7, l. 2183–2203): any operator family `E` with `E 0 = 1` obeying
the denominator-free formal shift-additivity law has pairwise commuting linear terms
`D i = E (Pi.single i 1)` and equals `taylorShiftOp D`. -/
theorem eq_taylorShift_of_additive {E : (Fin n → ℕ) → Module.End R M} (h0 : E 0 = 1)
    (hadd : ∀ α β,
      (∏ i : Fin n, ((Nat.choose (α i + β i) (α i) : ℕ) : R)) • E (α + β) = E α * E β) :
    (∀ i j, Commute (E (Pi.single i 1)) (E (Pi.single j 1))) ∧
      ∀ ν, E ν = taylorShiftOp (fun i => E (Pi.single i 1)) ν := by
  set D : Fin n → Module.End R M := fun i => E (Pi.single i 1)
  have hcomm : ∀ i j, Commute (D i) (D j) := fun i j =>
    commute_of_additive hadd (Pi.single i 1) (Pi.single j 1)
  refine ⟨hcomm, fun ν => ?_⟩
  suffices h : ∀ d : ℕ, ∀ μ : Fin n → ℕ, (∑ j : Fin n, μ j) = d → E μ = taylorShiftOp D μ from
    h (∑ j : Fin n, ν j) ν rfl
  intro d
  induction d with
  | zero =>
    intro μ hμ
    have hμ0 : μ = 0 := funext fun j => (Finset.sum_eq_zero_iff.mp hμ) j (Finset.mem_univ j)
    subst hμ0; rw [h0, taylorShiftOp_zero]
  | succ k ih =>
    intro μ hμ
    have hne : μ ≠ 0 := fun h => by subst h; simp at hμ
    obtain ⟨i, μ', hi, hμ'i, _, hμ'_add⟩ := exists_dec_of_ne_zero hne
    have hih : E μ' = taylorShiftOp D μ' := ih μ' (sum_dec_eq hμ hμ'_add)
    have hE := hadd μ' (Pi.single i 1)
    rw [prod_choose_add_single, hμ'i, hμ'_add, hih] at hE
    have hT := taylorShift_additive_choose hcomm μ' (Pi.single i 1)
    rw [prod_choose_add_single, hμ'i, hμ'_add, taylorShiftOp_single] at hT
    have heq : (μ i) • (E μ - taylorShiftOp D μ) = 0 := by
      rw [← Nat.cast_smul_eq_nsmul R, smul_sub, hE, hT, sub_self]
    exact sub_eq_zero.mp (eq_zero_of_nsmul_eq_zero_over R hi heq)

/-- Converse from the `ℚ`-scaled formal shift-additivity law. -/
theorem eq_taylorShift_of_additive_inv {E : (Fin n → ℕ) → Module.End R M} (h0 : E 0 = 1)
    (hadd : ∀ α β,
      E (α + β) =
        (∏ i : Fin n, algebraMap ℚ R (((Nat.choose (α i + β i) (α i) : ℕ) : ℚ)⁻¹)) •
          (E α * E β)) :
    (∀ i j, Commute (E (Pi.single i 1)) (E (Pi.single j 1))) ∧
      ∀ ν, E ν = taylorShiftOp (fun i => E (Pi.single i 1)) ν := by
  refine eq_taylorShift_of_additive h0 fun α β => ?_
  rw [hadd α β, smul_smul]
  have hprod :
      (∏ i : Fin n, ((Nat.choose (α i + β i) (α i) : ℕ) : R)) *
          (∏ i : Fin n, algebraMap ℚ R (((Nat.choose (α i + β i) (α i) : ℕ) : ℚ)⁻¹)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [← map_natCast (algebraMap ℚ R), ← map_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right _ _)).ne'),
      map_one]
  rw [hprod, one_smul]

/-- Horizontality equivalence (Paper F, Lemma 3.7): `taylorShift D m` is constant if and only if
`D i m = 0` for all `i`. -/
theorem taylorShift_eq_const_iff_horizontal {D : Fin n → Module.End R M}
    (hD : ∀ i j, Commute (D i) (D j)) (m : M) :
    taylorShift D m = constSeries m ↔ ∀ i, D i m = 0 := by
  constructor
  · intro h i
    have hne : (Pi.single i 1 : Fin n → ℕ) ≠ 0 := fun h0 => by
      have hi := congr_fun h0 i; simp at hi
    simpa [taylorShift, constSeries_apply_ne _ hne] using congr_fun h (Pi.single i 1)
  · intro hm
    have hderiv : ∀ i, partialDeriv i (taylorShift D m) = 0 := fun i => by
      rw [partialDeriv_taylorShift hD i m, hm i, taylorShift_zero_elem]
    simpa using eq_const_of_forall_partialDeriv_eq_zero_over R hderiv

/-- Uniqueness of horizontal formal sections: a series `f` satisfies `∂_i f = D_i ∘ f` for all `i`
if and only if `f = taylorShift D (f 0)`. -/
theorem eq_taylorShift_iff_forall_partialDeriv {D : Fin n → Module.End R M}
    (hD : ∀ i j, Commute (D i) (D j)) (f : FormalSeries n M) :
    (∀ i, partialDeriv i f = fun ν => D i (f ν)) ↔ f = taylorShift D (f 0) := by
  constructor
  · intro hf
    ext ν
    suffices h : ∀ d : ℕ, ∀ μ : Fin n → ℕ, (∑ j : Fin n, μ j) = d →
        f μ = taylorShift D (f 0) μ from h (∑ j : Fin n, ν j) ν rfl
    intro d
    induction d with
    | zero =>
      intro μ hμ
      have hμ0 : μ = 0 := funext fun j => (Finset.sum_eq_zero_iff.mp hμ) j (Finset.mem_univ j)
      subst hμ0; simp
    | succ k ih =>
      intro μ hμ
      have hne : μ ≠ 0 := fun h => by subst h; simp at hμ
      obtain ⟨i, μ', hi, hμ'i, hupd, hμ'_add⟩ := exists_dec_of_ne_zero hne
      have hih := ih μ' (sum_dec_eq hμ hμ'_add)
      have hf' := congr_fun (hf i) μ'
      have hT' := congr_fun (partialDeriv_taylorShift_eq_apply hD i (f 0)) μ'
      rw [partialDeriv_apply, hupd, hμ'i] at hf' hT'
      have heq : (μ i) • (f μ - taylorShift D (f 0) μ) = 0 := by
        rw [smul_sub, hf', hT', hih, sub_self]
      exact sub_eq_zero.mp (eq_zero_of_nsmul_eq_zero_over R hi heq)
  · intro hf i
    rw [hf, partialDeriv_taylorShift_eq_apply hD i (f 0)]

/-- Formal-flow group law for operator-valued Taylor shifts:
`seriesMul (taylorShiftOp D₁) (taylorShiftOp D₂) = taylorShiftOp (D₁ + D₂)`. -/
theorem taylorShiftOp_comp {D₁ D₂ : Fin n → Module.End R M}
    (h₁ : ∀ i j, Commute (D₁ i) (D₁ j)) (h₂ : ∀ i j, Commute (D₂ i) (D₂ j))
    (h₁₂ : ∀ i j, Commute (D₁ i) (D₂ j)) :
    seriesMul (taylorShiftOp D₁) (taylorShiftOp D₂) = taylorShiftOp (D₁ + D₂) := by
  have hsum : ∀ i j, Commute ((D₁ + D₂) i) ((D₁ + D₂) j) := fun i j =>
    ((h₁ i j).add_right (h₁₂ i j)).add_left ((h₁₂ j i).symm.add_right (h₂ i j))
  have hcomm_op : ∀ α i, Commute (taylorShiftOp D₁ α) (D₂ i) := fun α i =>
    Commute.smul_left (Commute.list_prod_left _ _ fun _ hx => by
      rcases List.mem_map.mp hx with ⟨j, _, rfl⟩; exact (h₁₂ j i).pow_left (α j)) _
  have hpd₁ : ∀ i ν, partialDeriv i (taylorShiftOp D₁) ν = D₁ i * taylorShiftOp D₁ ν := fun i ν =>
    LinearMap.ext fun m => by
      have h := congr_fun (partialDeriv_taylorShift_eq_apply h₁ i m) ν
      simpa only [partialDeriv_apply, taylorShift, mul_apply_eq_comp, LinearMap.smul_apply] using h
  have hpd₂ : ∀ i ν, partialDeriv i (taylorShiftOp D₂) ν = D₂ i * taylorShiftOp D₂ ν := fun i ν =>
    LinearMap.ext fun m => by
      have h := congr_fun (partialDeriv_taylorShift_eq_apply h₂ i m) ν
      simpa only [partialDeriv_apply, taylorShift, mul_apply_eq_comp, LinearMap.smul_apply] using h
  ext ν m
  let f : FormalSeries n M := fun μ => seriesMul (taylorShiftOp D₁) (taylorShiftOp D₂) μ m
  have hf0 : f 0 = m := by
    have h0sub : (0 : Fin n → ℕ) - 0 = 0 := funext fun _ => rfl
    simp [f, seriesMul, h0sub]
  have hfd : ∀ i, partialDeriv i f = fun μ => (D₁ + D₂) i (f μ) := by
    intro i; ext μ
    have hleib := congr_arg (fun A : Module.End R M => A m)
      (congr_fun (partialDeriv_seriesMul i (taylorShiftOp D₁) (taylorShiftOp D₂)) μ)
    have hpd_f : partialDeriv i f μ =
        (partialDeriv i (seriesMul (taylorShiftOp D₁) (taylorShiftOp D₂)) μ) m := rfl
    rw [hpd_f, hleib]
    simp only [Pi.add_apply, LinearMap.add_apply, seriesMul, LinearMap.sum_apply,
      mul_apply_eq_comp, hpd₁, hpd₂]
    have hrew :
        ∑ α ∈ Finset.Iic μ, taylorShiftOp D₁ α (D₂ i (taylorShiftOp D₂ (μ - α) m)) =
          ∑ α ∈ Finset.Iic μ, D₂ i (taylorShiftOp D₁ α (taylorShiftOp D₂ (μ - α) m)) :=
      Finset.sum_congr rfl fun α _ => by
        simpa only [mul_apply_eq_comp] using
          congr_arg (fun A : Module.End R M => A (taylorShiftOp D₂ (μ - α) m)) (hcomm_op α i).eq
    rw [hrew, ← map_sum (D₁ i), ← map_sum (D₂ i)]
    simp only [f, seriesMul, LinearMap.sum_apply, mul_apply_eq_comp]
  simpa [f, hf0, taylorShift] using
    congr_fun ((eq_taylorShift_iff_forall_partialDeriv hsum f).mp hfd) ν

/-- Formal-flow composition on elements:
`seriesAct (taylorShiftOp D₁) (taylorShift D₂ m) = taylorShift (D₁ + D₂) m`. -/
theorem taylorShift_comp {D₁ D₂ : Fin n → Module.End R M}
    (h₁ : ∀ i j, Commute (D₁ i) (D₁ j)) (h₂ : ∀ i j, Commute (D₂ i) (D₂ j))
    (h₁₂ : ∀ i j, Commute (D₁ i) (D₂ j)) (m : M) :
    seriesAct (taylorShiftOp D₁) (taylorShift D₂ m) = taylorShift (D₁ + D₂) m := by
  ext ν
  have h := congr_arg (fun A : Module.End R M => A m)
    (congr_fun (taylorShiftOp_comp h₁ h₂ h₁₂) ν)
  simpa [seriesAct, seriesMul, taylorShift, LinearMap.sum_apply, mul_apply_eq_comp] using h

/-- Formal-flow right inverse law: `exp(t · D) * exp(-t · D) = 1`. -/
theorem taylorShiftOp_mul_neg {D : Fin n → Module.End R M}
    (hD : ∀ i j, Commute (D i) (D j)) :
    seriesMul (taylorShiftOp D) (taylorShiftOp (-D)) = constSeries 1 := by
  rw [taylorShiftOp_comp (D₁ := D) (D₂ := -D) hD
    (fun i j => (hD i j).neg_left.neg_right) (fun i j => (hD i j).neg_right),
    add_neg_cancel, taylorShiftOp_zero_deriv]

/-- Formal-flow left inverse law: `exp(-t · D) * exp(t · D) = 1`. -/
theorem taylorShiftOp_neg_mul {D : Fin n → Module.End R M}
    (hD : ∀ i j, Commute (D i) (D j)) :
    seriesMul (taylorShiftOp (-D)) (taylorShiftOp D) = constSeries 1 := by
  rw [taylorShiftOp_comp (D₁ := -D) (D₂ := D)
    (fun i j => (hD i j).neg_left.neg_right) hD (fun i j => (hD i j).neg_left),
    neg_add_cancel, taylorShiftOp_zero_deriv]

/-- Inverting the formal Taylor shift recovers the constant series `constSeries m`. -/
theorem taylorShift_neg_act {D : Fin n → Module.End R M}
    (hD : ∀ i j, Commute (D i) (D j)) (m : M) :
    seriesAct (taylorShiftOp (-D)) (taylorShift D m) = constSeries m := by
  rw [taylorShift_comp (D₁ := -D) (D₂ := D)
    (fun i j => (hD i j).neg_left.neg_right) hD (fun i j => (hD i j).neg_left),
    neg_add_cancel]
  ext ν
  by_cases hν : ν = 0
  · subst hν; simp
  · simp [taylorShift, constSeries_apply_ne _ hν]

end TaylorShift

end ExoticS4.FormalTaylorShift
