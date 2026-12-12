/-
Polynomial identity principle over `ℚ`-modules, convolution powers on connected-filtered
bialgebras, and power-series functional calculus on `WithConv (H →ₗ[k] H)`
(Paper F Lemma 6.5, l.3895, l.3981–4008).
-/
module

public import ExoticS4.Lib.Algebra.ConilpotentCoalgebra
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.RingTheory.Bialgebra.Convolution
public import Mathlib.RingTheory.Binomial
public import Mathlib.RingTheory.PowerSeries.Binomial
public import Mathlib.RingTheory.PowerSeries.Log
public import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# Convolution Powers and Power-Series Functional Calculus

Foundational power-series functional calculus on `WithConv (H →ₗ[k] H)` for connected-filtered
bialgebras `(H, F)` (Paper F Lemma 6.5, l.3895, l.3981–4008):

* Polynomial identity principle over `ℚ`-modules.
* Filtration vanishing of convolution powers (`convPow_eq_zero_of_mem_fil`).
* `convEvalAlgHom : PowerSeries k →ₐ[k] WithConv (H →ₗ[k] H)` and substitution compatibility
  `convEval_subst`.
-/

@[expose] public noncomputable section

namespace ExoticS4.ConilpotentAdamsTor

open TensorProduct Coalgebra Bialgebra WithConv
open ExoticS4.ConilpotentCoalgebra
open scoped Polynomial PowerSeries

/-! ### Section 1: Polynomial identity principle over `ℚ`-modules -/

section RatPolyIdentity

/-- The `j`-th binomial polynomial `X (X - 1) ⋯ (X - j + 1) / j!` in `ℚ[X]`. -/
def binomPoly (j : ℕ) : ℚ[X] :=
  (j.factorial : ℚ)⁻¹ • descPochhammer ℚ j

theorem binomPoly_eval (j : ℕ) (s : ℚ) :
    (binomPoly j).eval s = Ring.choose s j := by
  rw [binomPoly, Polynomial.eval_smul, smul_eq_mul, Ring.choose_eq_smul, smul_eq_mul]
  congr 1
  induction j with
  | zero => simp
  | succ j ih =>
    rw [descPochhammer_succ_right, descPochhammer_succ_right, Polynomial.eval_mul,
      Polynomial.smeval_mul, ih, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast,
      Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast, pow_one, pow_zero,
      nsmul_eq_mul, mul_one]

theorem binomPoly_natDegree (j : ℕ) : (binomPoly j).natDegree = j := by
  have hne : (j.factorial : ℚ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))
  rw [binomPoly, Polynomial.smul_eq_C_mul, Polynomial.natDegree_C_mul hne,
    descPochhammer_natDegree]

theorem binomPoly_leadingCoeff (j : ℕ) :
    (binomPoly j).leadingCoeff = (j.factorial : ℚ)⁻¹ := by
  rw [binomPoly, Polynomial.smul_eq_C_mul, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
    (monic_descPochhammer ℚ j).leadingCoeff, mul_one]

/-- Every polynomial `p : ℚ[X]` of degree `< d` is a `ℚ`-linear combination of
`binomPoly 0, ..., binomPoly (d - 1)`. -/
theorem exists_binomPoly_decomp :
    ∀ d : ℕ, ∀ p : ℚ[X], p = 0 ∨ p.natDegree < d →
      ∃ a : ℕ → ℚ, p = ∑ j ∈ Finset.range d, a j • binomPoly j
  | 0, p, hp => by
    rcases hp with rfl | hlt
    · exact ⟨fun _ => 0, by simp⟩
    · exact absurd hlt (Nat.not_lt_zero _)
  | d + 1, p, hp => by
    by_cases hlt : p = 0 ∨ p.natDegree < d
    · obtain ⟨a, ha⟩ := exists_binomPoly_decomp d p hlt
      refine ⟨fun j => if j < d then a j else 0, ?_⟩
      rw [Finset.sum_range_succ, ha]
      simp only [lt_irrefl, ↓reduceIte, zero_smul, add_zero]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp [Finset.mem_range.mp hj]
    · push Not at hlt
      have hdeg : p.natDegree = d := by
        rcases hp with h0 | hle
        · exact absurd h0 hlt.1
        · omega
      let c : ℚ := p.leadingCoeff * (d.factorial : ℚ)
      have hc : c ≠ 0 := by
        intro hc
        have hf : (d.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
        exact hlt.1 (Polynomial.leadingCoeff_eq_zero.mp ((mul_eq_zero.mp hc).resolve_right hf))
      let q : ℚ[X] := p - c • binomPoly d
      have hq : q = 0 ∨ q.natDegree < d := by
        by_cases hq0 : q = 0
        · exact Or.inl hq0
        · refine Or.inr ?_
          have hlead : (c • binomPoly d).leadingCoeff = p.leadingCoeff := by
            rw [Polynomial.smul_eq_C_mul, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
              binomPoly_leadingCoeff]
            dsimp [c]
            rw [mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)),
              mul_one]
          have hdeg_c : (c • binomPoly d).natDegree = d := by
            rw [Polynomial.smul_eq_C_mul, Polynomial.natDegree_C_mul hc, binomPoly_natDegree]
          have hne_c : c • binomPoly d ≠ 0 := by
            intro h0
            rw [h0, Polynomial.leadingCoeff_zero] at hlead
            exact hlt.1 (Polynomial.leadingCoeff_eq_zero.mp hlead.symm)
          have hdeg_eq : p.degree = (c • binomPoly d).degree := by
            rw [Polynomial.degree_eq_natDegree hlt.1, Polynomial.degree_eq_natDegree hne_c,
              hdeg, hdeg_c]
          have hlt_deg : q.degree < p.degree :=
            Polynomial.degree_sub_lt_left hdeg_eq hlt.1 hlead.symm
          rw [Polynomial.degree_eq_natDegree hq0, Polynomial.degree_eq_natDegree hlt.1, hdeg,
            Nat.cast_lt] at hlt_deg
          exact hlt_deg
      obtain ⟨a, ha⟩ := exists_binomPoly_decomp d q hq
      refine ⟨fun j => if j < d then a j else c, ?_⟩
      rw [Finset.sum_range_succ]
      simp only [lt_irrefl, ↓reduceIte]
      have hsum : ∑ j ∈ Finset.range d, (if j < d then a j else c) • binomPoly j = q := by
        rw [ha]
        refine Finset.sum_congr rfl fun j hj => ?_
        simp [Finset.mem_range.mp hj]
      rw [hsum]
      dsimp [q]
      abel

/-- Binomial-basis vanishing over any `ℚ`-module: if `∑_{j < d} choose(n, j) • v_j = 0` for all
`n : ℕ`, then `v_j = 0` for all `j < d`. -/
theorem binom_sum_eq_zero_of_nat {M : Type*} [AddCommGroup M] [Module ℚ M]
    (d : ℕ) (v : ℕ → M)
    (h : ∀ n : ℕ, ∑ j ∈ Finset.range d, Ring.choose (n : ℚ) j • v j = 0) :
    ∀ j < d, v j = 0 := by
  intro j hj
  induction j using Nat.strong_induction_on with
  | ind m ih =>
    have hm := h m
    have hsplit :
        ∑ i ∈ Finset.range d, Ring.choose (m : ℚ) i • v i = v m := by
      rw [Finset.sum_eq_single m]
      · rw [Ring.choose_natCast, Nat.choose_self, Nat.cast_one, one_smul]
      · intro i hi hne
        have hi' : i < d := Finset.mem_range.mp hi
        by_cases hilt : i < m
        · rw [ih i hilt hi', smul_zero]
        · have hgt : m < i := by omega
          rw [Ring.choose_natCast, Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, zero_smul]
      · intro hm_not
        exact absurd (Finset.mem_range.mpr hj) hm_not
    rwa [hsplit] at hm

/-- Polynomial identity principle over any `ℚ`-module: a finite polynomial-weighted sum
`s ↦ ∑ i ∈ S, (p i).eval s • v i` vanishing at all `n : ℕ` vanishes identically on `ℚ`. -/
theorem ratPolyFun_eq_zero_of_nat {M : Type*} [AddCommGroup M] [Module ℚ M]
    {ι : Type*} (S : Finset ι) (p : ι → ℚ[X]) (v : ι → M)
    (h : ∀ n : ℕ, ∑ i ∈ S, (p i).eval (n : ℚ) • v i = 0) :
    ∀ s : ℚ, ∑ i ∈ S, (p i).eval s • v i = 0 := by
  classical
  let d : ℕ := S.sup (fun i => (p i).natDegree + 1)
  have hdeg : ∀ i ∈ S, p i = 0 ∨ (p i).natDegree < d := by
    intro i hi
    right
    have hle : (p i).natDegree + 1 ≤ d := Finset.le_sup (f := fun i => (p i).natDegree + 1) hi
    omega
  let a : ι → ℕ → ℚ := fun i =>
    if hi : i ∈ S then (exists_binomPoly_decomp d (p i) (hdeg i hi)).choose else fun _ => 0
  have hpa : ∀ i ∈ S, p i = ∑ j ∈ Finset.range d, a i j • binomPoly j := by
    intro i hi
    simp only [a, hi, ↓reduceDIte]
    exact (exists_binomPoly_decomp d (p i) (hdeg i hi)).choose_spec
  let w : ℕ → M := fun j => ∑ i ∈ S, a i j • v i
  have hrew : ∀ s : ℚ,
      ∑ i ∈ S, (p i).eval s • v i = ∑ j ∈ Finset.range d, Ring.choose s j • w j := by
    intro s
    calc
      ∑ i ∈ S, (p i).eval s • v i
          = ∑ i ∈ S, (∑ j ∈ Finset.range d, a i j * Ring.choose s j) • v i := by
            refine Finset.sum_congr rfl fun i hi => ?_
            rw [hpa i hi]
            change Polynomial.evalRingHom s _ • v i = _
            rw [map_sum]
            congr 1
            refine Finset.sum_congr rfl fun j _ => ?_
            change (a i j • binomPoly j).eval s = _
            rw [Polynomial.eval_smul, smul_eq_mul, binomPoly_eval]
      _ = ∑ i ∈ S, ∑ j ∈ Finset.range d, (a i j * Ring.choose s j) • v i := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_smul ..
      _ = ∑ j ∈ Finset.range d, ∑ i ∈ S, Ring.choose s j • (a i j • v i) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
            rw [mul_comm, mul_smul]
      _ = ∑ j ∈ Finset.range d, Ring.choose s j • w j := by
            refine Finset.sum_congr rfl fun j _ => (Finset.smul_sum).symm
  have hw : ∀ j < d, w j = 0 :=
    binom_sum_eq_zero_of_nat d w (fun n => by rw [← hrew (n : ℚ)]; exact h n)
  intro s
  rw [hrew s]
  exact Finset.sum_eq_zero fun j hj => by rw [hw j (Finset.mem_range.mp hj), smul_zero]

/-- Coefficient uniqueness for polynomial functions `ℚ → M` valued in any `ℚ`-module `M`. -/
theorem poly_sum_coeff_eq_zero {M : Type*} [AddCommGroup M] [Module ℚ M]
    (d : ℕ) (v : ℕ → M)
    (h : ∀ s : ℚ, ∑ j ∈ Finset.range d, s ^ j • v j = 0) :
    ∀ j < d, v j = 0 := by
  induction d generalizing v with
  | zero =>
    intro j hj
    exact absurd hj (Nat.not_lt_zero _)
  | succ d ih =>
    have hv0 : v 0 = 0 := by
      have h0 := h 0
      rw [Finset.sum_range_succ'] at h0
      simp only [pow_zero, one_smul, zero_pow (Nat.succ_ne_zero _), zero_smul,
        Finset.sum_const_zero, zero_add] at h0
      exact h0
    have hshift : ∀ s : ℚ, ∑ j ∈ Finset.range d, s ^ j • v (j + 1) = 0 := by
      intro s
      by_cases hs : s = 0
      · subst hs
        have hpos : ∀ n : ℕ, ∑ j ∈ Finset.range d, ((n + 1 : ℕ) : ℚ) ^ j • v (j + 1) = 0 := by
          intro n
          have hn := h ((n + 1 : ℕ) : ℚ)
          rw [Finset.sum_range_succ', hv0, smul_zero, add_zero] at hn
          have hne : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
          have hmul : ((n + 1 : ℕ) : ℚ) •
              (∑ j ∈ Finset.range d, ((n + 1 : ℕ) : ℚ) ^ j • v (j + 1)) = 0 := by
            rw [Finset.smul_sum]
            convert hn using 2 with j _
            rw [← mul_smul, ← pow_succ']
          have := congr_arg (((n + 1 : ℕ) : ℚ)⁻¹ • ·) hmul
          rwa [inv_smul_smul₀ hne, smul_zero] at this
        have hnat : ∀ n : ℕ, ∑ j ∈ Finset.range d,
            ((Polynomial.X + 1 : ℚ[X]) ^ j).eval (n : ℚ) • v (j + 1) = 0 := by
          intro n
          convert hpos n using 2 with j _
          simp [Nat.cast_add]
        have hall := ratPolyFun_eq_zero_of_nat (Finset.range d)
          (fun j => (Polynomial.X + 1 : ℚ[X]) ^ j) (fun j => v (j + 1)) hnat (-1)
        simpa using hall
      · have hsn := h s
        rw [Finset.sum_range_succ', hv0, smul_zero, add_zero] at hsn
        have hmul : s • (∑ j ∈ Finset.range d, s ^ j • v (j + 1)) = 0 := by
          rw [Finset.smul_sum]
          convert hsn using 2 with j _
          rw [← mul_smul, ← pow_succ']
        have := congr_arg (s⁻¹ • ·) hmul
        rwa [inv_smul_smul₀ hs, smul_zero] at this
    intro j hj
    cases j with
    | zero => exact hv0
    | succ j => exact ih (fun i => v (i + 1)) hshift j (Nat.lt_of_succ_lt_succ hj)

/-- If two polynomial sums `ℚ → M` agree everywhere, all their coefficients coincide. -/
theorem poly_sum_coeff_eq {M : Type*} [AddCommGroup M] [Module ℚ M]
    (d : ℕ) (v w : ℕ → M)
    (h : ∀ s : ℚ, ∑ j ∈ Finset.range d, s ^ j • v j = ∑ j ∈ Finset.range d, s ^ j • w j) :
    ∀ j < d, v j = w j := by
  intro j hj
  have hsub : ∀ s : ℚ, ∑ i ∈ Finset.range d, s ^ i • (v i - w i) = 0 := by
    intro s
    simp_rw [smul_sub, Finset.sum_sub_distrib, h s, sub_self]
  exact sub_eq_zero.mp (poly_sum_coeff_eq_zero d (fun i => v i - w i) hsub j hj)

/-- Reindexing a double sum over `range N × range N` by total degree `i + j < 2 * N`. -/
theorem sum_range_mul_eq_sum_antidiagonal {M : Type*} [AddCommMonoid M]
    (N : ℕ) (g : ℕ → ℕ → M) :
    ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, g i j =
      ∑ m ∈ Finset.range (2 * N), ∑ p ∈ Finset.antidiagonal m,
        if p.1 < N ∧ p.2 < N then g p.1 p.2 else 0 := by
  rw [← Finset.sum_product']
  symm
  rw [Finset.sum_sigma', Finset.sum_ite, Finset.sum_const_zero, add_zero]
  refine Finset.sum_nbij (fun q => q.2) ?_ ?_ ?_ ?_
  · intro q hq
    rw [Finset.mem_filter] at hq
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    exact hq.2
  · rintro ⟨m₁, p₁⟩ hq₁ ⟨m₂, p₂⟩ hq₂ heq
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_sigma] at hq₁ hq₂
    dsimp at heq
    subst heq
    have hm1 : p₁.1 + p₁.2 = m₁ := Finset.mem_antidiagonal.mp hq₁.1.2
    have hm2 : p₁.1 + p₁.2 = m₂ := Finset.mem_antidiagonal.mp hq₂.1.2
    have hm : m₁ = m₂ := hm1.symm.trans hm2
    subst hm
    rfl
  · intro p hp
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    refine ⟨⟨p.1 + p.2, p⟩, ?_, rfl⟩
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range,
      Finset.mem_antidiagonal]
    dsimp
    exact ⟨⟨by omega, rfl⟩, hp⟩
  · intro _ _
    rfl

end RatPolyIdentity

/-! ### Section 2: Convolution powers and local nilpotency on connected-filtered bialgebras -/

section ConvolutionPowers

variable (k H : Type*) [CommRing k] [Ring H] [Bialgebra k H]

/-- The `j`-th convolution power `J^{* j}` of the augmentation projection `augProjEnd k H`. -/
def augProjPow (j : ℕ) : H →ₗ[k] H :=
  (toConv (augProjEnd k H) ^ j).ofConv

variable {k H}

@[simp]
theorem augProjPow_zero :
    augProjPow k H 0 = Algebra.linearMap k H ∘ₗ Coalgebra.counit :=
  rfl

@[simp]
theorem augProjPow_one :
    augProjPow k H 1 = augProjEnd k H := by
  simp [augProjPow]

theorem augProjPow_zero_apply (x : H) :
    augProjPow k H 0 x = algebraMap k H (Coalgebra.counit (R := k) x) :=
  rfl

theorem toConv_id_eq_one_add_augProjEnd :
    toConv (LinearMap.id : H →ₗ[k] H) = 1 + toConv (augProjEnd k H) := by
  apply WithConv.ext
  ext x
  simp [Algebra.algebraMap_eq_smul_one]

/-- Any `f : H →ₗ[k] H` with `f 1 = 0` satisfies `f ∘ augProjEnd = f`. -/
theorem comp_augProjEnd_eq_self {f : H →ₗ[k] H} (hf : f 1 = 0) :
    f.comp (augProjEnd k H) = f := by
  ext x
  simp [augProjEnd_apply, map_sub, map_smul, hf]

/-- Key identity: if `f 1 = 0` and `g 1 = 0`, their convolution product factors through
`reducedComul k H`. -/
theorem convMul_eq_mul'_comp_map_comp_reducedComul {f g : H →ₗ[k] H}
    (hf : f 1 = 0) (hg : g 1 = 0) :
    (toConv f * toConv g).ofConv =
      LinearMap.mul' k H ∘ₗ TensorProduct.map f g ∘ₗ reducedComul k H := by
  rw [reducedComul_eq_map_augProjEnd_comp_comul]
  have hmap : TensorProduct.map f g ∘ₗ
      (TensorProduct.map (augProjEnd k H) (augProjEnd k H) ∘ₗ Coalgebra.comul) =
      TensorProduct.map f g ∘ₗ Coalgebra.comul := by
    rw [← LinearMap.comp_assoc, ← TensorProduct.map_comp, comp_augProjEnd_eq_self hf,
      comp_augProjEnd_eq_self hg]
  rw [hmap]
  rfl

theorem convMul_apply_one_eq_zero {f g : H →ₗ[k] H} (hf : f 1 = 0) (hg : g 1 = 0) :
    (toConv f * toConv g).ofConv 1 = 0 := by
  rw [convMul_eq_mul'_comp_map_comp_reducedComul hf hg]
  simp

theorem convPow_apply_one_eq_zero {f : H →ₗ[k] H} (hf : f 1 = 0) :
    ∀ {j : ℕ}, 1 ≤ j → (toConv f ^ j).ofConv 1 = 0
  | 0, hj => absurd hj (by omega)
  | 1, _ => by simpa using hf
  | j + 2, _ => by
    rw [pow_succ]
    exact convMul_apply_one_eq_zero (convPow_apply_one_eq_zero hf (Nat.succ_pos j)) hf

theorem convPow_succ_eq_mul'_comp_reducedComul {f : H →ₗ[k] H} (hf : f 1 = 0) (j : ℕ) (hj : 1 ≤ j) :
    (toConv f ^ (j + 1)).ofConv =
      LinearMap.mul' k H ∘ₗ TensorProduct.map (toConv f ^ j).ofConv f ∘ₗ reducedComul k H := by
  rw [pow_succ]
  exact convMul_eq_mul'_comp_map_comp_reducedComul (convPow_apply_one_eq_zero hf hj) hf

/-- If `f 1 = 0`, then for any connected filtration `F`, the `(n + 1)`-th convolution power of `f`
vanishes on `F.fil n`. -/
theorem convPow_succ_eq_zero_of_mem_fil (F : ConnectedFiltration k H)
    {f : H →ₗ[k] H} (hf : f 1 = 0) :
    ∀ (n : ℕ) {x : H}, x ∈ F.fil n → (toConv f ^ (n + 1)).ofConv x = 0
  | 0, x, hx => by
    rw [F.fil_zero] at hx
    rcases hx with ⟨r, rfl⟩
    simp [Algebra.algebraMap_eq_smul_one, hf]
  | n + 1, x, hx => by
    rw [convPow_succ_eq_mul'_comp_reducedComul hf (n + 1) (Nat.succ_pos n), LinearMap.comp_apply,
      LinearMap.comp_apply]
    have hΔ : reducedComul k H x ∈
        submoduleTensor (F.fil n ⊓ kerCounit k H) (F.fil n ⊓ kerCounit k H) :=
      F.reducedComul_mem n x hx
    rcases hΔ with ⟨t, ht⟩
    rw [← ht]
    suffices hzero :
        ∀ u : ↥(F.fil n ⊓ kerCounit k H) ⊗[k] ↥(F.fil n ⊓ kerCounit k H),
          TensorProduct.map (toConv f ^ (n + 1)).ofConv f
            (TensorProduct.map (F.fil n ⊓ kerCounit k H).subtype
              (F.fil n ⊓ kerCounit k H).subtype u) = 0 by
      rw [hzero t, map_zero]
    intro u
    induction u with
    | tmul a b =>
      simp only [TensorProduct.map_tmul, Submodule.coe_subtype]
      rw [convPow_succ_eq_zero_of_mem_fil F hf n a.property.1, zero_tmul]
    | add u₁ u₂ hu₁ hu₂ =>
      rw [map_add, map_add, hu₁, hu₂, add_zero]

/-- If `f 1 = 0` and `x ∈ F.fil n`, then `(toConv f ^ j).ofConv x = 0` for all `j > n`. -/
theorem convPow_eq_zero_of_mem_fil (F : ConnectedFiltration k H)
    {f : H →ₗ[k] H} (hf : f 1 = 0) {n j : ℕ} (hnj : n < j) {x : H} (hx : x ∈ F.fil n) :
    (toConv f ^ j).ofConv x = 0 := by
  have hj : j = (j - 1) + 1 := by omega
  rw [hj]
  exact convPow_succ_eq_zero_of_mem_fil F hf (j - 1) (F.mono (by omega) hx)

/-- For `j ≥ 1`, the `j`-th convolution power `augProjPow k H j` vanishes on `F.fil (j - 1)`. -/
theorem augProjPow_eq_zero_of_lt_fil (F : ConnectedFiltration k H)
    {j : ℕ} (hj : 1 ≤ j) {x : H} (hx : x ∈ F.fil (j - 1)) :
    augProjPow k H j x = 0 :=
  convPow_eq_zero_of_mem_fil F augProjEnd_one (by omega) hx

/-- For any connected filtration `F`, `comul` maps `F.fil n` into `F.fil n ⊗ F.fil n`. -/
theorem comul_mem_fil_tensor_fil (F : ConnectedFiltration k H) (n : ℕ) {x : H}
    (hx : x ∈ F.fil n) :
    Coalgebra.comul (R := k) x ∈ submoduleTensor (F.fil n) (F.fil n) := by
  have h1 : (1 : H) ∈ F.fil n := by
    apply F.mono (Nat.zero_le n)
    rw [F.fil_zero]
    exact ⟨1, by simp⟩
  have hdecomp : Coalgebra.comul (R := k) x =
      reducedComul k H x + x ⊗ₜ[k] 1 + 1 ⊗ₜ[k] x -
        Coalgebra.counit (R := k) x • (1 ⊗ₜ[k] 1) := by
    rw [reducedComul_apply]
    abel
  rw [hdecomp]
  have hred : reducedComul k H x ∈ submoduleTensor (F.fil n) (F.fil n) := by
    cases n with
    | zero =>
      rw [F.fil_zero] at hx
      rcases hx with ⟨r, rfl⟩
      simp
    | succ m =>
      have hle : submoduleTensor (F.fil m ⊓ kerCounit k H) (F.fil m ⊓ kerCounit k H) ≤
          submoduleTensor (F.fil (m + 1)) (F.fil (m + 1)) :=
        submoduleTensor_mono (inf_le_left.trans (F.mono (Nat.le_succ m)))
          (inf_le_left.trans (F.mono (Nat.le_succ m)))
      exact hle (F.reducedComul_mem m x hx)
  exact Submodule.sub_mem _
    (Submodule.add_mem _
      (Submodule.add_mem _ hred (tmul_mem_submoduleTensor hx h1))
      (tmul_mem_submoduleTensor h1 hx))
    (Submodule.smul_mem _ _ (tmul_mem_submoduleTensor h1 h1))

/-- If two linear maps agree on `F.fil n`, their convolution products with corresponding maps
agree on `F.fil n`. -/
theorem convMul_congr_of_mem_fil (F : ConnectedFiltration k H) (n : ℕ)
    {f₁ f₂ g₁ g₂ : WithConv (H →ₗ[k] H)}
    (hf : ∀ a ∈ F.fil n, f₁ a = f₂ a) (hg : ∀ b ∈ F.fil n, g₁ b = g₂ b)
    {x : H} (hx : x ∈ F.fil n) :
    (f₁ * g₁) x = (f₂ * g₂) x := by
  simp only [LinearMap.convMul_apply]
  rcases comul_mem_fil_tensor_fil F n hx with ⟨t, ht⟩
  rw [← ht]
  congr 1
  clear ht
  induction t with
  | tmul a b =>
    simp only [TensorProduct.map_tmul, Submodule.coe_subtype]
    exact congr_arg₂ (· ⊗ₜ[k] ·) (hf a.val a.property) (hg b.val b.property)
  | add u₁ u₂ hu₁ hu₂ =>
    simp only [map_add, hu₁, hu₂]

/-- If `counit ∘ f = 0`, then `counit ∘ (toConv f ^ j) = 0` for all `j ≥ 1`. -/
theorem counit_comp_convPow_eq_zero {f : H →ₗ[k] H}
    (hf : (Coalgebra.counit (R := k) (A := H)).comp f = 0) :
    ∀ {j : ℕ}, 1 ≤ j → (Coalgebra.counit (R := k) (A := H)).comp (toConv f ^ j).ofConv = 0
  | 0, hj => absurd hj (by omega)
  | 1, _ => by simpa using hf
  | j + 2, _ => by
    have hpost :
        ((Bialgebra.counitAlgHom k H).convPostcomp (toConv f ^ (j + 2))).ofConv =
        ((Coalgebra.counit (R := k) (A := H)).comp (toConv f ^ (j + 2)).ofConv) := rfl
    rw [← hpost, map_pow]
    have h1 : (Bialgebra.counitAlgHom k H).convPostcomp (toConv f) = 0 := by
      apply WithConv.ext
      exact hf
    rw [h1, zero_pow (Nat.succ_ne_zero _)]
    rfl

@[simp]
theorem counit_comp_augProjPow_eq_zero {j : ℕ} (hj : 1 ≤ j) :
    (Coalgebra.counit (R := k) (A := H)).comp (augProjPow k H j) = 0 :=
  counit_comp_convPow_eq_zero counit_comp_augProjEnd hj

end ConvolutionPowers

/-! ### Section 3: Power-series functional calculus on `WithConv (H →ₗ[k] H)` -/

section PowerSeriesCalculus

variable {k H : Type*} [CommRing k] [Ring H] [Bialgebra k H]

/-- Finite truncation of the convolution power series `∑_{j < N} coeff j P • f^{* j}`. -/
def convEvalTrunc (P : PowerSeries k) (f : H →ₗ[k] H) (N : ℕ) : WithConv (H →ₗ[k] H) :=
  ∑ j ∈ Finset.range N, PowerSeries.coeff j P • (toConv f ^ j)

theorem convEvalTrunc_apply (P : PowerSeries k) (f : H →ₗ[k] H) (N : ℕ) (x : H) :
    (convEvalTrunc P f N).ofConv x =
      ∑ j ∈ Finset.range N, PowerSeries.coeff j P • (toConv f ^ j).ofConv x := by
  simp only [convEvalTrunc, WithConv.ofConv_sum, WithConv.ofConv_smul, LinearMap.sum_apply,
    LinearMap.smul_apply]

/-- Truncations stabilize once `N > n` for `x ∈ F.fil n`. -/
theorem convEvalTrunc_eq_of_lt (F : ConnectedFiltration k H) (P : PowerSeries k)
    {f : H →ₗ[k] H} (hf : f 1 = 0) {n N₁ N₂ : ℕ} (h1 : n < N₁) (h2 : n < N₂)
    {x : H} (hx : x ∈ F.fil n) :
    (convEvalTrunc P f N₁).ofConv x = (convEvalTrunc P f N₂).ofConv x := by
  suffices hle : ∀ N, n < N →
      (convEvalTrunc P f N).ofConv x = (convEvalTrunc P f (n + 1)).ofConv x by
    rw [hle N₁ h1, hle N₂ h2]
  intro N hN
  rw [convEvalTrunc_apply, convEvalTrunc_apply]
  symm
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun j hj hnot => ?_
  have hgt : n < j := by
    rw [Finset.mem_range] at hnot
    omega
  rw [convPow_eq_zero_of_mem_fil F hf hgt hx, smul_zero]

/-- Pointwise evaluation `∑_{j ≥ 0} coeff j P • f^{* j}` of a formal power series `P : k⟦X⟧`
at any convolution-nilpotent map `f : H →ₗ[k] H` (`f 1 = 0`) on a connected-filtered bialgebra. -/
def convEval (F : ConnectedFiltration k H) (P : PowerSeries k)
    (f : H →ₗ[k] H) (hf : f 1 = 0) : H →ₗ[k] H where
  toFun x := (convEvalTrunc P f ((F.exists_mem x).choose + 1)).ofConv x
  map_add' x y := by
    set nx := (F.exists_mem x).choose
    set ny := (F.exists_mem y).choose
    set nxy := (F.exists_mem (x + y)).choose
    set N := max (max nx ny) nxy + 1
    have hnx : x ∈ F.fil nx := (F.exists_mem x).choose_spec
    have hny : y ∈ F.fil ny := (F.exists_mem y).choose_spec
    have hnxy : x + y ∈ F.fil nxy := (F.exists_mem (x + y)).choose_spec
    rw [convEvalTrunc_eq_of_lt F P hf (N₂ := N) (Nat.lt_succ_self nxy) (by omega) hnxy,
      convEvalTrunc_eq_of_lt F P hf (N₂ := N) (Nat.lt_succ_self nx) (by omega) hnx,
      convEvalTrunc_eq_of_lt F P hf (N₂ := N) (Nat.lt_succ_self ny) (by omega) hny,
      map_add]
  map_smul' r x := by
    set nx := (F.exists_mem x).choose
    set nrx := (F.exists_mem (r • x)).choose
    set N := max nx nrx + 1
    have hnx : x ∈ F.fil nx := (F.exists_mem x).choose_spec
    have hnrx : r • x ∈ F.fil nrx := (F.exists_mem (r • x)).choose_spec
    rw [RingHom.id_apply,
      convEvalTrunc_eq_of_lt F P hf (N₂ := N) (Nat.lt_succ_self nrx) (by omega) hnrx,
      convEvalTrunc_eq_of_lt F P hf (N₂ := N) (Nat.lt_succ_self nx) (by omega) hnx,
      map_smul]

/-- Explicit finite-sum formula for `convEval` on `F.fil n` for any cutoff `N > n`. -/
theorem convEval_apply_of_mem_fil (F : ConnectedFiltration k H) (P : PowerSeries k)
    {f : H →ₗ[k] H} (hf : f 1 = 0) {n N : ℕ} (hN : n < N) {x : H} (hx : x ∈ F.fil n) :
    convEval F P f hf x =
      ∑ j ∈ Finset.range N, PowerSeries.coeff j P • (toConv f ^ j).ofConv x := by
  change (convEvalTrunc P f ((F.exists_mem x).choose + 1)).ofConv x = _
  set m := (F.exists_mem x).choose
  set M := max (max m n) N + 1
  have hm : x ∈ F.fil m := (F.exists_mem x).choose_spec
  rw [convEvalTrunc_eq_of_lt F P hf (N₂ := M) (Nat.lt_succ_self m) (by omega) hm,
    convEvalTrunc_eq_of_lt F P hf (N₁ := M) (N₂ := N) (by omega) hN hx, convEvalTrunc_apply]

theorem convEval_eq_convEvalTrunc_of_mem_fil (F : ConnectedFiltration k H) (P : PowerSeries k)
    {f : H →ₗ[k] H} (hf : f 1 = 0) {n N : ℕ} (hN : n < N) {x : H} (hx : x ∈ F.fil n) :
    convEval F P f hf x = (convEvalTrunc P f N).ofConv x := by
  rw [convEval_apply_of_mem_fil F P hf hN hx, convEvalTrunc_apply]

/-- `convEval` is independent of the choice of connected filtration. -/
theorem convEval_eq_of_connectedFiltration (F₁ F₂ : ConnectedFiltration k H) (P : PowerSeries k)
    {f : H →ₗ[k] H} (hf : f 1 = 0) :
    convEval F₁ P f hf = convEval F₂ P f hf := by
  ext x
  obtain ⟨n₁, hx₁⟩ := F₁.exists_mem x
  obtain ⟨n₂, hx₂⟩ := F₂.exists_mem x
  set N := max n₁ n₂ + 1
  rw [convEval_apply_of_mem_fil F₁ P hf (N := N) (by omega) hx₁,
    convEval_apply_of_mem_fil F₂ P hf (N := N) (by omega) hx₂]

@[simp]
theorem convEval_apply_one (F : ConnectedFiltration k H) (P : PowerSeries k)
    {f : H →ₗ[k] H} (hf : f 1 = 0) :
    convEval F P f hf 1 = algebraMap k H (PowerSeries.constantCoeff P) := by
  have h1 : (1 : H) ∈ F.fil 0 := by
    rw [F.fil_zero]
    exact ⟨1, by simp⟩
  rw [convEval_apply_of_mem_fil F P hf Nat.zero_lt_one h1]
  simp [Algebra.algebraMap_eq_smul_one]

theorem convEval_apply_one_eq_zero (F : ConnectedFiltration k H) {P : PowerSeries k}
    (hP : PowerSeries.constantCoeff P = 0) {f : H →ₗ[k] H} (hf : f 1 = 0) :
    convEval F P f hf 1 = 0 := by
  rw [convEval_apply_one, hP, map_zero]

@[simp]
theorem convEval_one (F : ConnectedFiltration k H) {f : H →ₗ[k] H} (hf : f 1 = 0) :
    toConv (convEval F 1 f hf) = 1 := by
  apply WithConv.ext
  ext x
  obtain ⟨n, hx⟩ := F.exists_mem x
  rw [convEval_apply_of_mem_fil F 1 hf (Nat.lt_succ_self n) hx]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    simp [PowerSeries.coeff_one, hj]
  · intro h0
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h0

@[simp]
theorem convEval_X (F : ConnectedFiltration k H) {f : H →ₗ[k] H} (hf : f 1 = 0) :
    convEval F PowerSeries.X f hf = f := by
  ext x
  obtain ⟨n, hx⟩ := F.exists_mem x
  rw [convEval_apply_of_mem_fil F PowerSeries.X hf (by omega : n < n + 2) hx]
  rw [Finset.sum_eq_single 1]
  · simp
  · intro j _ hj
    simp [PowerSeries.coeff_X, hj]
  · intro h1
    exact absurd (Finset.mem_range.mpr (by omega)) h1

theorem convEval_mul (F : ConnectedFiltration k H) (P Q : PowerSeries k)
    {f : H →ₗ[k] H} (hf : f 1 = 0) :
    toConv (convEval F (P * Q) f hf) =
      toConv (convEval F P f hf) * toConv (convEval F Q f hf) := by
  apply WithConv.ext
  ext x
  obtain ⟨n, hx⟩ := F.exists_mem x
  have hconv :
      (toConv (convEval F P f hf) * toConv (convEval F Q f hf)) x =
      (convEvalTrunc P f (n + 1) * convEvalTrunc Q f (n + 1)) x :=
    convMul_congr_of_mem_fil F n
      (fun a ha => convEval_eq_convEvalTrunc_of_mem_fil F P hf (Nat.lt_succ_self n) ha)
      (fun b hb => convEval_eq_convEvalTrunc_of_mem_fil F Q hf (Nat.lt_succ_self n) hb)
      hx
  change convEval F (P * Q) f hf x =
    (toConv (convEval F P f hf) * toConv (convEval F Q f hf)) x
  rw [hconv, convEval_apply_of_mem_fil F (P * Q) hf (Nat.lt_succ_self n) hx]
  have hprod :
      (convEvalTrunc P f (n + 1) * convEvalTrunc Q f (n + 1)) x =
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        (PowerSeries.coeff i P * PowerSeries.coeff j Q) • (toConv f ^ (i + j)).ofConv x := by
    simp only [convEvalTrunc, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
      ← pow_add, WithConv.ofConv_sum, WithConv.ofConv_smul, LinearMap.sum_apply,
      LinearMap.smul_apply]
    simp_rw [Finset.smul_sum, smul_smul, mul_comm (PowerSeries.coeff _ Q)]
    exact Finset.sum_comm
  rw [hprod]
  have hlhs :
      ∑ m ∈ Finset.range (n + 1), PowerSeries.coeff m (P * Q) • (toConv f ^ m).ofConv x =
      ∑ m ∈ Finset.range (n + 1), ∑ p ∈ Finset.antidiagonal m,
        (PowerSeries.coeff p.1 P * PowerSeries.coeff p.2 Q) •
          (toConv f ^ (p.1 + p.2)).ofConv x := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [PowerSeries.coeff_mul, Finset.sum_smul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.mem_antidiagonal.mp hp]
  rw [hlhs, ← Finset.sum_product']
  let S := Finset.range (n + 1) ×ˢ Finset.range (n + 1)
  have hfiber :
      ∑ m ∈ Finset.range (n + 1), ∑ p ∈ Finset.antidiagonal m,
        (PowerSeries.coeff p.1 P * PowerSeries.coeff p.2 Q) •
          (toConv f ^ (p.1 + p.2)).ofConv x =
      ∑ p ∈ S.filter (fun p => p.1 + p.2 < n + 1),
        (PowerSeries.coeff p.1 P * PowerSeries.coeff p.2 Q) •
          (toConv f ^ (p.1 + p.2)).ofConv x := by
    rw [Finset.sum_sigma']
    symm
    refine Finset.sum_nbij (fun p => ⟨p.1 + p.2, p⟩) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, S] at hp
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal]
      exact ⟨hp.2, trivial⟩
    · intro p₁ _ p₂ _ heq
      exact congr_arg Sigma.snd heq
    · rintro ⟨m, p⟩ hmp
      rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at hmp
      dsimp at hmp
      refine ⟨p, ?_, ?_⟩
      · rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
          Finset.mem_range]
        exact ⟨⟨by omega, by omega⟩, by omega⟩
      · cases hmp.2
        rfl
    · intro _ _
      rfl
  rw [hfiber]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot => ?_
  simp only [Finset.mem_filter, not_and, not_lt] at hnot
  have hgt : n < p.1 + p.2 := by have := hnot hp; omega
  rw [convPow_eq_zero_of_mem_fil F hf hgt hx, smul_zero]

/-- Evaluating formal power series at a convolution-nilpotent endomorphism `f` (`f 1 = 0`) is a
`k`-algebra homomorphism `k⟦X⟧ →ₐ[k] WithConv (H →ₗ[k] H)`. -/
def convEvalAlgHom (F : ConnectedFiltration k H) (f : H →ₗ[k] H) (hf : f 1 = 0) :
    PowerSeries k →ₐ[k] WithConv (H →ₗ[k] H) where
  toFun P := toConv (convEval F P f hf)
  map_one' := convEval_one F hf
  map_mul' P Q := convEval_mul F P Q hf
  map_zero' := by
    apply WithConv.ext
    ext x
    obtain ⟨n, hx⟩ := F.exists_mem x
    rw [convEval_apply_of_mem_fil F 0 hf (Nat.lt_succ_self n) hx]
    simp
  map_add' P Q := by
    apply WithConv.ext
    ext x
    obtain ⟨n, hx⟩ := F.exists_mem x
    change convEval F (P + Q) f hf x = convEval F P f hf x + convEval F Q f hf x
    rw [convEval_apply_of_mem_fil F (P + Q) hf (Nat.lt_succ_self n) hx,
      convEval_apply_of_mem_fil F P hf (Nat.lt_succ_self n) hx,
      convEval_apply_of_mem_fil F Q hf (Nat.lt_succ_self n) hx,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_add, add_smul]
  commutes' r := by
    apply WithConv.ext
    ext x
    obtain ⟨n, hx⟩ := F.exists_mem x
    change convEval F (PowerSeries.C r) f hf x =
      r • algebraMap k H (Coalgebra.counit (R := k) x)
    rw [convEval_apply_of_mem_fil F (PowerSeries.C r) hf (Nat.lt_succ_self n) hx]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj
      simp [PowerSeries.coeff_C, hj]
    · intro h0
      exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h0

@[simp]
theorem convEvalAlgHom_apply (F : ConnectedFiltration k H) (f : H →ₗ[k] H) (hf : f 1 = 0)
    (P : PowerSeries k) :
    (convEvalAlgHom F f hf P).ofConv = convEval F P f hf :=
  rfl

theorem convEval_pow (F : ConnectedFiltration k H) (P : PowerSeries k) (m : ℕ)
    {f : H →ₗ[k] H} (hf : f 1 = 0) :
    toConv (convEval F (P ^ m) f hf) = toConv (convEval F P f hf) ^ m :=
  map_pow (convEvalAlgHom F f hf) P m

/-- If `constantCoeff Q = 0`, then `coeff m (Q ^ d) = 0` for all `d > m`. -/
private theorem powerSeries_coeff_pow_eq_zero_of_lt {Q : PowerSeries k}
    (hQ : PowerSeries.constantCoeff Q = 0) :
    ∀ {m d : ℕ}, m < d → PowerSeries.coeff m (Q ^ d) = 0
  | m, 0, h => absurd h (Nat.not_lt_zero _)
  | m, d + 1, h => by
    rw [pow_succ, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hsum : p.1 + p.2 = m := Finset.mem_antidiagonal.mp hp
    by_cases hp2 : p.2 = 0
    · rw [hp2, PowerSeries.coeff_zero_eq_constantCoeff_apply, hQ, mul_zero]
    · have hlt : p.1 < d := by omega
      rw [powerSeries_coeff_pow_eq_zero_of_lt hQ hlt, zero_mul]

/-- Formal substitution compatibility: for `constantCoeff Q = 0`, evaluating `P.subst Q` at `f`
equals evaluating `P` at `convEval F Q f hf`. -/
theorem convEval_subst (F : ConnectedFiltration k H) (P Q : PowerSeries k)
    (hQ : PowerSeries.constantCoeff Q = 0) {f : H →ₗ[k] H} (hf : f 1 = 0) :
    convEval F (P.subst Q) f hf =
      convEval F P (convEval F Q f hf) (convEval_apply_one_eq_zero F hQ hf) := by
  ext x
  obtain ⟨n, hx⟩ := F.exists_mem x
  have hg : convEval F Q f hf 1 = 0 := convEval_apply_one_eq_zero F hQ hf
  have hsubst : PowerSeries.HasSubst Q := PowerSeries.HasSubst.of_constantCoeff_zero' hQ
  rw [convEval_apply_of_mem_fil F (P.subst Q) hf (Nat.lt_succ_self n) hx,
    convEval_apply_of_mem_fil F P hg (Nat.lt_succ_self n) hx]
  have hterm : ∀ d ∈ Finset.range (n + 1),
      (toConv (convEval F Q f hf) ^ d).ofConv x =
      ∑ m ∈ Finset.range (n + 1), PowerSeries.coeff m (Q ^ d) • (toConv f ^ m).ofConv x := by
    intro d _
    rw [← convEval_pow F Q d hf, WithConv.ofConv_toConv]
    exact convEval_apply_of_mem_fil F (Q ^ d) hf (Nat.lt_succ_self n) hx
  calc
    ∑ m ∈ Finset.range (n + 1), PowerSeries.coeff m (P.subst Q) • (toConv f ^ m).ofConv x
        = ∑ m ∈ Finset.range (n + 1),
            (∑ d ∈ Finset.range (n + 1), PowerSeries.coeff d P * PowerSeries.coeff m (Q ^ d)) •
              (toConv f ^ m).ofConv x := by
          refine Finset.sum_congr rfl fun m hm => ?_
          congr 1
          rw [PowerSeries.coeff_subst' hsubst]
          rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1))]
          · refine Finset.sum_congr rfl fun d _ => smul_eq_mul ..
          · intro d hd
            simp only [Function.mem_support, smul_eq_mul, ne_eq] at hd
            rw [Finset.mem_coe, Finset.mem_range]
            by_contra hge
            push Not at hge
            have hm' : m < n + 1 := Finset.mem_range.mp hm
            exact hd (by rw [powerSeries_coeff_pow_eq_zero_of_lt hQ (by omega), mul_zero])
    _ = ∑ m ∈ Finset.range (n + 1), ∑ d ∈ Finset.range (n + 1),
          (PowerSeries.coeff d P * PowerSeries.coeff m (Q ^ d)) • (toConv f ^ m).ofConv x := by
          refine Finset.sum_congr rfl fun m _ => Finset.sum_smul ..
    _ = ∑ d ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n + 1),
          PowerSeries.coeff d P • (PowerSeries.coeff m (Q ^ d) • (toConv f ^ m).ofConv x) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun m _ => mul_smul ..
    _ = ∑ d ∈ Finset.range (n + 1),
          PowerSeries.coeff d P • (toConv (convEval F Q f hf) ^ d).ofConv x := by
          refine Finset.sum_congr rfl fun d hd => ?_
          rw [← Finset.smul_sum, ← hterm d hd]

end PowerSeriesCalculus

end ExoticS4.ConilpotentAdamsTor
