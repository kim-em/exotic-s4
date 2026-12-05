/-
The dot grading of the arc category: quantum degrees are additive under composition
(paper F, l.1196-1197, 1229-1231, 1278-1281).
-/
module

public import ExoticS4.Lib.Gl2.Basis

/-!
# The dot grading

`P.dotDeg k n` is the span of the monomials `T^j X_{p₁} ⋯ X_{p_r}` with `r + 2 j = n` in the dot
algebra, and `P.gradedHom k π n = λ_π · dotDeg n`. A morphism in `gradedHom π n` has quantum
degree `|O| - c(π) + 2 n`: an undotted cup has degree `-c`, each dot adds `2`, `T` has degree `4`
(F l.1197, 1229-1231).

`mul_mul_theta_mem_gradedHom` shows that composition maps
`gradedHom ρ n × gradedHom τ n'` to `gradedHom (τ * ρ) (n + n' + compWeight ρ τ)`, where
`compWeight ρ τ = ∑_K (g(K) + n_{τρ}(K) - 1)` is the dot degree of the composition weight, and
`two_mul_compWeight` computes `2 compWeight ρ τ + c(ρ) + c(τ) = |O| + c(τρ)`. Together these say
that the quantum degree is additive under composition.
-/

@[expose] public section

namespace ExoticS4.Gl2

open Equiv

variable {O : Type*} [Fintype O] {R : Type*} [CommRing R] [Invertible (2 : R)]
  (k : Type*) [CommRing k] [Algebra k R]

namespace Pigments

variable (P : Pigments R)

/-- The part of the dot algebra of dot degree `n`: the span of the monomials
`T^j X_{p₁} ⋯ X_{p_r}` with `r + 2 j = n`. -/
def dotDeg (n : ℕ) : Submodule k (ColFun O R) :=
  Submodule.span k {f | ∃ (l : List O) (j : ℕ), l.length + 2 * j = n ∧
    f = P.tee ^ j * (l.map P.dot).prod}

variable {k}

theorem monomial_mem_dotDeg (l : List O) (j : ℕ) :
    P.tee ^ j * (l.map P.dot).prod ∈ P.dotDeg k (l.length + 2 * j) :=
  Submodule.subset_span ⟨l, j, rfl, rfl⟩

theorem one_mem_dotDeg : (1 : ColFun O R) ∈ P.dotDeg k 0 := by
  simpa using P.monomial_mem_dotDeg (k := k) ([] : List O) 0

theorem dot_mem_dotDeg (p : O) : P.dot p ∈ P.dotDeg k 1 := by
  simpa using P.monomial_mem_dotDeg (k := k) [p] 0

theorem tee_mem_dotDeg : (P.tee : ColFun O R) ∈ P.dotDeg k 2 := by
  simpa using P.monomial_mem_dotDeg (k := k) ([] : List O) 1

theorem mul_mem_dotDeg {f g : ColFun O R} {n n' : ℕ} (hf : f ∈ P.dotDeg k n)
    (hg : g ∈ P.dotDeg k n') : f * g ∈ P.dotDeg k (n + n') := by
  have h := Submodule.mul_mem_mul hf hg
  rw [dotDeg, dotDeg, Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨l, j, rfl, rfl⟩, _, ⟨l', j', rfl, rfl⟩, rfl⟩
  refine ⟨l ++ l', j + j', by rw [List.length_append]; ring, ?_⟩
  rw [List.map_append, List.prod_append, pow_add]
  ring

theorem two_mem_dotDeg : (2 : ColFun O R) ∈ P.dotDeg k 0 := by
  have := Submodule.smul_mem _ (2 : k) (P.one_mem_dotDeg (k := k) (O := O))
  rwa [ofNat_smul_eq_nsmul, nsmul_eq_mul, mul_one] at this

theorem pow_mem_dotDeg {f : ColFun O R} {n : ℕ} (hf : f ∈ P.dotDeg k n) (e : ℕ) :
    f ^ e ∈ P.dotDeg k (e * n) := by
  induction e with
  | zero => simpa using P.one_mem_dotDeg
  | succ e ih =>
    rw [pow_succ, Nat.succ_mul]
    exact P.mul_mem_dotDeg ih hf

theorem prod_mem_dotDeg {ι : Type*} (s : Finset ι) (f : ι → ColFun O R) (n : ι → ℕ)
    (h : ∀ i ∈ s, f i ∈ P.dotDeg k (n i)) : ∏ i ∈ s, f i ∈ P.dotDeg k (∑ i ∈ s, n i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using P.one_mem_dotDeg
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact P.mul_mem_dotDeg (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

variable (k) in
/-- The morphisms `λ_π · dotDeg n`, of quantum degree `|O| - c(π) + 2 n`. -/
noncomputable def gradedHom (π : Perm O) (n : ℕ) : Submodule k (ColFun O R) :=
  (P.dotDeg k n).map (LinearMap.mulLeft k (P.lam π))

theorem mem_gradedHom {π : Perm O} {n : ℕ} {f : ColFun O R} :
    f ∈ P.gradedHom k π n ↔ ∃ a ∈ P.dotDeg k n, P.lam π * a = f := by
  rw [gradedHom, Submodule.mem_map]
  rfl

theorem dotted_mem_gradedHom (π : Perm O) (S : Finset (Quotient (Perm.SameCycle.setoid π))) :
    P.dotted π S ∈ P.gradedHom k π S.card := by
  refine P.mem_gradedHom.2 ⟨_, ?_, rfl⟩
  have := P.prod_mem_dotDeg (k := k) S (fun C => P.dot C.out) (fun _ => 1)
    fun C _ => P.dot_mem_dotDeg _
  rwa [Finset.sum_const, smul_eq_mul, mul_one] at this

end Pigments

/-! ### The degree of the composition weight -/

section CompWeight

variable {k} (P : Pigments R) (ρ τ : Perm O)

open Classical in
/-- The dot degree of the composition weight: `∑_K (g(K) + n_{τρ}(K) - 1)` over the orbits `K`
of `⟨ρ, τ⟩`. -/
noncomputable def compWeight : ℕ :=
  ∑ K : PairOrbit ρ τ, (orbitGenus ρ τ K + (cyclesIn ρ τ K (mul_mem_closure ρ τ) - 1))

open Classical in
theorem sum_nonroot :
    (∑ C : Quotient (Perm.SameCycle.setoid (τ * ρ)),
      if C = rootCycle ρ τ (cycleOrbit ρ τ (mul_mem_closure ρ τ) C) then 0 else 1) =
      ∑ K : PairOrbit ρ τ, (cyclesIn ρ τ K (mul_mem_closure ρ τ) - 1) := by
  have h := prod_nonroot_eq_prod_orbits ρ τ (fun _ => (2 : ℕ))
  rw [Finset.prod_pow_eq_pow_sum, Finset.prod_congr rfl (g := fun C =>
    2 ^ (if C = rootCycle ρ τ (cycleOrbit ρ τ (mul_mem_closure ρ τ) C) then 0 else 1))
    (fun C _ => by split_ifs <;> simp), Finset.prod_pow_eq_pow_sum] at h
  exact Nat.pow_right_injective le_rfl h

theorem weight_mem_dotDeg : weight P ρ τ ∈ P.dotDeg k (compWeight ρ τ) := by
  classical
  rw [weight, compWeight, Finset.sum_add_distrib, ← sum_nonroot]
  refine P.mul_mem_dotDeg (P.prod_mem_dotDeg _ _ _ fun K _ => ?_)
    (P.prod_mem_dotDeg _ _ _ fun C _ => ?_)
  · have := P.pow_mem_dotDeg (k := k)
      (P.mul_mem_dotDeg P.two_mem_dotDeg (P.dot_mem_dotDeg K.out)) (orbitGenus ρ τ K)
    simpa using this
  · split_ifs
    · exact P.one_mem_dotDeg
    · exact add_mem (P.dot_mem_dotDeg _) (P.dot_mem_dotDeg _)

/-- **Composition is graded.** -/
theorem Pigments.mul_mul_theta_mem_gradedHom {n n' : ℕ} {f g : ColFun O R}
    (hf : f ∈ P.gradedHom k ρ n) (hg : g ∈ P.gradedHom k τ n') :
    f * g * P.theta ∈ P.gradedHom k (τ * ρ) (n + n' + compWeight ρ τ) := by
  obtain ⟨a, ha, rfl⟩ := P.mem_gradedHom.1 hf
  obtain ⟨b, hb, rfl⟩ := P.mem_gradedHom.1 hg
  refine P.mem_gradedHom.2 ⟨a * b * weight P ρ τ,
    P.mul_mem_dotDeg (P.mul_mem_dotDeg ha hb) (weight_mem_dotDeg P ρ τ), ?_⟩
  rw [mul_comm (a * b), ← mul_assoc, ← lam_mul_lam_mul_theta]
  ring

open Classical in
theorem sum_cyclesIn {g : Perm O} (hg : g ∈ Subgroup.closure {ρ, τ}) :
    ∑ K : PairOrbit ρ τ, cyclesIn ρ τ K hg =
      Fintype.card (Quotient (Perm.SameCycle.setoid g)) := by
  have h := prod_cycles_eq_prod_orbits ρ τ hg (fun _ => (2 : ℕ))
  rw [Finset.prod_pow_eq_pow_sum, Finset.prod_const, Finset.card_univ] at h
  exact (Nat.pow_right_injective le_rfl h).symm

open Classical in
theorem sum_card_orbit :
    ∑ K : PairOrbit ρ τ, Nat.card {p // pairOrbit ρ τ p = K} = Fintype.card O := by
  have h := prod_points_eq_prod_orbits ρ τ (fun _ => (2 : ℕ))
  rw [Finset.prod_pow_eq_pow_sum, Finset.prod_const, Finset.card_univ] at h
  exact (Nat.pow_right_injective le_rfl h).symm

open Classical in
/-- **The degree count.** `2 compWeight ρ τ + c(ρ) + c(τ) = |O| + c(τρ)`: the Euler
characteristic of the composition cobordism. -/
theorem two_mul_compWeight :
    2 * compWeight ρ τ + Fintype.card (Quotient (Perm.SameCycle.setoid ρ)) +
        Fintype.card (Quotient (Perm.SameCycle.setoid τ)) =
      Fintype.card O + Fintype.card (Quotient (Perm.SameCycle.setoid (τ * ρ))) := by
  rw [← sum_cyclesIn ρ τ (left_mem_closure ρ τ), ← sum_cyclesIn ρ τ (right_mem_closure ρ τ),
    ← sum_cyclesIn ρ τ (mul_mem_closure ρ τ), ← sum_card_orbit ρ τ, compWeight, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun K _ => ?_
  have h1 := orbitGenus_spec ρ τ K
  have h2 := cyclesIn_mul_pos ρ τ K
  omega

end CompWeight

/-! ### Graded morphisms in terms of the dotted generators -/

namespace Pigments

variable {k} (P : Pigments R) (π : Perm O)

variable (k) in
/-- The span of the generators `T^j b_S` with `|S| + 2 j = n`. -/
noncomputable def dottedSpanDeg (n : ℕ) : Submodule k (ColFun O R) :=
  Submodule.span k {f | ∃ (j : ℕ) (S : Finset (Quotient (Perm.SameCycle.setoid π))),
    S.card + 2 * j = n ∧ f = P.tee ^ j * P.dotted π S}

theorem dottedSpanDeg_le_homSub (n : ℕ) : P.dottedSpanDeg k π n ≤ P.homSub k π := by
  rw [dottedSpanDeg, Submodule.span_le, P.homSub_eq_span]
  rintro _ ⟨j, S, -, rfl⟩
  exact Submodule.subset_span ⟨(j, S), rfl⟩

theorem tee_mul_mem_dottedSpanDeg {n : ℕ} {x : ColFun O R} (hx : x ∈ P.dottedSpanDeg k π n) :
    P.tee * x ∈ P.dottedSpanDeg k π (n + 2) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, S, rfl, rfl⟩ := hx
    exact Submodule.subset_span ⟨j + 1, S, by ring, by rw [pow_succ]; ring⟩
  | zero => rw [mul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul r x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hx

theorem dot_mul_mem_dottedSpanDeg (p : O) {n : ℕ} {x : ColFun O R}
    (hx : x ∈ P.dottedSpanDeg k π n) : P.dot p * x ∈ P.dottedSpanDeg k π (n + 1) := by
  classical
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, S, rfl, rfl⟩ := hx
    rw [mul_left_comm, P.dot_mul_dotted]
    split_ifs with h
    · refine Submodule.subset_span ⟨j + 1, S.erase (Quotient.mk _ p), ?_, by rw [pow_succ]; ring⟩
      have := Finset.card_pos.2 ⟨_, h⟩
      rw [Finset.card_erase_of_mem h]
      omega
    · exact Submodule.subset_span ⟨j, insert (Quotient.mk _ p) S,
        by rw [Finset.card_insert_of_notMem h]; ring, rfl⟩
  | zero => rw [mul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul r x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hx

theorem monomial_mul_mem_dottedSpanDeg (l : List O) (j : ℕ) {n : ℕ} {x : ColFun O R}
    (hx : x ∈ P.dottedSpanDeg k π n) :
    P.tee ^ j * (l.map P.dot).prod * x ∈ P.dottedSpanDeg k π (n + (l.length + 2 * j)) := by
  induction j with
  | zero =>
    induction l with
    | nil => simpa using hx
    | cons p l ih =>
      have := P.dot_mul_mem_dottedSpanDeg π p ih
      simp only [pow_zero, one_mul, List.map_cons, List.prod_cons, List.length_cons,
        Nat.mul_zero, Nat.add_zero] at this ⊢
      rw [mul_assoc]
      exact this
  | succ j ih =>
    have := P.tee_mul_mem_dottedSpanDeg π ih
    rw [pow_succ]
    convert this using 1
    ring

/-- Graded morphisms are spanned by the generators `T^j b_S` of the same degree. -/
theorem gradedHom_le_dottedSpanDeg (n : ℕ) : P.gradedHom k π n ≤ P.dottedSpanDeg k π n := by
  intro f hf
  obtain ⟨a, ha, rfl⟩ := P.mem_gradedHom.1 hf
  clear hf
  have h0 : P.lam π ∈ P.dottedSpanDeg k π 0 :=
    Submodule.subset_span ⟨0, ∅, rfl, by simp [dotted]⟩
  rw [mul_comm]
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨l, j, rfl, rfl⟩ := ha
    simpa using P.monomial_mul_mem_dottedSpanDeg π l j h0
  | zero => rw [zero_mul]; exact zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul r x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hx

end Pigments

end ExoticS4.Gl2
