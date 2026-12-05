/-
Saddles in the colouring model of the arc category (paper F, Lemma 2.2, l.1201-1247): the
composition `f g Θ` is the composite of the saddle cobordisms of Khovanov's arc algebra.
-/
module

public import ExoticS4.Lib.Gl2.Arc

/-!
# Saddles

Circles are the cycles of a permutation `ρ` of a finite set, and the state space of the circles
is `λ_ρ 𝔸` (`Pigments.homSub`). The saddle joining the circles through two points `p ≠ q` is
multiplication by `λ_t Θ`, `t = swap p q`: it maps `λ_ρ 𝔸` to `λ_{tρ} 𝔸`, and

* if `p` and `q` lie on different circles, `tρ` has these two circles merged and
  `λ_ρ a ↦ λ_{tρ} a` (`Pigments.lam_mul_lam_swap_mul_theta_of_not_sameCycle`): the multiplication
  of `A = k[T][X]/(X² - T)`, since the dots of the two circles become equal;
* if `p` and `q` lie on one circle, `tρ` has this circle split in two and
  `λ_ρ a ↦ λ_{tρ} a (X_p + X_q)` (`Pigments.lam_mul_lam_swap_mul_theta_of_sameCycle`): the
  comultiplication `Δ(a) = a (X ⊗ 1 + 1 ⊗ X)` of `A`.

These are the two saddle maps of Khovanov's arc algebra over `k[T]` (F l.1196-1200, 1213-1219).

Khovanov's composition `Hom(z_a, z_b) ⊗ Hom(z_b, z_c) → Hom(z_a, z_c)` is the composite of the
saddles along the arcs of `b`. In this model the tensor `f ⊗ g` is the function `extProd f g` on
the colourings of two copies `O ⊕ O` of the points, and the saddle along the arc at `x` joins
`inl x` and `inr x`. `saddles_extProd` proves that the composite of all these saddles, in any
order, is `f g Θ` on the diagonal colourings and `0` elsewhere: the composition of the category
`Arc`.

The circles after all the saddles are the cycles of `ω : inl x ↦ inr (ρ x)`, `inr x ↦ inl (τ x)`,
which correspond to the cycles of `τρ`; an `ω`-invariant colouring is `(σ, σ ∘ ρ⁻¹)` with `σ`
invariant under `τρ`. `saddles_extProd_apply` evaluates the composite of the saddles at these
colourings: it is `f g Θ` at `σ`.

Not formalized here: that `extProd` identifies `λ_ρ 𝔸 ⊗ λ_τ 𝔸` with the state space
`λ_{ρ ⊔ τ} 𝔸` of `Equiv.sumCongr ρ τ`, and that `σ ↦ (σ, σ ∘ ρ⁻¹)` identifies the state space
`λ_ω 𝔸` on `O ⊕ O` with `λ_{τρ} 𝔸` on `O`. Both are statements about which cycles of the
permutations correspond; the identities of functions do not depend on them.
-/

@[expose] public section

namespace ExoticS4.Gl2

open Equiv TauCeti

section Swap

variable {O : Type*} [DecidableEq O] {p q : O}

theorem swap_zpow_apply (i : ℤ) (x : O) :
    (swap p q ^ i) x = x ∨ (swap p q ^ i) x = swap p q x := by
  have h2 : swap p q ^ (2 : ℤ) = 1 := by rw [zpow_two, swap_mul_self]
  have h : swap p q ^ i = swap p q ^ (i % 2) := by
    conv_lhs => rw [← Int.emod_add_mul_ediv i 2, zpow_add, zpow_mul, h2, one_zpow, mul_one]
  rcases Int.emod_two_eq_zero_or_one i with h' | h' <;> rw [h, h']
  · exact Or.inl (by simp)
  · exact Or.inr (by simp)

theorem eq_or_eq_swap_of_sameCycle {x y : O} (h : (swap p q).SameCycle x y) :
    y = x ∨ y = swap p q x := by
  obtain ⟨i, rfl⟩ := h
  exact swap_zpow_apply i x

/-- The cycles of a transposition `swap p q` are the points other than `q`. -/
noncomputable def swapCycleEquiv (hpq : p ≠ q) :
    {x // x ≠ q} ≃ Quotient (Perm.SameCycle.setoid (swap p q)) :=
  Equiv.ofBijective (fun x => Quotient.mk _ x.val) <| by
    constructor
    · intro x y h
      rcases eq_or_eq_swap_of_sameCycle
        (Quotient.exact (s := Perm.SameCycle.setoid (swap p q)) h) with e | e
      · exact Subtype.ext e.symm
      · by_cases hx : x.val = p
        · exact absurd (e.trans (by rw [hx, swap_apply_left])) y.property
        · exact Subtype.ext (by rw [e, swap_apply_of_ne_of_ne hx x.property])
    · intro C
      induction C using Quotient.inductionOn with | _ x
      by_cases hx : x = q
      · exact ⟨⟨p, hpq⟩, Quotient.sound
          (show (swap p q).SameCycle p x from ⟨1, by rw [zpow_one, swap_apply_left, hx]⟩)⟩
      · exact ⟨⟨x, hx⟩, rfl⟩

theorem swap_mem_colourStabilizer {σ : O → Bool} :
    swap p q ∈ colourStabilizer σ ↔ σ p = σ q := by
  constructor
  · intro h
    have := h p
    rw [swap_apply_left] at this
    exact this.symm
  · intro h x
    rw [swap_apply_def]
    split_ifs with h1 h2
    · rw [h1, h]
    · rw [h2, h]
    · rfl

variable {R : Type*} [CommRing R] [Fintype O] (P : Pigments R)

/-- **The saddle function.** `λ_t Θ`, for a transposition `t = swap p q`, is the pigment of the
common colour of `p` and `q`, and zero on the colourings that separate `p` and `q`. -/
theorem Pigments.lam_swap_mul_theta_apply (hpq : p ≠ q) (σ : O → Bool) :
    P.lam (swap p q) σ * P.theta σ = if σ p = σ q then (P.r (σ p) : R) else 0 := by
  classical
  split_ifs with h
  · have hs : swap p q ∈ colourStabilizer σ := swap_mem_colourStabilizer.2 h
    have e1 : ∏ C : Quotient (Perm.SameCycle.setoid (swap p q)), (P.r (σ C.out))⁻¹ =
        ∏ x : {x // x ≠ q}, (P.r (σ x.val))⁻¹ :=
      (Fintype.prod_equiv (swapCycleEquiv hpq) _ _ fun x => by
        rw [eq_of_sameCycle hs (sameCycle_out _ x.val)]
        rfl).symm
    have e2 : ∏ x, P.r (σ x) = P.r (σ q) * ∏ x : {x // x ≠ q}, P.r (σ x.val) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q)]
      congr 1
      exact Finset.prod_subtype _ (by simp) _
    rw [P.lam_apply_of_mem hs, Pigments.theta, ← Units.coe_prod, ← Units.val_mul, e1, e2,
      Finset.prod_inv_distrib, mul_left_comm, inv_mul_cancel, mul_one, h]
  · rw [P.lam_apply_of_not_mem fun hs => h (swap_mem_colourStabilizer.1 hs), zero_mul]

end Swap

/-! ### Counting cycles in the orbits of `⟨ρ, swap p q⟩` -/

section Count

variable {O : Type*} [DecidableEq O] [Fintype O] (ρ τ : Perm O) {p q : O}

theorem cyclesIn_pos {g : Perm O} (hg : g ∈ Subgroup.closure {ρ, τ}) (K : PairOrbit ρ τ) :
    0 < cyclesIn ρ τ K hg := by
  obtain ⟨x, rfl⟩ := Quotient.exists_rep K
  have : Nonempty {C : Quotient (Perm.SameCycle.setoid g) //
      cycleOrbit ρ τ hg C = (Quotient.mk _ x : PairOrbit ρ τ)} := ⟨⟨Quotient.mk _ x, rfl⟩⟩
  exact Nat.card_pos

/-- In an orbit with a single cycle of `τ * ρ`, that cycle is the root cycle. -/
theorem eq_rootCycle_of_cyclesIn_eq_one {K : PairOrbit ρ τ}
    (h : cyclesIn ρ τ K (mul_mem_closure ρ τ) = 1)
    (C : Quotient (Perm.SameCycle.setoid (τ * ρ)))
    (hC : cycleOrbit ρ τ (mul_mem_closure ρ τ) C = K) : C = rootCycle ρ τ K := by
  have := Finite.card_le_one_iff_subsingleton.1 (le_of_eq h)
  exact congrArg Subtype.val (Subsingleton.elim
    (⟨C, hC⟩ : {C' // cycleOrbit ρ τ (mul_mem_closure ρ τ) C' = K})
    ⟨rootCycle ρ τ K, cycleOrbit_rootCycle ρ τ K⟩)

theorem cyclesIn_swap (hpq : p ≠ q) (K : PairOrbit ρ (swap p q)) :
    cyclesIn ρ (swap p q) K (right_mem_closure ρ (swap p q)) =
      Nat.card {x // x ≠ q ∧ pairOrbit ρ (swap p q) x = K} := by
  rw [cyclesIn]
  exact Nat.card_congr <|
    (((swapCycleEquiv hpq).subtypeEquiv (p := fun x => pairOrbit ρ (swap p q) x.val = K)
      (q := fun C => cycleOrbit ρ (swap p q) (right_mem_closure ρ (swap p q)) C = K)
      fun x => Iff.rfl).symm).trans
      (Equiv.subtypeSubtypeEquivSubtypeInter (fun x => x ≠ q)
        fun x => pairOrbit ρ (swap p q) x = K)

theorem cyclesIn_swap_of_ne (hpq : p ≠ q) {K : PairOrbit ρ (swap p q)}
    (hq : pairOrbit ρ (swap p q) q ≠ K) :
    cyclesIn ρ (swap p q) K (right_mem_closure ρ (swap p q)) =
      Nat.card {x // pairOrbit ρ (swap p q) x = K} := by
  rw [cyclesIn_swap ρ hpq]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun x =>
    ⟨fun h => h.2, fun h => ⟨fun e => hq (e ▸ h), h⟩⟩)

theorem cyclesIn_swap_of_eq (hpq : p ≠ q) {K : PairOrbit ρ (swap p q)}
    (hq : pairOrbit ρ (swap p q) q = K) :
    cyclesIn ρ (swap p q) K (right_mem_closure ρ (swap p q)) + 1 =
      Nat.card {x // pairOrbit ρ (swap p q) x = K} := by
  classical
  rw [cyclesIn_swap ρ hpq, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Fintype.card_subtype]
  have : (Finset.univ.filter fun x => x ≠ q ∧ pairOrbit ρ (swap p q) x = K) =
      (Finset.univ.filter fun x => pairOrbit ρ (swap p q) x = K).erase q := by
    ext x
    simp
  rw [this]
  exact Finset.card_erase_add_one (by simp [hq])

/-- Away from the orbit of `q`: genus `0` and one cycle of `tρ`. -/
theorem swap_count_of_ne (hpq : p ≠ q) {K : PairOrbit ρ (swap p q)}
    (hq : pairOrbit ρ (swap p q) q ≠ K) :
    orbitGenus ρ (swap p q) K = 0 ∧
      cyclesIn ρ (swap p q) K (mul_mem_closure ρ (swap p q)) = 1 := by
  have h1 := orbitGenus_spec ρ (swap p q) K
  have h2 := cyclesIn_swap_of_ne ρ hpq hq
  have h3 := cyclesIn_pos ρ (swap p q) (left_mem_closure ρ (swap p q)) K
  have h4 := cyclesIn_pos ρ (swap p q) (mul_mem_closure ρ (swap p q)) K
  omega

/-- In the orbit of `q`: genus `0`, and three cycles of `ρ` and `tρ` together. -/
theorem swap_count_of_eq (hpq : p ≠ q) {K : PairOrbit ρ (swap p q)}
    (hq : pairOrbit ρ (swap p q) q = K) :
    orbitGenus ρ (swap p q) K = 0 ∧
      cyclesIn ρ (swap p q) K (left_mem_closure ρ (swap p q)) +
        cyclesIn ρ (swap p q) K (mul_mem_closure ρ (swap p q)) = 3 := by
  have h1 := orbitGenus_spec ρ (swap p q) K
  have h2 := cyclesIn_swap_of_eq ρ hpq hq
  have h3 := cyclesIn_pos ρ (swap p q) (left_mem_closure ρ (swap p q)) K
  have h4 := cyclesIn_pos ρ (swap p q) (mul_mem_closure ρ (swap p q)) K
  omega

theorem pairOrbit_swap_left : pairOrbit ρ (swap p q) p = pairOrbit ρ (swap p q) q := by
  have := pairOrbit_apply_of_mem ρ (swap p q) (right_mem_closure ρ (swap p q)) p
  rw [swap_apply_left] at this
  exact this.symm

/-- If `p` and `q` lie on different cycles of `ρ`, their orbit contains two cycles of `ρ`. -/
theorem one_lt_cyclesIn_left (h : ¬ ρ.SameCycle p q) :
    1 < cyclesIn ρ (swap p q) (pairOrbit ρ (swap p q) q) (left_mem_closure ρ (swap p q)) := by
  rw [cyclesIn]
  refine Finite.one_lt_card_iff_nontrivial.2
    ⟨⟨Quotient.mk _ p, pairOrbit_swap_left ρ⟩, ⟨Quotient.mk _ q, rfl⟩, fun e => h ?_⟩
  exact Quotient.exact (s := Perm.SameCycle.setoid ρ) (congrArg Subtype.val e)

/-- If `p` and `q` lie on one cycle of `ρ`, that cycle is invariant under `⟨ρ, swap p q⟩`. -/
theorem sameCycle_apply_of_mem_closure (h : ρ.SameCycle p q) {g : Perm O}
    (hg : g ∈ Subgroup.closure {ρ, swap p q}) (y : O) :
    ρ.SameCycle q (g y) ↔ ρ.SameCycle q y := by
  induction hg using Subgroup.closure_induction generalizing y with
  | mem g hg =>
    rcases hg with rfl | hg
    · exact Perm.sameCycle_apply_right
    · rw [Set.mem_singleton_iff.1 hg]
      by_cases hy : y = p
      · rw [hy, swap_apply_left]
        exact iff_of_true (Perm.SameCycle.refl _ _) h.symm
      · by_cases hy' : y = q
        · rw [hy', swap_apply_right]
          exact iff_of_true h.symm (Perm.SameCycle.refl _ _)
        · rw [swap_apply_of_ne_of_ne hy hy']
  | one => exact Iff.rfl
  | mul a b _ _ ha hb => exact (ha (b y)).trans (hb y)
  | inv a _ ha => simpa using (ha (a⁻¹ y)).symm

/-- If `p` and `q` lie on one cycle of `ρ`, their orbit is that cycle. -/
theorem cyclesIn_left_of_sameCycle (h : ρ.SameCycle p q) :
    cyclesIn ρ (swap p q) (pairOrbit ρ (swap p q) q) (left_mem_closure ρ (swap p q)) = 1 := by
  refine le_antisymm ?_ (cyclesIn_pos ρ (swap p q) _ _)
  rw [cyclesIn]
  refine Finite.card_le_one_iff_subsingleton.2 ⟨?_⟩
  have key : ∀ C : {C : Quotient (Perm.SameCycle.setoid ρ) //
      cycleOrbit ρ (swap p q) (left_mem_closure ρ (swap p q)) C = pairOrbit ρ (swap p q) q},
      C.val = Quotient.mk _ q := by
    rintro ⟨C, hC⟩
    induction C using Quotient.inductionOn with | _ x
    obtain ⟨g, hg, rfl⟩ := (pairOrbit_eq_iff ρ (swap p q)).1 hC
    exact Quotient.sound (s := Perm.SameCycle.setoid ρ)
      ((sameCycle_apply_of_mem_closure ρ h hg q).2 (Perm.SameCycle.refl _ _)).symm
  exact fun C D => Subtype.ext ((key C).trans (key D).symm)

end Count

/-! ### The saddle rules -/

section Rules

variable {O : Type*} [DecidableEq O] [Fintype O] {R : Type*} [CommRing R] [Invertible (2 : R)]
  (P : Pigments R) (ρ : Perm O) {p q : O}

/-- A merging saddle has trivial weight. -/
theorem weight_swap_of_not_sameCycle (hpq : p ≠ q) (h : ¬ ρ.SameCycle p q) :
    weight P ρ (swap p q) = 1 := by
  classical
  have hcount : ∀ K : PairOrbit ρ (swap p q), orbitGenus ρ (swap p q) K = 0 ∧
      cyclesIn ρ (swap p q) K (mul_mem_closure ρ (swap p q)) = 1 := by
    intro K
    by_cases hq : pairOrbit ρ (swap p q) q = K
    · have h1 := swap_count_of_eq ρ hpq hq
      have h2 := one_lt_cyclesIn_left ρ h
      have h3 := cyclesIn_pos ρ (swap p q) (mul_mem_closure ρ (swap p q)) K
      rw [hq] at h2
      omega
    · exact swap_count_of_ne ρ hpq hq
  rw [weight, Finset.prod_eq_one fun K _ => by rw [(hcount K).1, pow_zero], one_mul]
  exact Finset.prod_eq_one fun C _ =>
    if_pos (eq_rootCycle_of_cyclesIn_eq_one ρ (swap p q) (hcount _).2 C rfl)

/-- **The merge rule.** If `p` and `q` lie on different circles of `ρ`, the saddle joining them
maps `λ_ρ a` to `λ_{tρ} a`: the multiplication of the Frobenius algebra. -/
theorem Pigments.lam_mul_lam_swap_mul_theta_of_not_sameCycle (hpq : p ≠ q)
    (h : ¬ ρ.SameCycle p q) :
    P.lam ρ * P.lam (swap p q) * P.theta = P.lam (swap p q * ρ) := by
  rw [lam_mul_lam_mul_theta, weight_swap_of_not_sameCycle P ρ hpq h, mul_one]

open Classical in
/-- The value of the weight of a splitting saddle. -/
theorem weight_swap_apply_of_sameCycle (hpq : p ≠ q) (h : ρ.SameCycle p q) {σ : O → Bool}
    (hρ : ρ ∈ colourStabilizer σ) (ht : swap p q ∈ colourStabilizer σ) :
    weight P ρ (swap p q) σ = (P.r (σ q) : R) ^ 2 := by
  have hgen : ∀ K : PairOrbit ρ (swap p q), orbitGenus ρ (swap p q) K = 0 := fun K => by
    by_cases hq : pairOrbit ρ (swap p q) q = K
    · exact (swap_count_of_eq ρ hpq hq).1
    · exact (swap_count_of_ne ρ hpq hq).1
  have hcq : cyclesIn ρ (swap p q) (pairOrbit ρ (swap p q) q)
      (mul_mem_closure ρ (swap p q)) = 2 := by
    have h1 := (swap_count_of_eq ρ hpq (K := pairOrbit ρ (swap p q) q) rfl).2
    have h2 := cyclesIn_left_of_sameCycle ρ h
    omega
  let f : PairOrbit ρ (swap p q) → R := fun K =>
    if K = pairOrbit ρ (swap p q) q then (P.r (σ q) : R) ^ 2 else 1
  have hterm : ∀ C : Quotient (Perm.SameCycle.setoid (swap p q * ρ)),
      (if C = rootCycle ρ (swap p q) (cycleOrbit ρ (swap p q) (mul_mem_closure ρ (swap p q)) C)
        then (1 : ColFun O R)
        else P.dot C.out +
          P.dot (cycleOrbit ρ (swap p q) (mul_mem_closure ρ (swap p q)) C).out) σ =
      if C = rootCycle ρ (swap p q) (cycleOrbit ρ (swap p q) (mul_mem_closure ρ (swap p q)) C)
        then 1 else f (cycleOrbit ρ (swap p q) (mul_mem_closure ρ (swap p q)) C) := by
    intro C
    by_cases h1 : C = rootCycle ρ (swap p q)
        (cycleOrbit ρ (swap p q) (mul_mem_closure ρ (swap p q)) C)
    · rw [if_pos h1, if_pos h1]
      rfl
    · rw [if_neg h1, if_neg h1]
      have hK : cycleOrbit ρ (swap p q) (mul_mem_closure ρ (swap p q)) C =
          pairOrbit ρ (swap p q) q := by
        by_contra hne
        exact h1 (eq_rootCycle_of_cyclesIn_eq_one ρ (swap p q)
          (swap_count_of_ne ρ hpq (Ne.symm hne)).2 C rfl)
      have e1 : σ C.out =
          σ (cycleOrbit ρ (swap p q) (mul_mem_closure ρ (swap p q)) C).out :=
        eq_of_pairOrbit_eq hρ ht ((pairOrbit_out_cycle ρ (swap p q)
          (mul_mem_closure ρ (swap p q)) C).trans (pairOrbit_out ρ (swap p q) _).symm)
      have e2 : σ (cycleOrbit ρ (swap p q) (mul_mem_closure ρ (swap p q)) C).out = σ q :=
        eq_of_pairOrbit_eq hρ ht ((pairOrbit_out ρ (swap p q) _).trans hK)
      rw [Pi.add_apply, P.dot_add_dot_apply_of_eq e1, e2]
      simp only [f]
      rw [if_pos hK]
  rw [weight, Pi.mul_apply, Finset.prod_eq_one fun K _ => by rw [hgen K, pow_zero],
    Pi.one_apply, one_mul, Finset.prod_apply]
  refine (Finset.prod_congr rfl fun C _ => hterm C).trans ?_
  rw [prod_nonroot_eq_prod_orbits ρ (swap p q) f,
    Finset.prod_eq_single (pairOrbit ρ (swap p q) q)]
  · rw [hcq]
    simp [f]
  · intro K _ hK
    simp [f, hK]
  · simp

/-- **The split rule.** If `p` and `q` lie on one circle of `ρ`, the saddle joining them maps
`λ_ρ a` to `λ_{tρ} a (X_p + X_q)`: the comultiplication `Δ(a) = a (X ⊗ 1 + 1 ⊗ X)` of the
Frobenius algebra. -/
theorem Pigments.lam_mul_lam_swap_mul_theta_of_sameCycle (hpq : p ≠ q) (h : ρ.SameCycle p q) :
    P.lam ρ * P.lam (swap p q) * P.theta = P.lam (swap p q * ρ) * (P.dot p + P.dot q) := by
  funext σ
  simp only [Pi.mul_apply, Pi.add_apply]
  by_cases hσ : σ p = σ q
  · have ht : swap p q ∈ colourStabilizer σ := swap_mem_colourStabilizer.2 hσ
    by_cases hτρ : swap p q * ρ ∈ colourStabilizer σ
    · have hρ : ρ ∈ colourStabilizer σ := by simpa using mul_mem (inv_mem ht) hτρ
      have key := congrFun (lam_mul_lam_mul_theta P ρ (swap p q)) σ
      simp only [Pi.mul_apply] at key
      rw [key, P.dot_add_dot_apply_of_eq hσ, weight_swap_apply_of_sameCycle P ρ hpq h hρ ht]
    · have hρ : ρ ∉ colourStabilizer σ := fun hρ => hτρ (mul_mem ht hρ)
      rw [P.lam_apply_of_not_mem hρ, P.lam_apply_of_not_mem hτρ, zero_mul, zero_mul, zero_mul]
  · rw [P.lam_apply_of_not_mem fun hs => hσ (swap_mem_colourStabilizer.1 hs), mul_zero,
      zero_mul, P.dot_add_dot_apply_of_ne hσ, mul_zero]

end Rules

/-! ### Composition as a composite of saddles -/

section Composite

variable {O : Type*} [DecidableEq O] [Fintype O] {R : Type*} [CommRing R] (P : Pigments R)

/-- The tensor product of two functions on colourings: a function on the colourings of two
copies of the points. -/
def extProd (f g : ColFun O R) : ColFun (O ⊕ O) R :=
  fun ς => f (ς ∘ Sum.inl) * g (ς ∘ Sum.inr)

open Classical in
/-- Extension of a function on colourings to the colourings of two copies of the points, by
zero off the diagonal. -/
noncomputable def diagPush (f : ColFun O R) : ColFun (O ⊕ O) R :=
  fun ς => if ς ∘ Sum.inl = ς ∘ Sum.inr then f (ς ∘ Sum.inl) else 0

/-- **Composition is the composite of the saddles.** Applying to `f ⊗ g` the saddles joining the
two copies of each point gives the composite `f g Θ` of the arc category, on the diagonal. -/
theorem Pigments.saddles_extProd (f g : ColFun O R) :
    extProd f g * ∏ x : O, (P.lam (swap (Sum.inl x) (Sum.inr x)) * P.theta) =
      diagPush (f * g * P.theta) := by
  classical
  funext ς
  have hx : ∀ x : O, (P.lam (swap (Sum.inl x) (Sum.inr x)) * P.theta : ColFun (O ⊕ O) R) ς =
      if ς (Sum.inl x) = ς (Sum.inr x) then (P.r (ς (Sum.inl x)) : R) else 0 := fun x =>
    P.lam_swap_mul_theta_apply Sum.inl_ne_inr ς
  simp only [Pi.mul_apply, Finset.prod_apply, extProd, diagPush]
  split_ifs with h
  · have hprod : ∏ x : O, P.lam (swap (Sum.inl x) (Sum.inr x)) ς * P.theta ς =
        ∏ x : O, (P.r (ς (Sum.inl x)) : R) :=
      Finset.prod_congr rfl fun x _ => (hx x).trans (if_pos (congrFun h x))
    rw [hprod, ← h]
    rfl
  · obtain ⟨x, hx'⟩ : ∃ x, ς (Sum.inl x) ≠ ς (Sum.inr x) := by
      by_contra hc
      push_neg at hc
      exact h (funext hc)
    have hprod : ∏ x : O, P.lam (swap (Sum.inl x) (Sum.inr x)) ς * P.theta ς = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ x) ((hx x).trans (if_neg hx'))
    rw [hprod, mul_zero]

/-- **Composition is the composite of the saddles**, read on the circles after the saddles: at
the colouring `(σ, σ ∘ ρ⁻¹)` of the two copies of the points, the composite of the saddles
applied to `f ⊗ g` is `(f g Θ) σ`, for `f` supported on the `ρ`-invariant colourings (as the
elements of `λ_ρ 𝔸` are). -/
theorem Pigments.saddles_extProd_apply (ρ : Perm O) (f g : ColFun O R)
    (hf : ∀ σ, ρ ∉ colourStabilizer σ → f σ = 0) (σ : O → Bool) :
    (extProd f g * ∏ x : O, (P.lam (swap (Sum.inl x) (Sum.inr x)) * P.theta))
      (Sum.elim σ (σ ∘ ρ.symm)) = (f * g * P.theta : ColFun O R) σ := by
  classical
  rw [P.saddles_extProd]
  change (if σ = σ ∘ ρ.symm then (f * g * P.theta : ColFun O R) σ else 0) = _
  split_ifs with h
  · rfl
  · have hρ : ρ ∉ colourStabilizer σ := fun hρ => h (funext fun x => by
      have := hρ (ρ.symm x)
      rw [Equiv.apply_symm_apply] at this
      exact this)
    simp only [Pi.mul_apply]
    rw [hf σ hρ, zero_mul, zero_mul]

end Composite

end ExoticS4.Gl2
