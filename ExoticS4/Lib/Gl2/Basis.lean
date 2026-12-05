/-
Linear independence of the dotted generators of the Hom lattices of the arc category: the
independence half of the basis statement of paper F, Lemma 2.2 (F l.1217-1232).
-/
module

public import ExoticS4.Lib.Gl2.Arc

/-!
# The dotted generators are linearly independent

For a permutation `π` of `O` and a set `S` of cycles of `π`, the dotted generator is
`b_S = λ_π ∏_{C ∈ S} X_C`. F, Lemma 2.2 states that `Hom(z_a, z_b)` is free over `A = k[T]` on the
`b_S`, `π = b⁻¹ a` ("Dot any subset of the marks", F l.1218). Here we prove that the `b_S` are
linearly independent over the constants `R`, for any pigments. On the colouring that is constant
on cycles with values `s`, `b_S` is a unit times the character `∏_{C ∈ S} (-1)^{s C}`, and
characters of `(ℤ/2)^{cycles}` are orthogonal.

Spanning, and freeness over `k[T]` for pigments with `T` transcendental, are not proved here.
-/

@[expose] public section

namespace ExoticS4.Gl2

open Equiv

variable {O : Type*} [Fintype O] {R : Type*} [CommRing R] [Invertible (2 : R)]

namespace Pigments

variable (P : Pigments R)

/-- The dotted generator `b_S = λ_π ∏_{C ∈ S} X_C` of `Hom` for a set `S` of cycles of `π`. -/
noncomputable def dotted (π : Perm O) (S : Finset (Quotient (Perm.SameCycle.setoid π))) :
    ColFun O R :=
  P.lam π * ∏ C ∈ S, P.dot C.out

theorem dotted_mem (k : Type*) [CommRing k] [Algebra k R] (π : Perm O)
    (S : Finset (Quotient (Perm.SameCycle.setoid π))) : P.dotted π S ∈ P.homSub k π :=
  P.mem_homSub.2 ⟨_, prod_mem fun _ _ => P.dot_mem _, rfl⟩

/-- The sign `±1` of a colour: `r b ^ 2 = sgn b * r false ^ 2`. -/
def sgn (b : Bool) : R := if b then -1 else 1

omit [Invertible (2 : R)] in
theorem r_sq (b : Bool) : (P.r b : R) ^ 2 = sgn b * (P.r false : R) ^ 2 := by
  cases b
  · simp [sgn]
  · simp only [sgn, if_true]
    linear_combination P.sq_add_sq

omit [Fintype O] [Invertible (2 : R)] in
theorem sum_sgn_pow (n : ℕ) :
    ∑ b : Bool, (sgn b : R) ^ n = if Even n then 2 else 0 := by
  rw [Fintype.sum_bool, sgn, sgn, if_pos rfl, if_neg (by simp), one_pow]
  split_ifs with h
  · rw [h.neg_one_pow]; norm_num
  · rw [(Nat.not_even_iff_odd.1 h).neg_one_pow]; norm_num

/-- The colouring that is constant on the cycles of `π`, with prescribed values. -/
def ofCycles (π : Perm O) (s : Quotient (Perm.SameCycle.setoid π) → Bool) : O → Bool :=
  fun p => s (Quotient.mk _ p)

omit [Fintype O] in
theorem ofCycles_mem (π : Perm O) (s : Quotient (Perm.SameCycle.setoid π) → Bool) :
    π ∈ colourStabilizer (ofCycles π s) := fun p =>
  congrArg s (Quotient.sound (s := Perm.SameCycle.setoid π) ⟨-1, by simp⟩)

/-- The value of a dotted generator on a colouring constant on cycles: a unit, independent of
`S` up to the power of `u / 2`, times a character. -/
theorem dotted_ofCycles (π : Perm O) (S : Finset (Quotient (Perm.SameCycle.setoid π)))
    (s : Quotient (Perm.SameCycle.setoid π) → Bool) :
    P.dotted π S (ofCycles π s) =
      P.lam π (ofCycles π s) * (⅟2 * (P.r false : R) ^ 2) ^ S.card * ∏ C ∈ S, sgn (s C) := by
  rw [dotted, Pi.mul_apply, Finset.prod_apply, mul_assoc, ← Finset.prod_const,
    ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun C _ => ?_
  rw [dot, ofCycles, Quotient.out_eq, P.r_sq]
  ring

open Classical in
/-- **Independence of the dotted generators** over the constants. -/
theorem dotted_injective (π : Perm O)
    (c : Finset (Quotient (Perm.SameCycle.setoid π)) → R)
    (h : ∑ S, c S • P.dotted π S = 0) : c = 0 := by
  classical
  funext S₀
  -- pair the relation with the character of `S₀` over all colourings constant on cycles
  have key : ∑ s : Quotient (Perm.SameCycle.setoid π) → Bool,
      (∏ C ∈ S₀, (sgn (s C) : R)) * ∑ S, c S * ((⅟2 * (P.r false : R) ^ 2) ^ S.card *
        ∏ C ∈ S, sgn (s C)) = 0 := by
    refine Finset.sum_eq_zero fun s _ => ?_
    have hs := congrFun h (ofCycles π s)
    rw [Finset.sum_apply] at hs
    simp only [Pi.smul_apply, smul_eq_mul, P.dotted_ofCycles, Pi.zero_apply] at hs
    have hu : IsUnit (P.lam π (ofCycles π s)) := by
      rw [P.lam_apply_of_mem (ofCycles_mem π s)]
      exact Units.isUnit _
    have : P.lam π (ofCycles π s) * ∑ S, c S * ((⅟2 * (P.r false : R) ^ 2) ^ S.card *
        ∏ C ∈ S, sgn (s C)) = 0 := by
      rw [← hs, Finset.mul_sum]
      exact Finset.sum_congr rfl fun S _ => by ring
    rw [hu.mul_right_eq_zero.1 this, mul_zero]
  have orth : ∀ S : Finset (Quotient (Perm.SameCycle.setoid π)),
      ∑ s : Quotient (Perm.SameCycle.setoid π) → Bool,
        (∏ C ∈ S₀, (sgn (s C) : R)) * ∏ C ∈ S, sgn (s C) =
        if S = S₀ then 2 ^ Fintype.card (Quotient (Perm.SameCycle.setoid π)) else 0 := by
    intro S
    have hrw : ∀ s : Quotient (Perm.SameCycle.setoid π) → Bool,
        (∏ C ∈ S₀, (sgn (s C) : R)) * ∏ C ∈ S, sgn (s C) =
        ∏ C, (sgn (s C) : R) ^ ((if C ∈ S₀ then 1 else 0) + if C ∈ S then 1 else 0) := by
      intro s
      simp only [pow_add, Finset.prod_mul_distrib, pow_ite, pow_one, pow_zero,
        Finset.prod_ite_mem, Finset.univ_inter]
    simp only [hrw]
    rw [← Fintype.prod_sum (fun C b => (sgn b : R) ^
      ((if C ∈ S₀ then 1 else 0) + if C ∈ S then 1 else 0))]
    simp only [sum_sgn_pow]
    split_ifs with hS
    · subst hS
      rw [Finset.prod_congr rfl fun C _ => if_pos (by split_ifs <;> decide), Finset.prod_const,
        Finset.card_univ]
    · obtain ⟨C, hC⟩ : ∃ C, ¬ (C ∈ S ↔ C ∈ S₀) := by
        by_contra hcon
        push_neg at hcon
        exact hS (Finset.ext hcon)
      refine Finset.prod_eq_zero (Finset.mem_univ C) (if_neg ?_)
      by_cases h1 : C ∈ S <;> by_cases h2 : C ∈ S₀ <;> simp_all
  simp only [Finset.mul_sum] at key
  rw [Finset.sum_comm] at key
  have key' : ∑ S, c S * (⅟2 * (P.r false : R) ^ 2) ^ S.card *
      (if S = S₀ then (2 : R) ^ Fintype.card (Quotient (Perm.SameCycle.setoid π)) else 0) = 0 := by
    refine Eq.trans ?_ key
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← orth S, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at key'
  have hunit : IsUnit ((⅟2 * (P.r false : R) ^ 2) ^ S₀.card *
      (2 : R) ^ Fintype.card (Quotient (Perm.SameCycle.setoid π))) :=
    (((isUnit_of_invertible (⅟2 : R)).mul ((P.r false).isUnit.pow 2)).pow _).mul
      ((isUnit_of_invertible (2 : R)).pow _)
  rw [mul_assoc] at key'
  exact hunit.mul_left_eq_zero.1 key'

end Pigments

end ExoticS4.Gl2
