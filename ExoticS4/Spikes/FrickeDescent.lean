import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-!
# Affine lines on the squared Fricke cubic

For `SL₂` matrices `a`, `b` put `P = (tr a)²`, `Q = (tr b)²`, `R = (tr ab)²` and
`S = tr a · tr b · tr ab`. The trace `c` of the commutator satisfies `S = P + Q + R - 2 - c`,
and `S² = P Q R`. The squared-trace characters of a product bar `S¹ × Σ₁,₁ × I` with fixed
external squared trace therefore lie on the cubic surface

`Σ_c : (P + Q + R - 2 - c)² = P Q R`.

This file determines the polynomial curves on `Σ_c` over an algebraically closed field: after
finitely many Vieta involutions a nonconstant polynomial point has a constant coordinate
equal to `0`, `4` or `2 + c` (`exists_special`). A point of `Σ_c` whose orbit under the
Vieta involutions avoids these three values lies on no affine line
(`constant_of_veryGeneral`). This is the descent of blueprint/spikes/X-product-bar.md,
Section 4, step (ii), in squared coordinates, where no square roots are needed.

The three values are attained: `{Q = 0, P + R = 2 + c}`, the parabola
`{Q = 4, (P - R)² + 2(2 - c)(P + R) + (2 - c)² = 0}` and `{Q = 2 + c, P = μ R}` with
`μ + μ⁻¹ = c` are affine lines on `Σ_c`.
-/

namespace ExoticS4.Spikes.FrickeDescent

open Polynomial

section Moves

variable {A B : Type*} [CommRing A] [CommRing B]

/-- The product of the two coordinates other than `i`. -/
def other (i : Fin 3) (v : Fin 3 → A) : A := ∏ j ∈ Finset.univ.erase i, v j

/-- The function `S = P + Q + R - 2 - c`, the product of the three traces. -/
def tripleTrace (c : A) (v : Fin 3 → A) : A := ∑ j, v j - 2 - c

/-- The squared Fricke cubic `Σ_c`. -/
def OnSurface (c : A) (v : Fin 3 → A) : Prop := tripleTrace c v ^ 2 = ∏ j, v j

/-- The Vieta involution in the coordinate `i`: in ordinary traces `z ↦ xy - z`. -/
def move (c : A) (i : Fin 3) (v : Fin 3 → A) : Fin 3 → A :=
  Function.update v i (other i v - 2 * tripleTrace c v + v i)

theorem mul_other (i : Fin 3) (v : Fin 3 → A) : v i * other i v = ∏ j, v j :=
  Finset.mul_prod_erase _ _ (Finset.mem_univ i)

@[simp] theorem move_self (c : A) (i : Fin 3) (v : Fin 3 → A) :
    move c i v i = other i v - 2 * tripleTrace c v + v i :=
  Function.update_self ..

theorem move_of_ne (c : A) {i j : Fin 3} (h : j ≠ i) (v : Fin 3 → A) : move c i v j = v j :=
  Function.update_of_ne h ..

@[simp] theorem other_move (c : A) (i : Fin 3) (v : Fin 3 → A) :
    other i (move c i v) = other i v :=
  Finset.prod_congr rfl fun _ hj => move_of_ne c (Finset.ne_of_mem_erase hj) v

theorem sum_eq (i : Fin 3) (v : Fin 3 → A) : ∑ j, v j = v i + ∑ j ∈ Finset.univ.erase i, v j :=
  (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm

theorem tripleTrace_move (c : A) (i : Fin 3) (v : Fin 3 → A) :
    tripleTrace c (move c i v) = other i v - tripleTrace c v := by
  have h : ∑ j ∈ Finset.univ.erase i, move c i v j = ∑ j ∈ Finset.univ.erase i, v j :=
    Finset.sum_congr rfl fun _ hj => move_of_ne c (Finset.ne_of_mem_erase hj) v
  simp only [tripleTrace, sum_eq i (move c i v), h, move_self, sum_eq i v]
  ring

/-- The Vieta involutions preserve the surface. -/
theorem onSurface_move {c : A} {v : Fin 3 → A} (h : OnSurface c v) (i : Fin 3) :
    OnSurface c (move c i v) := by
  have h' : tripleTrace c v ^ 2 = v i * other i v := h.trans (mul_other i v).symm
  rw [OnSurface, tripleTrace_move, ← mul_other i, other_move, move_self]
  linear_combination h'

/-- The two roots of the quadratic in the coordinate `i` have product `(S - vᵢ)²`. -/
theorem mul_move {c : A} {v : Fin 3 → A} (h : OnSurface c v) (i : Fin 3) :
    v i * move c i v i = (tripleTrace c v - v i) ^ 2 := by
  have h' : tripleTrace c v ^ 2 = v i * other i v := h.trans (mul_other i v).symm
  rw [move_self]
  linear_combination -h'

theorem move_move (c : A) (i : Fin 3) (v : Fin 3 → A) : move c i (move c i v) = v := by
  funext j
  by_cases hj : j = i
  · subst hj
    rw [move_self, other_move, tripleTrace_move, move_self]
    ring
  · rw [move_of_ne c hj, move_of_ne c hj]

theorem map_move (f : A →+* B) (c : A) (i : Fin 3) (v : Fin 3 → A) :
    f ∘ move c i v = move (f c) i (f ∘ v) := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp [other, tripleTrace, map_ofNat]
  · simp [move_of_ne _ hj]

/-- Apply a word of Vieta involutions, the last letter first. -/
def moves (c : A) (w : List (Fin 3)) (v : Fin 3 → A) : Fin 3 → A :=
  w.foldr (move c) v

theorem onSurface_moves {c : A} {v : Fin 3 → A} (h : OnSurface c v) (w : List (Fin 3)) :
    OnSurface c (moves c w v) := by
  induction w with
  | nil => exact h
  | cons i w ih => exact onSurface_move ih i

theorem map_moves (f : A →+* B) (c : A) (w : List (Fin 3)) (v : Fin 3 → A) :
    f ∘ moves c w v = moves (f c) w (f ∘ v) := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [moves, List.foldr_cons, map_move, ← moves, ih]; rfl

end Moves

section Descent

variable {L : Type*} [Field L]

theorem le_pred_of_total (d : Fin 3 → ℕ) (pos : ∀ j, 0 < d j) (i : Fin 3)
    (total : d 0 + d 1 + d 2 ≤ 2 * d i) (j : Fin 3) (hj : j ≠ i) : d j ≤ d i - 1 := by
  have p0 := pos 0
  have p1 := pos 1
  have p2 := pos 2
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at * <;>
    first | exact (hj rfl).elim | omega

theorem natDegree_tripleTrace_le (c : L) (v : Fin 3 → L[X]) (n : ℕ)
    (hn : ∀ j, (v j).natDegree ≤ n) : (tripleTrace (C c) v).natDegree ≤ n := by
  have h : tripleTrace (C c) v = ∑ j, v j - C (2 + c) := by
    simp only [tripleTrace, map_add, map_ofNat]
    ring
  rw [h]
  exact (natDegree_sub_le _ _).trans (max_le
    (natDegree_sum_le_of_forall_le _ _ fun j _ => hn j) ((natDegree_C _).le.trans n.zero_le))

/-- If no coordinate is constant, the Vieta involution in a coordinate of largest degree
lowers that degree. -/
theorem natDegree_move_lt (c : L) (v : Fin 3 → L[X]) (h : OnSurface (C c) v)
    (pos : ∀ j, 0 < (v j).natDegree) (i : Fin 3)
    (hi : ∀ j, (v j).natDegree ≤ (v i).natDegree) :
    (move (C c) i v i).natDegree < (v i).natDegree := by
  have ne (j) : v j ≠ 0 := ne_zero_of_natDegree_gt (pos j)
  have hprod : (∏ j, v j).natDegree = ∑ j, (v j).natDegree :=
    natDegree_prod _ _ fun j _ => ne j
  have hS := natDegree_tripleTrace_le c v _ hi
  have hsq : (tripleTrace (C c) v ^ 2).natDegree = 2 * (tripleTrace (C c) v).natDegree :=
    natDegree_pow _ _
  have total : ∑ j, (v j).natDegree ≤ 2 * (v i).natDegree := by
    rw [← hprod, ← h, hsq]
    omega
  have small (j) (hj : j ≠ i) : (v j).natDegree ≤ (v i).natDegree - 1 :=
    le_pred_of_total (fun j => (v j).natDegree) pos i (by rwa [Fin.sum_univ_three] at total) j hj
  have hdiff : (tripleTrace (C c) v - v i).natDegree ≤ (v i).natDegree - 1 := by
    have e : tripleTrace (C c) v - v i = ∑ j ∈ Finset.univ.erase i, v j - C (2 + c) := by
      simp only [tripleTrace, sum_eq i v, map_add, map_ofNat]
      ring
    rw [e]
    exact (natDegree_sub_le _ _).trans (max_le
      (natDegree_sum_le_of_forall_le _ _ fun j hj => small j (Finset.ne_of_mem_erase hj))
      ((natDegree_C _).le.trans (Nat.zero_le _)))
  have hm := congrArg natDegree (mul_move h i)
  have pi := pos i
  by_cases h0 : move (C c) i v i = 0
  · rwa [h0, natDegree_zero]
  · rw [natDegree_mul (ne i) h0, natDegree_pow] at hm
    omega

/-- On `Σ_c` a curve with one coordinate constant, equal to none of `0`, `4`, `2 + c`, is
a conic with two points at infinity, and carries no nonconstant polynomial point. -/
theorem natDegree_eq_zero_of_const [IsAlgClosed L] (P R : L[X]) (η c : L)
    (h : (P + C η + R - 2 - C c) ^ 2 = P * C η * R) (h0 : η ≠ 0) (h4 : η ≠ 4)
    (hc : η ≠ 2 + c) : P.natDegree = 0 ∧ R.natDegree = 0 := by
  obtain ⟨μ, hμ⟩ : ∃ μ : L, μ * μ - (η - 2) * μ + 1 = 0 := by
    obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_root (C (1 : L) * X ^ 2 + C (-(η - 2)) * X + C 1)
      (by rw [degree_quadratic one_ne_zero]; decide)
    refine ⟨μ, ?_⟩
    simp only [IsRoot.def, eval_add, eval_mul, eval_C, eval_pow, eval_X] at hμ
    linear_combination hμ
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    simp at hμ
  have hμ1 : 1 - μ ≠ 0 := fun e => h4 (by
    have : μ = 1 := by linear_combination -e
    subst this
    linear_combination -hμ)
  have hμ2 : 1 + μ ≠ 0 := fun e => h0 (by
    have : μ = -1 := by linear_combination e
    subst this
    linear_combination hμ)
  have hd : η - 2 - c ≠ 0 := fun e => hc (by linear_combination e)
  have hμ' : C μ * C μ - (C η - 2) * C μ + 1 = 0 := by
    have := congrArg C hμ
    simpa only [map_add, map_sub, map_mul, map_one, map_ofNat, map_zero] using this
  have key : (C (1 - μ) * (P - C μ * R) - C (2 * (η - 2 - c) * μ)) *
      (C (1 - μ) * (C μ * P - R) + C (2 * (η - 2 - c) * μ)) =
      C (-μ * (η - 2 - c) ^ 2 * (1 + μ) ^ 2) := by
    simp only [map_add, map_sub, map_mul, map_one, map_ofNat, map_neg, map_pow]
    linear_combination (C μ * (1 - C μ) ^ 2) * h + (-P * R * (C μ - 1) ^ 2) * hμ'
  have hk : -μ * (η - 2 - c) ^ 2 * (1 + μ) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hμ0) (pow_ne_zero 2 hd)) (pow_ne_zero 2 hμ2)
  set F := C (1 - μ) * (P - C μ * R) - C (2 * (η - 2 - c) * μ) with hF
  set G := C (1 - μ) * (C μ * P - R) + C (2 * (η - 2 - c) * μ) with hG
  have hFG : F * G ≠ 0 := key ▸ C_ne_zero.mpr hk
  have deg := congrArg natDegree key
  rw [natDegree_mul (left_ne_zero_of_mul hFG) (right_ne_zero_of_mul hFG), natDegree_C] at deg
  obtain ⟨f, hf⟩ : ∃ f, F = C f := ⟨_, eq_C_of_natDegree_eq_zero (by omega)⟩
  obtain ⟨g, hg⟩ : ∃ g, G = C g := ⟨_, eq_C_of_natDegree_eq_zero (by omega)⟩
  have hu : (1 - μ) * (1 - μ * μ) ≠ 0 := by
    have : 1 - μ * μ = (1 - μ) * (1 + μ) := by ring
    rw [this]
    exact mul_ne_zero hμ1 (mul_ne_zero hμ1 hμ2)
  have eP : C ((1 - μ) * (1 - μ * μ)) * P = C (f - μ * g + 2 * (η - 2 - c) * μ * (1 + μ)) := by
    simp only [map_add, map_sub, map_mul, map_one, map_ofNat] at hF hG ⊢
    linear_combination hf - C μ * hg - hF + C μ * hG
  have eR : C ((1 - μ) * (1 - μ * μ)) * R = C (μ * f - g + 2 * (η - 2 - c) * μ * (1 + μ)) := by
    simp only [map_add, map_sub, map_mul, map_one, map_ofNat] at hF hG ⊢
    linear_combination C μ * hf - hg - C μ * hF + hG
  have dP := congrArg natDegree eP
  have dR := congrArg natDegree eR
  rw [natDegree_C_mul hu, natDegree_C] at dP dR
  exact ⟨dP, dR⟩

/-- The values of a constant coordinate on an affine line of `Σ_c`. -/
def Special (c η : L) : Prop := η = 0 ∨ η = 4 ∨ η = 2 + c

theorem natDegree_eq_zero_of_coordinate [IsAlgClosed L] (c : L) (v : Fin 3 → L[X])
    (h : OnSurface (C c) v) (j : Fin 3) (η : L) (hj : v j = C η) (hs : ¬ Special c η) (k : Fin 3) :
    (v k).natDegree = 0 := by
  simp only [Special, not_or] at hs
  obtain ⟨h0, h4, hc⟩ := hs
  simp only [OnSurface, tripleTrace, Fin.sum_univ_three, Fin.prod_univ_three] at h
  have hη : (C η : L[X]).natDegree = 0 := natDegree_C η
  fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hj
  · obtain ⟨a, b⟩ := natDegree_eq_zero_of_const (v 1) (v 2) η c
      (by rw [hj] at h; linear_combination h) h0 h4 hc
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hj, hη, a, b]
  · obtain ⟨a, b⟩ := natDegree_eq_zero_of_const (v 0) (v 2) η c
      (by rw [hj] at h; linear_combination h) h0 h4 hc
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hj, hη, a, b]
  · obtain ⟨a, b⟩ := natDegree_eq_zero_of_const (v 0) (v 1) η c
      (by rw [hj] at h; linear_combination h) h0 h4 hc
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hj, hη, a, b]

theorem natDegree_move_eq_zero (c : L) (i : Fin 3) (v : Fin 3 → L[X])
    (h : ∀ j, (v j).natDegree = 0) (j : Fin 3) : (move (C c) i v j).natDegree = 0 := by
  have e : v = C ∘ fun j => (v j).coeff 0 := funext fun j => eq_C_of_natDegree_eq_zero (h j)
  rw [e, ← map_move C]
  exact natDegree_C _

theorem moves_append_singleton {A : Type*} [CommRing A] (c : A) (w : List (Fin 3)) (i : Fin 3)
    (v : Fin 3 → A) : moves c (w ++ [i]) v = moves c w (move c i v) := by
  simp [moves, List.foldr_append]

/-- **Descent.** A polynomial point of `Σ_c` either has all coordinates constant, or is
carried by a word of Vieta involutions to a point with a constant coordinate equal to `0`,
`4` or `2 + c`. -/
theorem exists_special [IsAlgClosed L] (c : L) (n : ℕ) : ∀ v : Fin 3 → L[X],
    OnSurface (C c) v → ∑ j, (v j).natDegree ≤ n →
    (∃ w j η, moves (C c) w v j = C η ∧ Special c η) ∨ ∀ j, (v j).natDegree = 0 := by
  induction n with
  | zero =>
    intro v _ hn
    exact .inr fun j => Nat.le_zero.mp
      ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans hn)
  | succ n ih =>
    intro v h hn
    by_cases hz : ∃ j, (v j).natDegree = 0
    · obtain ⟨j, hj⟩ := hz
      by_cases hs : Special c ((v j).coeff 0)
      · exact .inl ⟨[], j, _, eq_C_of_natDegree_eq_zero hj, hs⟩
      · exact .inr (natDegree_eq_zero_of_coordinate c v h j _ (eq_C_of_natDegree_eq_zero hj) hs)
    · have pos (j) : 0 < (v j).natDegree := Nat.pos_of_ne_zero fun e => hz ⟨j, e⟩
      obtain ⟨i, hi⟩ := Finite.exists_max fun j => (v j).natDegree
      have lt := natDegree_move_lt c v h pos i hi
      have less : ∑ j, (move (C c) i v j).natDegree < ∑ j, (v j).natDegree := by
        apply Finset.sum_lt_sum
        · intro j _
          by_cases hj : j = i
          · exact hj ▸ lt.le
          · rw [move_of_ne _ hj]
        · exact ⟨i, Finset.mem_univ i, lt⟩
      rcases ih (move (C c) i v) (onSurface_move h i) (by omega) with ⟨w, j, η, hw, hs⟩ | hconst
      · exact .inl ⟨w ++ [i], j, η, by rw [moves_append_singleton, hw], hs⟩
      · refine .inr fun j => ?_
        rw [← move_move (C c) i v]
        exact natDegree_move_eq_zero c i _ hconst j

/-- A point of `Σ_c` no Vieta image of which has a coordinate equal to `0`, `4` or `2 + c`.
These are countably many closed conditions on the point. The coordinates of the Vieta
images are the squared traces of the primitive elements of the free group; that each
condition is proper on `Σ_c` is not proved here. -/
def VeryGeneral (c : L) (π : Fin 3 → L) : Prop := ∀ w j, ¬ Special c (moves c w π j)

/-- **No affine line through a very general point of the squared Fricke cubic.** -/
theorem constant_of_veryGeneral [IsAlgClosed L] {c : L} {π : Fin 3 → L}
    (hπ : VeryGeneral c π) (v : Fin 3 → L[X]) (h : OnSurface (C c) v) (s : L)
    (hs : ∀ j, (v j).eval s = π j) (j : Fin 3) : v j = C (π j) := by
  rcases exists_special c _ v h le_rfl with ⟨w, k, η, hw, hsp⟩ | hconst
  · have e := congrFun (map_moves (evalRingHom s) (C c) w v) k
    have hv : (evalRingHom s) ∘ v = π := funext hs
    rw [Function.comp_apply, hw, hv] at e
    simp only [coe_evalRingHom, eval_C] at e
    exact (hπ w k (e ▸ hsp)).elim
  · rw [← hs j, eq_C_of_natDegree_eq_zero (hconst j), eval_C]

end Descent

end ExoticS4.Spikes.FrickeDescent
