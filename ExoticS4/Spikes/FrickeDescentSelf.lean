import ExoticS4.Spikes.FrickeDescent

/-!
# Affine lines on the squared character surface of bar `03`

On the product bar `03` of the product-bar sphere the external circle `[a, b]` and the self
circle `a` lie on the same polygon, so their squared traces agree. Let `ξ = tr [a, b]`,
`Q = (tr b)²`, `R = (tr ab)²` and `W = ± tr b · tr ab`, the sign being that of
`tr a = ± ξ`. Then

`W² = Q R`,  `ξ² + Q + R - ξ W - 2 - ξ = 0`.

These are the squared-trace coordinates on the quotient of the cubic surface
`κ(x, y, z) = x` by `(y, z) ↦ (-y, -z)` (blueprint/spikes/X-product-bar.md, Section 4,
step (i)). The three Vieta involutions are `x ↦ yz + 1 - x`, `y ↦ xz - y`, `z ↦ xy - z`.

`SelfPoint.exists_special`: a polynomial point of this surface over an algebraically closed
field is constant, or a word of Vieta involutions carries it to a point with `ξ` constant
in `{0, 2, -2, -1}` or with `Q` or `R` constant in `{0, 3, 4}`.
`SelfPoint.constant_of_veryGeneral`: a point none of whose Vieta images has such a
coordinate lies on no affine line.
-/

namespace ExoticS4.Spikes.FrickeDescent

open Polynomial

/-- Squared-trace coordinates of a character of the product bar `03`. -/
@[ext] structure SelfPoint (A : Type*) where
  /-- The trace of the commutator, equal up to sign to the trace of `a`. -/
  ξ : A
  /-- The squared trace of `b`. -/
  Q : A
  /-- The squared trace of `ab`. -/
  R : A
  /-- The signed product of the traces of `b` and `ab`. -/
  W : A

namespace SelfPoint

section Moves

variable {A B : Type*} [CommRing A] [CommRing B]

/-- The defining equations of the surface. -/
def OnSurface (p : SelfPoint A) : Prop :=
  p.W ^ 2 = p.Q * p.R ∧ p.ξ ^ 2 + p.Q + p.R - p.ξ * p.W - 2 - p.ξ = 0

/-- The three Vieta involutions, in `ξ`, `Q` and `R`. -/
def move : Fin 3 → SelfPoint A → SelfPoint A
  | 0, p => ⟨p.W + 1 - p.ξ, p.Q, p.R, p.W⟩
  | 1, p => ⟨p.ξ, p.ξ ^ 2 * p.R - 2 * p.ξ * p.W + p.Q, p.R, p.ξ * p.R - p.W⟩
  | 2, p => ⟨p.ξ, p.Q, p.ξ ^ 2 * p.Q - 2 * p.ξ * p.W + p.R, p.ξ * p.Q - p.W⟩

/-- Apply a ring homomorphism to the coordinates. -/
def map (f : A →+* B) (p : SelfPoint A) : SelfPoint B := ⟨f p.ξ, f p.Q, f p.R, f p.W⟩

/-- The coordinates `ξ`, `Q`, `R`. -/
def coord (p : SelfPoint A) : Fin 3 → A := ![p.ξ, p.Q, p.R]

theorem onSurface_move {p : SelfPoint A} (h : p.OnSurface) (i : Fin 3) :
    (move i p).OnSurface := by
  obtain ⟨h1, h2⟩ := h
  fin_cases i <;> refine ⟨?_, ?_⟩ <;> simp only [move] <;>
    first | linear_combination h1 | linear_combination h2

theorem move_move (i : Fin 3) (p : SelfPoint A) : move i (move i p) = p := by
  fin_cases i <;> ext <;> simp only [move] <;> ring

theorem map_move (f : A →+* B) (i : Fin 3) (p : SelfPoint A) :
    (move i p).map f = move i (p.map f) := by
  fin_cases i <;> ext <;>
    simp [move, map, map_ofNat]

theorem xi_mul_move {p : SelfPoint A} (h : p.OnSurface) :
    p.ξ * (move 0 p).ξ = p.Q + p.R - 2 := by
  simp only [move]
  linear_combination -h.2

theorem Q_mul_move {p : SelfPoint A} (h : p.OnSurface) :
    p.Q * (move 1 p).Q = (p.ξ ^ 2 + p.R - 2 - p.ξ) ^ 2 := by
  simp only [move]
  linear_combination (-p.ξ ^ 2) * h.1 -
    (2 * (p.ξ * p.W - p.Q) + (p.ξ ^ 2 + p.Q + p.R - p.ξ * p.W - 2 - p.ξ)) * h.2

theorem R_mul_move {p : SelfPoint A} (h : p.OnSurface) :
    p.R * (move 2 p).R = (p.ξ ^ 2 + p.Q - 2 - p.ξ) ^ 2 := by
  simp only [move]
  linear_combination (-p.ξ ^ 2) * h.1 -
    (2 * (p.ξ * p.W - p.R) + (p.ξ ^ 2 + p.Q + p.R - p.ξ * p.W - 2 - p.ξ)) * h.2

/-- Apply a word of Vieta involutions, the last letter first. -/
def moves (w : List (Fin 3)) (p : SelfPoint A) : SelfPoint A := w.foldr move p

theorem onSurface_moves {p : SelfPoint A} (h : p.OnSurface) (w : List (Fin 3)) :
    (moves w p).OnSurface := by
  induction w with
  | nil => exact h
  | cons i w ih => exact onSurface_move ih i

theorem map_moves (f : A →+* B) (w : List (Fin 3)) (p : SelfPoint A) :
    (moves w p).map f = moves w (p.map f) := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [moves, List.foldr_cons, map_move, ← moves, ih]; rfl

theorem moves_append_singleton (w : List (Fin 3)) (i : Fin 3) (p : SelfPoint A) :
    moves (w ++ [i]) p = moves w (move i p) := by
  simp [moves, List.foldr_append]

end Moves

section Descent

variable {L : Type*} [Field L]

/-- The degrees of `ξ²`, `Q` and `R`. -/
def deg (p : SelfPoint L[X]) : Fin 3 → ℕ
  | 0 => 2 * p.ξ.natDegree
  | 1 => p.Q.natDegree
  | 2 => p.R.natDegree

theorem natDegree_quad_le (x u : L[X]) (n : ℕ) (hx : 2 * x.natDegree ≤ n)
    (hu : u.natDegree ≤ n) : (x ^ 2 + u - C 2 - x).natDegree ≤ n :=
  (natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le
    (natDegree_add_le_of_degree_le (by rwa [natDegree_pow]) hu)
    ((natDegree_C _).le.trans n.zero_le))) (by omega))

/-- If none of `ξ`, `Q`, `R` is constant, the Vieta involution in a coordinate of largest
degree lowers the total degree. -/
theorem sum_deg_move_lt (p : SelfPoint L[X]) (h : p.OnSurface) (pos : ∀ j, 0 < p.deg j)
    (i : Fin 3) (hi : ∀ j, p.deg j ≤ p.deg i) : ∑ j, (move i p).deg j < ∑ j, p.deg j := by
  have p0 : 0 < 2 * p.ξ.natDegree := pos 0
  have p1 : 0 < p.Q.natDegree := pos 1
  have p2 : 0 < p.R.natDegree := pos 2
  have i0 : 2 * p.ξ.natDegree ≤ p.deg i := hi 0
  have i1 : p.Q.natDegree ≤ p.deg i := hi 1
  have i2 : p.R.natDegree ≤ p.deg i := hi 2
  have hξ : p.ξ ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  have hQ : p.Q ≠ 0 := ne_zero_of_natDegree_gt p1
  have hR : p.R ≠ 0 := ne_zero_of_natDegree_gt p2
  have hW : p.W ≠ 0 := fun e => mul_ne_zero hQ hR (by rw [← h.1, e]; ring)
  have dW : 2 * p.W.natDegree = p.Q.natDegree + p.R.natDegree := by
    rw [← natDegree_pow, h.1, natDegree_mul hQ hR]
  have e2 : p.ξ * p.W = p.ξ ^ 2 + (p.Q + p.R) - C 2 - p.ξ := by
    rw [map_ofNat]
    linear_combination -h.2
  have hle : (p.ξ * p.W).natDegree ≤ p.deg i :=
    e2 ▸ natDegree_quad_le _ _ _ i0 (natDegree_add_le_of_degree_le i1 i2)
  rw [natDegree_mul hξ hW] at hle
  have small := le_pred_of_total p.deg pos i
    (by change 2 * p.ξ.natDegree + p.Q.natDegree + p.R.natDegree ≤ _; omega)
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  fin_cases i
  · have s1 : p.Q.natDegree ≤ 2 * p.ξ.natDegree - 1 := small 1 (by decide)
    have s2 : p.R.natDegree ≤ 2 * p.ξ.natDegree - 1 := small 2 (by decide)
    have hm := congrArg natDegree (xi_mul_move h)
    have bound : (p.Q + p.R - C 2).natDegree ≤ 2 * p.ξ.natDegree - 1 :=
      (natDegree_sub_le _ _).trans (max_le (natDegree_add_le_of_degree_le s1 s2)
        ((natDegree_C _).le.trans (Nat.zero_le _)))
    rw [map_ofNat] at bound
    change 2 * (move 0 p).ξ.natDegree + p.Q.natDegree + p.R.natDegree <
      2 * p.ξ.natDegree + p.Q.natDegree + p.R.natDegree
    by_cases z : (move 0 p).ξ = 0
    · rw [z, natDegree_zero]
      omega
    · rw [natDegree_mul hξ z] at hm
      omega
  · have s0 : 2 * p.ξ.natDegree ≤ p.Q.natDegree - 1 := small 0 (by decide)
    have s2 : p.R.natDegree ≤ p.Q.natDegree - 1 := small 2 (by decide)
    have hm := congrArg natDegree (Q_mul_move h)
    have bound := natDegree_quad_le p.ξ p.R _ s0 s2
    rw [map_ofNat] at bound
    change 2 * p.ξ.natDegree + (move 1 p).Q.natDegree + p.R.natDegree <
      2 * p.ξ.natDegree + p.Q.natDegree + p.R.natDegree
    by_cases z : (move 1 p).Q = 0
    · rw [z, natDegree_zero]
      omega
    · rw [natDegree_mul hQ z, natDegree_pow] at hm
      omega
  · have s0 : 2 * p.ξ.natDegree ≤ p.R.natDegree - 1 := small 0 (by decide)
    have s1 : p.Q.natDegree ≤ p.R.natDegree - 1 := small 1 (by decide)
    have hm := congrArg natDegree (R_mul_move h)
    have bound := natDegree_quad_le p.ξ p.Q _ s0 s1
    rw [map_ofNat] at bound
    change 2 * p.ξ.natDegree + p.Q.natDegree + (move 2 p).R.natDegree <
      2 * p.ξ.natDegree + p.Q.natDegree + p.R.natDegree
    by_cases z : (move 2 p).R = 0
    · rw [z, natDegree_zero]
      omega
    · rw [natDegree_mul hR z, natDegree_pow] at hm
      omega

/-- With `ξ` constant the point lies on a squared Fricke cubic with a constant coordinate. -/
theorem natDegree_eq_zero_of_xi [IsAlgClosed L] (p : SelfPoint L[X]) (h : p.OnSurface) (a : L)
    (hξ : p.ξ = C a) (h0 : a ≠ 0) (h2 : a ≠ 2) (hm2 : a ≠ -2) (hm1 : a ≠ -1) :
    p.Q.natDegree = 0 ∧ p.R.natDegree = 0 := by
  obtain ⟨e1, e2⟩ := h
  rw [hξ] at e2
  refine natDegree_eq_zero_of_const p.Q p.R (a ^ 2) a ?_ (pow_ne_zero 2 h0) ?_ ?_
  · rw [map_pow]
    linear_combination C a ^ 2 * e1 +
      (2 * C a * p.W + (C a ^ 2 + p.Q + p.R - C a * p.W - 2 - C a)) * e2
  · intro e
    rcases mul_eq_zero.mp (show (a - 2) * (a + 2) = 0 by linear_combination e) with e | e
    · exact h2 (by linear_combination e)
    · exact hm2 (by linear_combination e)
  · intro e
    rcases mul_eq_zero.mp (show (a - 2) * (a + 1) = 0 by linear_combination e) with e | e
    · exact h2 (by linear_combination e)
    · exact hm1 (by linear_combination e)

/-- With `Q` constant, different from `0`, `3`, `4`, the curve is a conic with two points at
infinity. -/
theorem natDegree_eq_zero_of_Q [IsAlgClosed L] (p : SelfPoint L[X]) (h : p.OnSurface) (η : L)
    (hQ : p.Q = C η) (h0 : η ≠ 0) (h3 : η ≠ 3) (h4 : η ≠ 4) :
    p.ξ.natDegree = 0 ∧ p.R.natDegree = 0 ∧ p.W.natDegree = 0 := by
  obtain ⟨e1, e2⟩ := h
  rw [hQ] at e1 e2
  obtain ⟨α, hα⟩ : ∃ α : L, α * α - η * α + η = 0 := by
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_root (C (1 : L) * X ^ 2 + C (-η) * X + C η)
      (by rw [degree_quadratic one_ne_zero]; decide)
    refine ⟨α, ?_⟩
    simp only [IsRoot.def, eval_add, eval_mul, eval_C, eval_pow, eval_X] at hα
    linear_combination hα
  have hδ : (η - 2 * α) * (η - 2 * α) ≠ 0 := by
    have : (η - 2 * α) * (η - 2 * α) = η * (η - 4) := by linear_combination 4 * hα
    rw [this]
    exact mul_ne_zero h0 (sub_ne_zero.mpr h4)
  have hδ' : η - 2 * α ≠ 0 := left_ne_zero_of_mul hδ
  have hα' : C α * C α - C η * C α + C η = 0 := by
    have := congrArg C hα
    simpa only [map_add, map_sub, map_mul, map_zero] using this
  have key : (C (η - 2 * α) * (p.W - C α * p.ξ) + C η) *
      (C (η - 2 * α) * (p.W - C (η - α) * p.ξ) - C η) = C (-η ^ 2 * (η - 3) ^ 2) := by
    simp only [map_sub, map_mul, map_ofNat, map_neg, map_pow]
    linear_combination (4 * p.W ^ 2 - 4 * p.W * C η * p.ξ - 4 * C α ^ 2 * p.ξ ^ 2 +
      4 * C α * C η * p.ξ ^ 2 - C η ^ 2 * p.ξ ^ 2 + 4 * C η * p.ξ ^ 2 - 4 * C η * p.ξ) * hα' +
      (C η ^ 2 - 4 * C η) * e1 + (C η ^ 2 - 4 * C η) * C η * e2
  have hk : -η ^ 2 * (η - 3) ^ 2 ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 h0)) (pow_ne_zero 2 (sub_ne_zero.mpr h3))
  set F := C (η - 2 * α) * (p.W - C α * p.ξ) + C η with hF
  set G := C (η - 2 * α) * (p.W - C (η - α) * p.ξ) - C η with hG
  have hFG : F * G ≠ 0 := key ▸ C_ne_zero.mpr hk
  have deg := congrArg natDegree key
  rw [natDegree_mul (left_ne_zero_of_mul hFG) (right_ne_zero_of_mul hFG), natDegree_C] at deg
  obtain ⟨f, hf⟩ : ∃ f, F = C f := ⟨_, eq_C_of_natDegree_eq_zero (by omega)⟩
  obtain ⟨g, hg⟩ : ∃ g, G = C g := ⟨_, eq_C_of_natDegree_eq_zero (by omega)⟩
  have eξ : C ((η - 2 * α) * (η - 2 * α)) * p.ξ = C (f - g - 2 * η) := by
    simp only [map_sub, map_mul, map_ofNat] at hF hG ⊢
    linear_combination hf - hg - hF + hG
  have dξ := congrArg natDegree eξ
  rw [natDegree_C_mul hδ, natDegree_C] at dξ
  obtain ⟨x, hx⟩ : ∃ x, p.ξ = C x := ⟨_, eq_C_of_natDegree_eq_zero dξ⟩
  have eW : C (η - 2 * α) * p.W = C (f - η + (η - 2 * α) * α * x) := by
    simp only [map_sub, map_add, map_mul, map_ofNat] at hF ⊢
    rw [hx] at hF
    linear_combination hf - hF
  have dW := congrArg natDegree eW
  rw [natDegree_C_mul hδ', natDegree_C] at dW
  have dR := congrArg natDegree e1
  rw [natDegree_pow, dW, natDegree_C_mul h0] at dR
  exact ⟨dξ, dR.symm, dW⟩

/-- Exchange `b` and `ab`. -/
def swap {A : Type*} (p : SelfPoint A) : SelfPoint A := ⟨p.ξ, p.R, p.Q, p.W⟩

theorem natDegree_eq_zero_of_R [IsAlgClosed L] (p : SelfPoint L[X]) (h : p.OnSurface) (η : L)
    (hR : p.R = C η) (h0 : η ≠ 0) (h3 : η ≠ 3) (h4 : η ≠ 4) :
    p.ξ.natDegree = 0 ∧ p.Q.natDegree = 0 ∧ p.W.natDegree = 0 :=
  natDegree_eq_zero_of_Q p.swap
    ⟨by simpa only [swap, mul_comm] using h.1, by simp only [swap]; linear_combination h.2⟩
    η hR h0 h3 h4

/-- The values of a constant coordinate on an affine line of the surface: `ξ ∈ {0, 2, -2, -1}`,
or `Q` or `R` in `{0, 3, 4}`. -/
def Special (p : SelfPoint L) : Prop :=
  (p.ξ = 0 ∨ p.ξ = 2 ∨ p.ξ = -2 ∨ p.ξ = -1) ∨ (p.Q = 0 ∨ p.Q = 3 ∨ p.Q = 4) ∨
    (p.R = 0 ∨ p.R = 3 ∨ p.R = 4)

/-- All four coordinates are constant polynomials. -/
def IsConst (p : SelfPoint L[X]) : Prop := ∃ π : SelfPoint L, p = π.map C

theorem isConst_of_natDegree {p : SelfPoint L[X]} (h : p.OnSurface) (hξ : p.ξ.natDegree = 0)
    (hQ : p.Q.natDegree = 0) (hR : p.R.natDegree = 0) : IsConst p := by
  have hW : p.W.natDegree = 0 := by
    have := congrArg natDegree h.1
    rw [natDegree_pow, eq_C_of_natDegree_eq_zero hQ, eq_C_of_natDegree_eq_zero hR, ← C_mul,
      natDegree_C] at this
    omega
  exact ⟨⟨p.ξ.coeff 0, p.Q.coeff 0, p.R.coeff 0, p.W.coeff 0⟩, SelfPoint.ext
    (eq_C_of_natDegree_eq_zero hξ) (eq_C_of_natDegree_eq_zero hQ) (eq_C_of_natDegree_eq_zero hR)
    (eq_C_of_natDegree_eq_zero hW)⟩

theorem IsConst.move {p : SelfPoint L[X]} (h : IsConst p) (i : Fin 3) :
    IsConst (SelfPoint.move i p) := by
  obtain ⟨π, rfl⟩ := h
  exact ⟨SelfPoint.move i π, (map_move C i π).symm⟩

/-- A polynomial point with a constant special coordinate. -/
def SpecialAt (p : SelfPoint L[X]) : Prop :=
  (∃ a : L, p.ξ = C a ∧ (a = 0 ∨ a = 2 ∨ a = -2 ∨ a = -1)) ∨
    (∃ η : L, p.Q = C η ∧ (η = 0 ∨ η = 3 ∨ η = 4)) ∨
    (∃ η : L, p.R = C η ∧ (η = 0 ∨ η = 3 ∨ η = 4))

theorem SpecialAt.eval {p : SelfPoint L[X]} (h : SpecialAt p) (s : L) :
    Special (p.map (evalRingHom s)) := by
  rcases h with ⟨a, e, h⟩ | ⟨a, e, h⟩ | ⟨a, e, h⟩
  · exact .inl (by simpa only [map, e, coe_evalRingHom, eval_C] using h)
  · exact .inr (.inl (by simpa only [map, e, coe_evalRingHom, eval_C] using h))
  · exact .inr (.inr (by simpa only [map, e, coe_evalRingHom, eval_C] using h))

/-- **Descent on the surface of bar `03`.** A polynomial point is constant, or a word of
Vieta involutions carries it to a point with a constant special coordinate. -/
theorem exists_special [IsAlgClosed L] (n : ℕ) : ∀ p : SelfPoint L[X], p.OnSurface →
    ∑ j, p.deg j ≤ n → (∃ w, SpecialAt (moves w p)) ∨ IsConst p := by
  induction n with
  | zero =>
    intro p h hn
    have z (j) : p.deg j = 0 := Nat.le_zero.mp
      ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans hn)
    have z0 : 2 * p.ξ.natDegree = 0 := z 0
    exact .inr (isConst_of_natDegree h (by omega) (z 1) (z 2))
  | succ n ih =>
    intro p h hn
    by_cases hz : ∃ j, p.deg j = 0
    · obtain ⟨j, hj⟩ := hz
      by_cases hs : SpecialAt p
      · exact .inl ⟨[], hs⟩
      · simp only [SpecialAt, not_or, not_exists, not_and] at hs
        obtain ⟨sξ, sQ, sR⟩ := hs
        fin_cases j
        · have dξ : p.ξ.natDegree = 0 := by
            have : 2 * p.ξ.natDegree = 0 := hj
            omega
          have e := eq_C_of_natDegree_eq_zero dξ
          have := sξ _ e
          obtain ⟨dQ, dR⟩ := natDegree_eq_zero_of_xi p h _ e (by tauto) (by tauto) (by tauto)
            (by tauto)
          exact .inr (isConst_of_natDegree h dξ dQ dR)
        · have e := eq_C_of_natDegree_eq_zero (show p.Q.natDegree = 0 from hj)
          have := sQ _ e
          obtain ⟨dξ, dR, -⟩ := natDegree_eq_zero_of_Q p h _ e (by tauto) (by tauto) (by tauto)
          exact .inr (isConst_of_natDegree h dξ hj dR)
        · have e := eq_C_of_natDegree_eq_zero (show p.R.natDegree = 0 from hj)
          have := sR _ e
          obtain ⟨dξ, dQ, -⟩ := natDegree_eq_zero_of_R p h _ e (by tauto) (by tauto) (by tauto)
          exact .inr (isConst_of_natDegree h dξ dQ hj)
    · have pos (j) : 0 < p.deg j := Nat.pos_of_ne_zero fun e => hz ⟨j, e⟩
      obtain ⟨i, hi⟩ := Finite.exists_max p.deg
      have less := sum_deg_move_lt p h pos i hi
      rcases ih (SelfPoint.move i p) (onSurface_move h i) (by omega) with ⟨w, hw⟩ | hconst
      · exact .inl ⟨w ++ [i], by rwa [moves_append_singleton]⟩
      · exact .inr (by simpa only [move_move] using hconst.move i)

/-- A point no Vieta image of which has a special coordinate. These are countably many
closed conditions on the point; that each is proper on the surface is not proved here. -/
def VeryGeneral (π : SelfPoint L) : Prop := ∀ w, ¬ Special (moves w π)

/-- **No affine line through a very general point of the surface of bar `03`.** -/
theorem constant_of_veryGeneral [IsAlgClosed L] {π : SelfPoint L} (hπ : VeryGeneral π)
    (p : SelfPoint L[X]) (h : p.OnSurface) (s : L) (hs : p.map (evalRingHom s) = π) :
    p = π.map C := by
  rcases exists_special _ p h le_rfl with ⟨w, hw⟩ | ⟨π', rfl⟩
  · have := hw.eval s
    rw [map_moves, hs] at this
    exact (hπ w this).elim
  · rw [← hs]
    ext <;> simp [map]

end Descent

end SelfPoint

end ExoticS4.Spikes.FrickeDescent
