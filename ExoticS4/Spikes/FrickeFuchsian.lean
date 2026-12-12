import ExoticS4.Spikes.ProductBarAffine
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Very general points of the squared character surfaces over an ordered field

The hypotheses of `FrickeDescent.constant_of_veryGeneral` and
`SelfPoint.constant_of_veryGeneral` exclude countably many curves. Over an ordered field
they hold on an explicit region. If `x, y, z > 2` and the commutator trace
`c = x² + y² + z² - xyz - 2` is less than `-2`, each Vieta involution replaces a coordinate
by one which is again greater than `2`: for `z' = xy - z`,

`(z - 2)(z' - 2) = (x - y)² + 2 - c > 0`.

Squared traces therefore stay above `4`, and `2 + c < 0`. This is the region of holonomies
of hyperbolic one-holed tori, on which every simple closed curve is hyperbolic.
-/

namespace ExoticS4.Spikes.FrickeDescent

section Ordered

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem other_zero {A : Type*} [CommRing A] (v : Fin 3 → A) : other 0 v = v 1 * v 2 := by
  have : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
  simp [other, this]

theorem other_one {A : Type*} [CommRing A] (v : Fin 3 → A) : other 1 v = v 0 * v 2 := by
  have : (Finset.univ.erase (1 : Fin 3)) = {0, 2} := by decide
  simp [other, this]

theorem other_two {A : Type*} [CommRing A] (v : Fin 3 → A) : other 2 v = v 0 * v 1 := by
  have : (Finset.univ.erase (2 : Fin 3)) = {0, 1} := by decide
  simp [other, this]

/-- The region of squared traces of hyperbolic one-holed tori on `Σ_c`. -/
def Fuchsian (c : K) (v : Fin 3 → K) : Prop :=
  ∃ x y z : K, 2 < x ∧ 2 < y ∧ 2 < z ∧ x ^ 2 + y ^ 2 + z ^ 2 - x * y * z - 2 = c ∧
    v = ![x ^ 2, y ^ 2, z ^ 2]

theorem two_lt_of_mul_pos {z z' : K} (hz : 2 < z) (h : 0 < (z - 2) * (z' - 2)) : 2 < z' := by
  have := (pos_iff_pos_of_mul_pos h).mp (sub_pos.mpr hz)
  linarith

theorem Fuchsian.move {c : K} (hc : c < -2) {v : Fin 3 → K} (h : Fuchsian c v) (i : Fin 3) :
    Fuchsian c (move c i v) := by
  obtain ⟨x, y, z, hx, hy, hz, hκ, rfl⟩ := h
  have hS : tripleTrace c ![x ^ 2, y ^ 2, z ^ 2] = x * y * z := by
    have e : tripleTrace c ![x ^ 2, y ^ 2, z ^ 2] = x ^ 2 + y ^ 2 + z ^ 2 - 2 - c := by
      simp [tripleTrace, Fin.sum_univ_three]
    rw [e]
    linear_combination hκ
  fin_cases i
  · refine ⟨y * z - x, y, z, two_lt_of_mul_pos hx ?_, hy, hz, by linear_combination hκ, ?_⟩
    · nlinarith [sq_nonneg (y - z)]
    · funext j
      fin_cases j
      · have e : FrickeDescent.move c 0 ![x ^ 2, y ^ 2, z ^ 2] 0 =
            y ^ 2 * z ^ 2 - 2 * (x * y * z) + x ^ 2 := by
          rw [move_self, other_zero, hS]
          simp
        exact e.trans (by simp; ring)
      · exact move_of_ne c (by decide) _
      · exact move_of_ne c (by decide) _
  · refine ⟨x, x * z - y, z, hx, two_lt_of_mul_pos hy ?_, hz, by linear_combination hκ, ?_⟩
    · nlinarith [sq_nonneg (x - z)]
    · funext j
      fin_cases j
      · exact move_of_ne c (by decide) _
      · have e : FrickeDescent.move c 1 ![x ^ 2, y ^ 2, z ^ 2] 1 =
            x ^ 2 * z ^ 2 - 2 * (x * y * z) + y ^ 2 := by
          rw [move_self, other_one, hS]
          simp
        exact e.trans (by simp; ring)
      · exact move_of_ne c (by decide) _
  · refine ⟨x, y, x * y - z, hx, hy, two_lt_of_mul_pos hz ?_, by linear_combination hκ, ?_⟩
    · nlinarith [sq_nonneg (x - y)]
    · funext j
      fin_cases j
      · exact move_of_ne c (by decide) _
      · exact move_of_ne c (by decide) _
      · have e : FrickeDescent.move c 2 ![x ^ 2, y ^ 2, z ^ 2] 2 =
            x ^ 2 * y ^ 2 - 2 * (x * y * z) + z ^ 2 := by
          rw [move_self, other_two, hS]
          simp
        exact e.trans (by simp; ring)

omit [IsStrictOrderedRing K] in
theorem Fuchsian.onSurface {c : K} {v : Fin 3 → K} (h : Fuchsian c v) : OnSurface c v := by
  obtain ⟨x, y, z, -, -, -, hκ, rfl⟩ := h
  rw [onSurface_three, ← hκ]
  ring

theorem Fuchsian.not_special {c : K} (hc : c < -2) {v : Fin 3 → K} (h : Fuchsian c v)
    (j : Fin 3) : ¬ Special c (v j) := by
  obtain ⟨x, y, z, hx, hy, hz, -, rfl⟩ := h
  have big (u : K) (hu : 2 < u) : 4 < u ^ 2 := by nlinarith
  have key (u : K) (hu : 2 < u) : ¬ Special c (u ^ 2) := by
    have := big u hu
    rintro (e | e | e) <;> linarith
  fin_cases j
  · exact key x hx
  · exact key y hy
  · exact key z hz

/-- Every point of the region of hyperbolic one-holed tori is very general. -/
theorem Fuchsian.veryGeneral {c : K} (hc : c < -2) {v : Fin 3 → K} (h : Fuchsian c v) :
    VeryGeneral c v := by
  have all (w : List (Fin 3)) : Fuchsian c (moves c w v) := by
    induction w with
    | nil => exact h
    | cons i w ih => exact ih.move hc i
  exact fun w j => (all w).not_special hc j

/-- A point of the region lies on no other cubic `Σ_{-c}`. -/
theorem Fuchsian.not_onSurface_neg {c : K} (hc : c < -2) {v : Fin 3 → K} (h : Fuchsian c v) :
    ¬ OnSurface (-c) v := by
  intro h'
  have h0 := h.onSurface
  obtain ⟨x, y, z, hx, hy, hz, -, rfl⟩ := h
  rw [onSurface_three] at h0 h'
  have e : c * (x ^ 2 + y ^ 2 + z ^ 2 - 2) = 0 := by linear_combination (h' - h0) / 4
  rcases mul_eq_zero.mp e with e | e
  · linarith
  · nlinarith

namespace SelfPoint

/-- The region of hyperbolic characters on the surface of bar `03`: the trace `x` of `a` and
of the commutator is less than `-2`, and the traces of `b` and `ab` exceed `2` in absolute
value. -/
def Fuchsian (π : SelfPoint K) : Prop :=
  ∃ x y z : K, x < -2 ∧ 4 < y ^ 2 ∧ 4 < z ^ 2 ∧ x ^ 2 + y ^ 2 + z ^ 2 - x * y * z - 2 = x ∧
    π = ⟨x, y ^ 2, z ^ 2, y * z⟩

theorem four_lt_sq_of_mul_pos {y y' : K} (hy : 4 < y ^ 2) (h1 : 0 < (y - 2) * (y' - 2))
    (h2 : 0 < (y + 2) * (y' + 2)) : 4 < y' ^ 2 := by
  rcases lt_or_ge 0 y with p | p
  · have : 2 < y := by nlinarith
    have := (pos_iff_pos_of_mul_pos h1).mp (by linarith)
    nlinarith
  · have : y < -2 := by nlinarith
    have := (neg_iff_neg_of_mul_pos h2).mp (by linarith)
    nlinarith

theorem Fuchsian.move {π : SelfPoint K} (h : Fuchsian π) (i : Fin 3) :
    Fuchsian (SelfPoint.move i π) := by
  obtain ⟨x, y, z, hx, hy, hz, hκ, rfl⟩ := h
  fin_cases i
  · refine ⟨y * z + 1 - x, y, z, ?_, hy, hz, by linear_combination hκ, ?_⟩
    · have : 0 < (x + 2) * (y * z + 1 - x + 2) := by nlinarith [sq_nonneg (y + z)]
      have := (neg_iff_neg_of_mul_pos this).mp (by linarith)
      linarith
    · simp only [SelfPoint.move]
  · refine ⟨x, x * z - y, z, hx, four_lt_sq_of_mul_pos hy ?_ ?_, hz, by linear_combination hκ, ?_⟩
    · nlinarith [sq_nonneg (x - z)]
    · nlinarith [sq_nonneg (x + z)]
    · simp only [SelfPoint.move]
      ext <;> ring
  · refine ⟨x, y, x * y - z, hx, hy, four_lt_sq_of_mul_pos hz ?_ ?_, by linear_combination hκ, ?_⟩
    · nlinarith [sq_nonneg (x - y)]
    · nlinarith [sq_nonneg (x + y)]
    · simp only [SelfPoint.move]
      ext <;> ring

theorem Fuchsian.not_special {π : SelfPoint K} (h : Fuchsian π) : ¬ Special π := by
  obtain ⟨x, y, z, hx, hy, hz, -, rfl⟩ := h
  rintro ((e | e | e | e) | (e | e | e) | (e | e | e)) <;> simp only at e <;> linarith

/-- Every point of the hyperbolic region of the surface of bar `03` is very general. -/
theorem Fuchsian.veryGeneral {π : SelfPoint K} (h : Fuchsian π) : VeryGeneral π := by
  have all (w : List (Fin 3)) : Fuchsian (moves w π) := by
    induction w with
    | nil => exact h
    | cons i w ih => exact ih.move i
  exact fun w => (all w).not_special

end SelfPoint

end Ordered

end ExoticS4.Spikes.FrickeDescent
