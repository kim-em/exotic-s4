import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Linarith

/-!
# The combined degree of a basis word of the cut complex (paper X, lines 4041-4057)

In the proof of Proposition 7.2 of "Exotic four-spheres detected by Khovanov homology", a basis
word of the cut complex with total bar length `r` has `h = -r` and
`δ = (N/2 - c) + 2d + ∑ (deg_q a_i - 1)`, where `N` counts strand intervals, `c` vertex circles,
`d` their dots, and `a_i` are the reduced arc letters.  The paper notes that each circle uses at
least two intervals and each reduced letter has quantum degree at least one, and concludes that
`δ ≥ 0`, and that a word with `δ = 0` has only undotted two-interval circles and only letters of
degree one.

We record this arithmetic.  It is what justifies the definition of `Spine.Word` in `CutWords.lean`
as the type of basis words of combined degree zero.  To avoid halves we work with `2δ`.
-/

namespace ExoticS4.PlanarHom

/-- If every entry of a list is at least `a`, then the sum is at least `a` times the length, with
equality exactly when every entry equals `a`. -/
theorem sum_sub_length_mul (a : ℤ) (l : List ℤ) (hl : ∀ x ∈ l, a ≤ x) :
    0 ≤ l.sum - a * l.length ∧ (l.sum - a * l.length = 0 ↔ ∀ x ∈ l, x = a) := by
  induction l with
  | nil => simp
  | cons x t ih =>
    have hx : a ≤ x := hl x List.mem_cons_self
    obtain ⟨h0, h1⟩ := ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
    simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, List.forall_mem_cons]
    refine ⟨by linarith, ⟨fun h => ⟨by linarith, h1.1 (by linarith)⟩, fun h => ?_⟩⟩
    have := h1.2 h.2
    linarith [h.1]

/-- Twice the combined degree `δ` of a basis word of the cut complex (paper lines 4041-4045):
`sizes` lists the numbers of strand intervals on the vertex circles, `dots` is the number of
dots, and `degs` lists the quantum degrees of the reduced arc letters. -/
def twiceDelta (sizes : List ℤ) (dots : ℕ) (degs : List ℤ) : ℤ :=
  (sizes.sum - 2 * sizes.length) + 4 * dots + 2 * (degs.sum - 1 * degs.length)

/-- **Support bound on chains** (paper lines 4052-4055): `δ ≥ 0` when every circle uses at least
two intervals and every reduced letter has quantum degree at least one. -/
theorem twiceDelta_nonneg (sizes : List ℤ) (dots : ℕ) (degs : List ℤ)
    (hs : ∀ n ∈ sizes, 2 ≤ n) (hg : ∀ g ∈ degs, 1 ≤ g) : 0 ≤ twiceDelta sizes dots degs := by
  have h1 := (sum_sub_length_mul 2 sizes hs).1
  have h2 := (sum_sub_length_mul 1 degs hg).1
  have h3 : (0 : ℤ) ≤ dots := Nat.cast_nonneg _
  unfold twiceDelta
  linarith

/-- **Words of combined degree zero** (paper lines 4055-4057): `δ = 0` exactly when every circle
is an undotted digon and every letter has degree one. -/
theorem twiceDelta_eq_zero_iff (sizes : List ℤ) (dots : ℕ) (degs : List ℤ)
    (hs : ∀ n ∈ sizes, 2 ≤ n) (hg : ∀ g ∈ degs, 1 ≤ g) :
    twiceDelta sizes dots degs = 0 ↔
      (∀ n ∈ sizes, n = 2) ∧ dots = 0 ∧ ∀ g ∈ degs, g = 1 := by
  obtain ⟨h1, h1'⟩ := sum_sub_length_mul 2 sizes hs
  obtain ⟨h2, h2'⟩ := sum_sub_length_mul 1 degs hg
  have h3 : (0 : ℤ) ≤ dots := Nat.cast_nonneg _
  unfold twiceDelta
  constructor
  · intro h
    refine ⟨h1'.1 (by linarith), ?_, h2'.1 (by linarith)⟩
    have : (dots : ℤ) = 0 := by linarith
    exact_mod_cast this
  · rintro ⟨ha, rfl, hc⟩
    have := h1'.2 ha
    have := h2'.2 hc
    simp only [Nat.cast_zero]
    linarith

end ExoticS4.PlanarHom
