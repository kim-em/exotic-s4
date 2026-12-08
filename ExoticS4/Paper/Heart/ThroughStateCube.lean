/- Lemma X:11.4 on the stack of γ_(1,2) on γ_(-1,2) (X 6969–7053). -/
import Mathlib

/-!
# The through state lemma on the stack of `γ_(1,2)` on `γ_(-1,2)`

Lemma X:11.4 (X 6969–6987) concerns a stack whose all-through state is `r` parallel essential
circles. Its proof classifies the states of the cube of resolutions that contribute to the
lowest quantum layer (X 7019–7035) and computes the character of that layer from their
signed count (X 7045–7053). This file checks the classification and the count on the stack
of `γ_(1,2)` on `γ_(-1,2)` on the four-holed sphere: eight crossings, and the all-through
state is four parallel copies of `c_C = γ_(0,1)`, so `r = 4` and `P = 1`.

The circles of the 256 states are transcribed from `scripts/through-state-cube.py`, which
traces them with `scripts/four_holed_surfaces.py` (`Cube([((1, 2), 1), ((-1, 2), 1)])`). The
vertex `v` is the state switched at the crossing `c` exactly when `v.testBit c`. A circle is
recorded by its type: `0` contractible; `1, 2, 3, 4` peripheral at `z, y, p, q`; `5, 6, 7, 8`
essential of slope `(0,1)`, `(1,0)`, `(1,1)`, `(-1,1)`. The script also finds, for every
crossing, the annulus between consecutive through circles that its surgery chord spans
(`annulus`), if any: the chords of the crossings `5` and `7` join an outer through circle to
itself around two punctures.

* `through_state`, `opposite_state`: the state `0` is `c_C⁴` and the state `255` is `c_B²`,
  the two extreme layers `A⁸ S_4(c_C)` and `A⁻⁸ S_2(c_B)` of the product in the skein algebra.
* `width_lt`, `annulus_spanned`: the hypotheses of the lemma (X 6977–6980): "every switched
  state has smaller width after discarding contractibles", where the width is the
  intersection number with `c_B`, and "in every annulus between consecutive parallels there
  is a switch whose surgery chord spans the annulus".
* `contractibles_le`: "After `j` surgeries there are at most `j` contractible circles"
  (X 7019–7020).
* `bottom_iff`: **the classification** (X 7024–7035). A state has as many contractible
  circles as switches exactly when its switches are spanning chords in disjoint adjacent
  pairs of through circles: "take disjoint adjacent pairs and a nonempty subset of the
  spanning chords on each".
* `bottom_circles`: in such a state, "The remaining parallels and peripherals stay in place":
  the other circles are the `4 - 2 i` through circles outside the `i` pairs.
* `euler`: **the signed count** (X 7045–7049). The states of the lowest layer with `i` pairs
  have total sign `1, -3, 1` for `i = 0, 1, 2`: the character of the layer is
  `v⁴ - 3 v² + 1`, the character of `∇(4)`.
* `euler_sign`: "For a chosen pair with `m ≥ 1` available chords its total Euler sign is
  `Σ_{a=1}^m (-1)^a (m choose a) = -1`" (X 7045–7046), for every `m`.

The statements above are about the transcribed table. They do not use the differential of
the cube. The last step of the count holds for every `r`:

* `throughChar_add_two`, `throughChar_eq_S`: the sum
  `Σ_i (-1)^i (r - i choose i) v^{r - 2i}` satisfies `C_r = v C_{r-1} - C_{r-2}`, so it is the
  character of `∇(r)` (X 7049–7053).
-/

namespace ExoticS4.PageTrace.ThroughState

/-- The circles of the 256 states, by type. -/
def table : Array (List ℕ) := #[
  [5, 5, 5, 5], [0, 5, 5], [0, 5, 5], [0, 0, 5, 5],
  [0, 5, 5], [0, 0], [0, 0], [0, 0, 0],
  [0, 5, 5], [0, 0], [0, 0], [0, 0, 0],
  [0, 0, 5, 5], [0, 0, 0], [0, 0, 0], [0, 0, 0, 0],
  [0, 5, 5], [5, 5], [5, 5], [0, 5, 5],
  [5, 5], [0], [0], [0, 0],
  [5, 5], [0], [0], [0, 0],
  [0, 5, 5], [0, 0], [0, 0], [0, 0, 0],
  [2, 4, 5, 5, 5], [0, 2, 4, 5], [0, 2, 4, 5], [0, 0, 2, 4, 5],
  [4, 4, 5, 5], [0, 4, 4], [0, 4, 4], [0, 0, 4, 4],
  [2, 2, 5, 5], [0, 2, 2], [0, 2, 2], [0, 0, 2, 2],
  [0, 5, 5], [0, 0], [0, 0], [0, 0, 0],
  [0, 2, 4, 5], [2, 4, 5], [2, 4, 5], [0, 2, 4, 5],
  [2, 4, 5], [4, 4], [4, 4], [0, 4, 4],
  [2, 4, 5], [2, 2], [2, 2], [0, 2, 2],
  [5, 5], [0], [0], [0, 0],
  [0, 5, 5], [5, 5], [5, 5], [0, 5, 5],
  [5, 5], [0], [0], [0, 0],
  [5, 5], [0], [0], [0, 0],
  [0, 5, 5], [0, 0], [0, 0], [0, 0, 0],
  [0, 0, 5, 5], [0, 5, 5], [0, 5, 5], [5, 5],
  [0, 5, 5], [0, 0], [5, 5], [0],
  [0, 5, 5], [5, 5], [0, 0], [0],
  [5, 5], [0], [0], [0, 0],
  [0, 2, 4, 5], [2, 4, 5], [2, 4, 5], [0, 2, 4, 5],
  [2, 4, 5], [4, 4], [4, 4], [0, 4, 4],
  [2, 4, 5], [2, 2], [2, 2], [0, 2, 2],
  [5, 5], [0], [0], [0, 0],
  [0, 0, 2, 4, 5], [0, 2, 4, 5], [0, 2, 4, 5], [2, 4, 5],
  [0, 2, 4, 5], [0, 4, 4], [2, 4, 5], [4, 4],
  [0, 2, 4, 5], [2, 4, 5], [0, 2, 2], [2, 2],
  [2, 4, 5], [4, 4], [2, 2], [0],
  [1, 3, 5, 5, 5], [3, 3, 5, 5], [1, 1, 5, 5], [0, 5, 5],
  [0, 1, 3, 5], [0, 3, 3], [0, 1, 1], [0, 0],
  [0, 1, 3, 5], [0, 3, 3], [0, 1, 1], [0, 0],
  [0, 0, 1, 3, 5], [0, 0, 3, 3], [0, 0, 1, 1], [0, 0, 0],
  [0, 1, 3, 5], [1, 3, 5], [1, 3, 5], [5, 5],
  [1, 3, 5], [3, 3], [1, 1], [0],
  [1, 3, 5], [3, 3], [1, 1], [0],
  [0, 1, 3, 5], [0, 3, 3], [0, 1, 1], [0, 0],
  [1, 2, 3, 4, 5, 5], [2, 3, 3, 4, 5], [1, 1, 2, 4, 5], [0, 2, 4, 5],
  [1, 3, 4, 4, 5], [3, 3, 4, 4], [1, 1, 4, 4], [0, 4, 4],
  [1, 2, 2, 3, 5], [2, 2, 3, 3], [1, 1, 2, 2], [0, 2, 2],
  [0, 1, 3, 5], [0, 3, 3], [0, 1, 1], [0, 0],
  [0, 1, 2, 3, 4], [1, 2, 3, 4], [1, 2, 3, 4], [2, 4, 5],
  [1, 2, 3, 4], [3, 4, 6], [1, 4, 7], [4, 4],
  [1, 2, 3, 4], [2, 3, 8], [1, 2, 6], [2, 2],
  [1, 3, 5], [3, 3], [1, 1], [0],
  [0, 1, 3, 5], [1, 3, 5], [1, 3, 5], [5, 5],
  [1, 3, 5], [3, 3], [1, 1], [0],
  [1, 3, 5], [3, 3], [1, 1], [0],
  [0, 1, 3, 5], [0, 3, 3], [0, 1, 1], [0, 0],
  [0, 0, 1, 3, 5], [0, 1, 3, 5], [0, 1, 3, 5], [1, 3, 5],
  [0, 1, 3, 5], [0, 3, 3], [1, 3, 5], [3, 3],
  [0, 1, 3, 5], [1, 3, 5], [0, 1, 1], [1, 1],
  [1, 3, 5], [3, 3], [1, 1], [0],
  [0, 1, 2, 3, 4], [1, 2, 3, 4], [1, 2, 3, 4], [2, 4, 5],
  [1, 2, 3, 4], [3, 4, 6], [1, 4, 8], [4, 4],
  [1, 2, 3, 4], [2, 3, 7], [1, 2, 6], [2, 2],
  [1, 3, 5], [3, 3], [1, 1], [0],
  [0, 0, 1, 2, 3, 4], [0, 1, 2, 3, 4], [0, 1, 2, 3, 4], [1, 2, 3, 4],
  [0, 1, 2, 3, 4], [0, 3, 4, 6], [1, 2, 3, 4], [3, 4, 6],
  [0, 1, 2, 3, 4], [1, 2, 3, 4], [0, 1, 2, 6], [1, 2, 6],
  [1, 2, 3, 4], [3, 4, 6], [1, 2, 6], [6, 6]
]

/-- The annulus between the through circles `i` and `i + 1` spanned by the surgery chord of a
crossing, if any. -/
def annulus : List (Option ℕ) := [some 0, some 0, some 2, some 2, some 1, none, some 1, none]

/-- The circles of a state. -/
def circles (v : ℕ) : List ℕ := table.getD v []

/-- The number of switches of a state. -/
def switches (v : ℕ) : ℕ := ((List.range 8).filter v.testBit).length

/-- The number of contractible circles of a state. -/
def contractibles (v : ℕ) : ℕ := (circles v).count 0

/-- The intersection number of a state with `c_B = γ_(1,0)`, after discarding contractibles:
two for each circle of slope `(0,1)`, `(1,1)` or `(-1,1)`. -/
def width (v : ℕ) : ℕ := 2 * (circles v).countP fun t => t = 5 || t = 7 || t = 8

/-- The annulus `i` contains a switched chord. -/
def used (v i : ℕ) : Bool :=
  (List.range 8).any fun c => v.testBit c && annulus.getD c none == some i

/-- Every switched chord spans an annulus. -/
def spanning (v : ℕ) : Bool :=
  (List.range 8).all fun c => !v.testBit c || (annulus.getD c none).isSome

/-- The switched chords span annuli of disjoint adjacent pairs of through circles: the
annulus `i` lies between the circles `i` and `i + 1`, so consecutive annuli share a circle. -/
def admissible (v : ℕ) : Bool :=
  spanning v && !(used v 0 && used v 1) && !(used v 1 && used v 2)

/-- The number of pairs of through circles joined in a state. -/
def pairs (v : ℕ) : ℕ := ((List.range 3).filter (used v)).length

/-- The all-through state is four parallel copies of `c_C`. -/
theorem through_state : circles 0 = [5, 5, 5, 5] := by decide +kernel

/-- The opposite state is two parallel copies of `c_B`. -/
theorem opposite_state : circles 255 = [6, 6] := by decide +kernel

/-- Every switched state has smaller width (X 6979–6980). -/
theorem width_lt : ∀ v ∈ List.range 256, v ≠ 0 → width v < 8 := by decide +kernel

/-- Every annulus between consecutive through circles is spanned by a chord (X 6978–6979). -/
theorem annulus_spanned : ∀ i ∈ List.range 3, some i ∈ annulus := by decide

/-- "After `j` surgeries there are at most `j` contractible circles" (X 7019–7020). -/
theorem contractibles_le : ∀ v ∈ List.range 256, contractibles v ≤ switches v := by
  decide +kernel

/-- **The states of the lowest quantum layer** (X 7024–7035): the states with as many
contractible circles as switches are those whose switches are spanning chords in disjoint
adjacent pairs. -/
theorem bottom_iff : ∀ v ∈ List.range 256,
    (contractibles v = switches v ↔ admissible v = true) := by
  decide +kernel

/-- In a state of the lowest layer the circles are the contractible ones and the through
circles outside the pairs (X 7034–7035). -/
theorem bottom_circles : ∀ v ∈ List.range 256, admissible v = true →
    circles v = List.replicate (switches v) 0 ++ List.replicate (4 - 2 * pairs v) 5 := by
  decide +kernel

/-- **The signed count of the lowest layer** (X 7045–7049): `1, -3, 1` for zero, one and two
pairs, the coefficients of the character `v⁴ - 3 v² + 1` of `∇(4)`. -/
theorem euler : ∀ i ∈ List.range 3,
    (((List.range 256).filter fun v => admissible v && pairs v == i).map
      fun v => (-1 : ℤ) ^ switches v).sum = [1, -3, 1].getD i 0 := by
  decide +kernel

/-- The total Euler sign of the nonempty sets of chords in one annulus (X 7045–7046). -/
theorem euler_sign (m : ℕ) (hm : 1 ≤ m) :
    ∑ a ∈ Finset.range m, (-1 : ℤ) ^ (a + 1) * (m.choose (a + 1) : ℤ) = -1 := by
  have h := Int.alternating_sum_range_choose (n := m)
  rw [Finset.sum_range_succ'] at h
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, show m ≠ 0 by omega,
    ↓reduceIte] at h
  linarith

open Polynomial

/-- The contribution of the choices of `i` disjoint adjacent pairs among `r` parallels to the
character of the lowest layer: `(-1)^i (r - i choose i) v^{r - 2i}` (X 7046–7049). -/
noncomputable def throughTerm (r i : ℕ) : ℤ[X] :=
  C ((-1 : ℤ) ^ i * ((r - i).choose i : ℤ)) * X ^ (r - 2 * i)

/-- The character of the lowest layer on the first factor, divided by `dim P` (X 7049):
`Σ_i (-1)^i (r - i choose i) v^{r - 2i}`. -/
noncomputable def throughChar (r : ℕ) : ℤ[X] := ∑ i ∈ Finset.range (r + 1), throughTerm r i

theorem throughTerm_succ (r i : ℕ) :
    throughTerm (r + 2) (i + 1) = X * throughTerm (r + 1) (i + 1) - throughTerm r i := by
  unfold throughTerm
  by_cases hi : i ≤ r
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
    have e1 : i + j + 2 - (i + 1) = j + 1 := by omega
    have e2 : i + j + 1 - (i + 1) = j := by omega
    have e3 : i + j - i = j := by omega
    rw [e1, e2, e3, Nat.choose_succ_succ]
    by_cases hj : j ≤ i
    · have e4 : i + j + 2 - 2 * (i + 1) = i + j - 2 * i := by omega
      rw [e4, Nat.choose_eq_zero_of_lt (show j < i + 1 by omega)]
      simp only [add_zero, Nat.cast_zero, mul_zero, map_zero, zero_mul, zero_sub, pow_succ,
        mul_neg, mul_one, neg_mul, map_neg]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show i + 1 ≤ j by omega)
      have e4 : i + (i + 1 + m) + 2 - 2 * (i + 1) = m + 1 := by omega
      have e5 : i + (i + 1 + m) + 1 - 2 * (i + 1) = m := by omega
      have e6 : i + (i + 1 + m) - 2 * i = m + 1 := by omega
      rw [e4, e5, e6]
      simp only [Nat.cast_add, map_mul, map_add, map_pow, map_neg, map_one, pow_succ]
      ring
  · have e1 : r + 2 - (i + 1) = 0 := by omega
    have e2 : r + 1 - (i + 1) = 0 := by omega
    have e3 : r - i = 0 := by omega
    rw [e1, e2, e3, Nat.choose_zero_succ, Nat.choose_eq_zero_of_lt (show 0 < i by omega)]
    simp

/-- "The sum satisfies […] `C_r = v C_{r-1} - C_{r-2}`" (X 7053). -/
theorem throughChar_add_two (r : ℕ) :
    throughChar (r + 2) = X * throughChar (r + 1) - throughChar r := by
  have h0 : throughTerm (r + 2) 0 = X * throughTerm (r + 1) 0 := by
    simp [throughTerm, pow_succ, mul_comm]
  have h1 : throughTerm (r + 1) (r + 2) = 0 := by
    simp [throughTerm, show r + 1 - (r + 2) = 0 by omega]
  have h2 : throughTerm r (r + 1) = 0 := by
    simp [throughTerm, show r - (r + 1) = 0 by omega]
  have e1 : ∑ i ∈ Finset.range (r + 1 + 1), throughTerm (r + 1) i =
      ∑ i ∈ Finset.range (r + 2), throughTerm (r + 1) (i + 1) + throughTerm (r + 1) 0 := by
    rw [← Finset.sum_range_succ' (fun i => throughTerm (r + 1) i) (r + 2),
      Finset.sum_range_succ _ (r + 2), h1, add_zero]
  have e2 : ∑ i ∈ Finset.range (r + 1), throughTerm r i =
      ∑ i ∈ Finset.range (r + 2), throughTerm r i := by
    rw [Finset.sum_range_succ _ (r + 1), h2, add_zero]
  unfold throughChar
  rw [e1, e2, Finset.sum_range_succ' _ (r + 2), h0]
  simp only [throughTerm_succ, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-- **The character of the lowest layer is the character of `∇(r)`** (X 7049–7053): "The sum
satisfies `C_0 = 1`, `C_1 = v`, `C_r = v C_{r-1} - C_{r-2}`, so is the character of `∇(r)`."
`Polynomial.Chebyshev.S` is the Chebyshev polynomial of the second kind in `v / 2`, the
character of the symmetric power in `v = ch V`. -/
theorem throughChar_eq_S (r : ℕ) : throughChar r = Chebyshev.S ℤ r := by
  induction r using Nat.twoStepInduction with
  | zero => simp [throughChar, throughTerm]
  | one => simp [throughChar, throughTerm, Finset.sum_range_succ]
  | more r ih0 ih1 =>
    rw [throughChar_add_two, ih1, ih0]
    push_cast
    exact (Chebyshev.S_add_two ℤ r).symm

/-- For `r = 4` the character is `v⁴ - 3 v² + 1`, with the coefficients of `euler`. -/
theorem throughChar_four : throughChar 4 = X ^ 4 - 3 * X ^ 2 + 1 := by
  simp [throughChar, throughTerm, Finset.sum_range_succ, Nat.choose]
  ring

end ExoticS4.PageTrace.ThroughState
