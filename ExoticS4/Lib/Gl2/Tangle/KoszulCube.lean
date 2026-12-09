/- Cycles of a signed cube with an invertible edge (F l.1281–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.KoszulReorder
public import Mathlib.Tactic.LinearCombination

/-!
# Cycles of a signed cube

In a cube of scalars with Koszul signs, a cycle and a cocycle have pairing zero if the weight in
one direction is a unit.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.Koszul
open Finset
open scoped Classical

variable {S : Type*} [Fintype S]

/-- The sign change of an edge at `c` when the degree at `x` increases by one. -/
def crossSign (r : S → S → Prop) (x c : S) : ℤˣ := if r x c then -1 else 1

theorem edgeSign_raise (r : S → S → Prop) {d d' : S → ℤ} {x : S} (hx : d' x = d x + 1)
    (hd : ∀ y, y ≠ x → d' y = d y) (c : S) :
    edgeSign r d' c = crossSign r x c * edgeSign r d c := by
  unfold edgeSign crossSign
  rw [← mul_prod_erase univ _ (mem_univ x), ← mul_prod_erase univ (fun y => if r y c then
    (d y).negOnePow else 1) (mem_univ x), ← mul_assoc]
  congr 1
  · by_cases h : r x c
    · simp [h, hx, Int.negOnePow_succ]
    · simp [h]
  · exact prod_congr rfl fun y hy => by rw [hd y (ne_of_mem_erase hy)]

omit [Fintype S] in
theorem crossSign_mul (r : S → S → Prop) [IsStrictTotalOrder S r] {x y : S} (h : x ≠ y) :
    crossSign r x y * crossSign r y x = -1 := by
  unfold crossSign
  rcases trichotomous_of r x y with g | g | g
  · simp [g, asymm_of r g]
  · exact (h g).elim
  · simp [g, asymm_of r g]

variable {R : Type*} [CommRing R]

/-- The degrees at a vertex of the cube. -/
def cubeDegree (b : S → ℤ) (i : S → Bool) (c : S) : ℤ := b c + (i c).toInt

/-- The signed weight of the edge at `c` from the vertex `i`. -/
def edge (r : S → S → Prop) (b : S → ℤ) (w : S → R) (i : S → Bool) (c : S) : R :=
  ((edgeSign r (cubeDegree b i) c : ℤ) : R) * w c

private theorem sign_update (r : S → S → Prop) (b : S → ℤ) {i : S → Bool} {x : S}
    (hx : i x = false) (c : S) : edgeSign r (cubeDegree b (Function.update i x true)) c =
      crossSign r x c * edgeSign r (cubeDegree b i) c :=
  edgeSign_raise r (by simp [cubeDegree, hx]) (fun y hy => by simp [cubeDegree, hy]) c

/-- The sign of the edge at `a`, in the ring. -/
private def sgn (r : S → S → Prop) (b : S → ℤ) (a : S) (i : S → Bool) : R :=
  ((edgeSign r (cubeDegree b i) a : ℤ) : R)

private theorem sgn_edge (r : S → S → Prop) (b : S → ℤ) (w : S → R) (a : S) (i : S → Bool) :
    w a = sgn r b a i * edge r b w i a := by
  unfold sgn edge
  rcases Int.units_eq_one_or (edgeSign r (cubeDegree b i) a) with h | h <;> simp [h]

private theorem mixed (r : S → S → Prop) [IsStrictTotalOrder S r] (b : S → ℤ) (w : S → R)
    {i : S → Bool} {a c : S} (h : c ≠ a) (ha : i a = false) (hc : i c = false) :
    (sgn r b a (Function.update i c true) : R) * edge r b w (Function.update i a true) c =
      -(sgn r b a i * edge r b w i c) := by
  have hs : ((crossSign r c a : ℤ) : R) * ((crossSign r a c : ℤ) : R) = -1 := by
    rw [← Int.cast_mul, ← Units.val_mul, crossSign_mul r h]
    simp
  unfold sgn edge
  rw [sign_update r b hc, sign_update r b ha]
  push_cast
  linear_combination ((edgeSign r (cubeDegree b i) a : ℤ) : R) *
    ((edgeSign r (cubeDegree b i) c : ℤ) : R) * w c * hs

/-- Change one coordinate of a vertex. -/
private def flip (c : S) : Equiv.Perm (S → Bool) :=
  Function.Involutive.toPerm (fun i => Function.update i c (!i c)) fun i => by simp

omit [Fintype S] in
private theorem flip_false {c : S} {i : S → Bool} (h : i c = false) :
    flip c i = Function.update i c true := by
  change Function.update i c (!i c) = _
  rw [h]
  rfl

omit [Fintype S] in
private theorem flip_true {c : S} {i : S → Bool} (h : i c = true) :
    flip c i = Function.update i c false := by
  change Function.update i c (!i c) = _
  rw [h]
  rfl

private theorem sum_split (a : S) (f : (S → Bool) → R) :
    ∑ i, f i = ∑ i, if i a then 0 else f i + f (Function.update i a true) := by
  have h₁ : ∑ i, f i = ∑ i, (if i a then 0 else f i) + ∑ i, if i a then f i else 0 := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by by_cases h : i a <;> simp [h]
  rw [h₁, ← Equiv.sum_comp (flip a) fun i => if i a then f i else 0, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  cases h : i a
  · simp [flip_false h]
  · simp [flip_true h]

/-- A cycle and a cocycle have pairing zero if one weight is a unit. -/
theorem pairing_eq_zero (r : S → S → Prop) [IsStrictTotalOrder S r] (b : S → ℤ) (w : S → R)
    {a : S} (ha : IsUnit (w a)) (v u : (S → Bool) → R)
    (hv : ∀ j, ∑ c, (if j c then v (Function.update j c false) *
      edge r b w (Function.update j c false) c else 0) = 0)
    (hu : ∀ i, ∑ c, (if i c then 0 else edge r b w i c * u (Function.update i c true)) = 0) :
    ∑ i, v i * u i = 0 := by
  refine ha.mul_right_eq_zero.mp ?_
  -- the other directions of the two relations, at a vertex with first smoothing at `a`
  let F (i : S → Bool) (c : S) : R := if i a = false ∧ c ≠ a ∧ i c = true then
    sgn r b a i * v (Function.update (Function.update i a true) c false) *
      edge r b w (Function.update (Function.update i a true) c false) c * u i else 0
  let G (i : S → Bool) (c : S) : R := if i a = false ∧ c ≠ a ∧ i c = false then
    sgn r b a i * v (Function.update i a true) * edge r b w i c *
      u (Function.update i c true) else 0
  have hFG (c : S) : ∑ i, F i c = -∑ i, G i c := by
    rw [← Equiv.sum_comp (flip c), ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases hc : c = a
    · simp [F, G, hc]
    have hca : a ≠ c := Ne.symm hc
    cases hi : i c
    · cases hia : i a
      · have hm := mixed (R := R) r b w hc hia hi
        have hup : Function.update (Function.update (Function.update i c true) a true) c false =
            Function.update i a true := by
          rw [Function.update_comm hc, Function.update_idem, ← hi]
          funext x
          by_cases hx : x = c
          · subst hx
            simp [hc]
          · simp [hx]
        simp only [F, G, flip_false hi, hup, Function.update_self, Function.update_of_ne hca, hia,
          hi, hc, ne_eq, not_false_eq_true, and_self, ite_true]
        linear_combination v (Function.update i a true) * u (Function.update i c true) * hm
      · simp [F, G, flip_false hi, hia, hca]
    · simp [F, G, flip_true hi, hi]
  have hrow (i : S → Bool) (hi : i a = false) :
      w a * (v i * u i) = -∑ c, F i c := by
    have h := hv (Function.update i a true)
    rw [← add_sum_erase univ _ (mem_univ a)] at h
    have hb : Function.update (Function.update i a true) a false = i := by
      rw [Function.update_idem, ← hi, Function.update_eq_self]
    simp only [Function.update_self, ite_true, hb] at h
    have hF : ∑ c, F i c = sgn r b a i * (∑ c ∈ univ.erase a,
        (if (Function.update i a true) c then
          v (Function.update (Function.update i a true) c false) *
            edge r b w (Function.update (Function.update i a true) c false) c else 0)) * u i := by
      rw [← add_sum_erase univ _ (mem_univ a), mul_sum, sum_mul]
      have h0 : F i a = 0 := by simp [F]
      rw [h0, zero_add]
      refine sum_congr rfl fun c hc => ?_
      have hne := ne_of_mem_erase hc
      cases hic : i c <;> simp [F, hi, hne, hic, mul_assoc]
    rw [hF]
    linear_combination (v i * u i) * sgn_edge r b w a i + sgn r b a i * u i * h
  have hcol (i : S → Bool) (hi : i a = false) :
      w a * (v (Function.update i a true) * u (Function.update i a true)) = -∑ c, G i c := by
    have h := hu i
    rw [← add_sum_erase univ _ (mem_univ a)] at h
    simp only [hi, Bool.false_eq_true, ite_false] at h
    have hG : ∑ c, G i c = sgn r b a i * v (Function.update i a true) * ∑ c ∈ univ.erase a,
        (if i c then 0 else edge r b w i c * u (Function.update i c true)) := by
      rw [← add_sum_erase univ _ (mem_univ a), mul_sum]
      have h0 : G i a = 0 := by simp [G]
      rw [h0, zero_add]
      refine sum_congr rfl fun c hc => ?_
      have hne := ne_of_mem_erase hc
      cases hic : i c <;> simp [G, hi, hne, hic, mul_assoc]
    rw [hG]
    linear_combination (v (Function.update i a true) * u (Function.update i a true)) *
      sgn_edge r b w a i + sgn r b a i * v (Function.update i a true) * h
  have hall : w a * ∑ i, v i * u i = ∑ i, -∑ c, (F i c + G i c) := by
    rw [sum_split a, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    cases hi : i a
    · simp only [Bool.false_eq_true, ite_false]
      rw [mul_add, hrow i hi, hcol i hi, sum_add_distrib, neg_add]
    · simp [F, G, hi]
  rw [hall, sum_neg_distrib, sum_comm]
  simp only [sum_add_distrib, hFG, neg_add_cancel, sum_const_zero, neg_zero]

end ExoticS4.Gl2.Tangle.Koszul
