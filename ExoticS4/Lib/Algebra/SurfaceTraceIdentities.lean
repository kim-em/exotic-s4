/-
Surface trace identities for `SL₂` over a commutative ring: the Fricke relation,
polarization/triple-trace identity, pair-of-pants factorization, punctured-torus quadratic,
discriminant, shifted trace, Galois norm, reducible specialization, peripheral sign-flip
symmetries, and `SL₂`-conjugation invariance.
-/
module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-!
# Surface trace identities for `SL₂`

Blueprint `blueprint/notes-C-sec8-10.md`, §C.1 and §A §8.6 / Lemma 10.1
(Paper X l. 5505–5519, 6105–6129).

For `A, B : Matrix.SpecialLinearGroup (Fin 2) R` over any commutative ring `R`, set

* `a = tr A`, `b = tr B`, `c = tr (A * B)`, `d = tr (A * B * A⁻¹ * B⁻¹)`,
* `x = a ^ 2`, `y = b ^ 2`, `w = c ^ 2`, `z = a * b * c`,
* `Z = 2 * c - a * b = tr (A * B) - tr (A * B⁻¹)`.

We establish the self-contained algebraic identities governing the `SL₂` character varieties of
the pair of pants and the once-punctured torus:

1. **Core `SL₂` trace & Fricke identities**: `tr_inv`, `tr_mul_comm`, `tr_mul_inv`,
   `tr_mul_add_tr_mul_inv`, `fricke_relation`, `tr_commutator_sub_two`,
   `tr_mul_mul_tr_mul_inv`, and `two_mul_trace_triple` (`2 a b c = a² b² + c² - tr(A B⁻¹)²`).
2. **Pair-of-pants identities**: `pants_triple_sq` (`z² = x y w`) and
   `pants_reducible_factorization` (`(x + y + w - 4)² - x y w = (d - 2) (x + y + w + z - 4)`).
3. **Punctured-torus quadratic**: `puncturedTorus_quadratic`
   (`z² - x y z + x y (x + y - 2 - d) = 0`).
4. **Punctured-torus discriminant**: `puncturedTorus_discriminant`
   (`(2 z - x y)² = x y ((x - 4) (y - 4) + 4 (d - 2))`).
5. **Shifted trace and Galois norm**: `shiftedTr_eq_sub`, `shiftedTrace_sq`
   (`Z² = (x - 4) (y - 4) + 4 (d - 2)`), `puncturedTorus_norm`, and `puncturedTorus_norm_SL2`.
6. **Specializations and symmetries**: commutator-trace-2 and commuting specializations,
   peripheral sign-flip symmetries (`A ↦ -A`, `B ↦ -B`), swap/inversion symmetries, and
   `SL₂`-conjugation invariance of all nine invariants `(a, b, c, d, x, y, w, z, Z)`.
-/

@[expose] public section

open Matrix

namespace ExoticS4.SurfaceTraceIdentities

variable {R : Type*} [CommRing R]

local notation "SL₂" => Matrix.SpecialLinearGroup (Fin 2)
local notation "Mat₂" => Matrix (Fin 2) (Fin 2)

/-! ### Definitions of surface trace invariants -/

/-- The matrix trace `tr A` of an element `A ∈ SL₂(R)`. -/
abbrev tr (A : SL₂ R) : R := A.val.trace

/-- The squared trace `sqTr A = (tr A)²` of an element `A ∈ SL₂(R)`. -/
abbrev sqTr (A : SL₂ R) : R := tr A ^ 2

/-- The triple trace `z = tr A * tr B * tr (A * B)` of a pair `(A, B)` in `SL₂(R)`. -/
abbrev tripleTr (A B : SL₂ R) : R := tr A * tr B * tr (A * B)

/-- The shifted product trace `Z = 2 * tr (A * B) - tr A * tr B` of a pair `(A, B)` in `SL₂(R)`. -/
abbrev shiftedTr (A B : SL₂ R) : R := 2 * tr (A * B) - tr A * tr B

/-! ### Section 1: Core `SL₂` trace identities and the Fricke relation -/

section Core

variable (A B : SL₂ R)

/-- In `SL₂(R)`, the inverse of `A` is `(tr A) I - A`. -/
theorem coe_inv_eq : (A⁻¹).val = tr A • (1 : Mat₂ R) - A.val := by
  rw [SpecialLinearGroup.coe_inv]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two, Matrix.trace_fin_two]

private theorem mul_self_aux (M : Mat₂ R) :
    M * M = M.trace • M - M.det • (1 : Mat₂ R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two] <;> ring

/-- Cayley–Hamilton in `SL₂(R)`: `A² = (tr A) A - I`. -/
theorem coe_mul_self : A.val * A.val = tr A • A.val - (1 : Mat₂ R) := by
  simpa [tr, A.det_coe] using mul_self_aux A.val

/-- The trace of the identity matrix in `SL₂(R)` is `2`. -/
theorem tr_one : tr (1 : SL₂ R) = 2 := by
  simp [tr]

/-- Negating an element of `SL₂(R)` negates its trace. -/
theorem tr_neg : tr (-A) = -tr A := by
  change (-A.val).trace = -A.val.trace
  exact Matrix.trace_neg A.val

/-- An element of `SL₂(R)` and its inverse have the same trace: `tr (A⁻¹) = tr A`. -/
theorem tr_inv : tr A⁻¹ = tr A := by
  simp [tr, SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.trace_fin_two, add_comm]

/-- Trace of a product in `SL₂(R)` is symmetric: `tr (A * B) = tr (B * A)`. -/
theorem tr_mul_comm : tr (A * B) = tr (B * A) := by
  simp only [tr, SpecialLinearGroup.coe_mul]
  exact Matrix.trace_mul_comm A.val B.val

/-- `tr (A * B⁻¹) = tr A * tr B - tr (A * B)`. -/
theorem tr_mul_inv : tr (A * B⁻¹) = tr A * tr B - tr (A * B) := by
  simp [tr, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.adjugate_fin_two]
  ring

/-- `tr (A⁻¹ * B) = tr A * tr B - tr (A * B)`. -/
theorem tr_inv_mul : tr (A⁻¹ * B) = tr A * tr B - tr (A * B) := by
  rw [tr_mul_comm, tr_mul_inv, tr_mul_comm B A, mul_comm (tr B)]

/-- Sum of `tr (A * B)` and `tr (A * B⁻¹)` equals `tr A * tr B`. -/
theorem tr_mul_add_tr_mul_inv : tr (A * B) + tr (A * B⁻¹) = tr A * tr B := by
  rw [tr_mul_inv]
  ring

private theorem trace_commutator_aux (M N : Mat₂ R) :
    (M * N * M.adjugate * N.adjugate).trace =
      M.trace ^ 2 * N.det + N.trace ^ 2 * M.det + (M * N).trace ^ 2 -
        M.trace * N.trace * (M * N).trace - 2 * M.det * N.det := by
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.adjugate_fin_two,
    Matrix.det_fin_two]
  ring

private theorem trace_commutator_sub_aux (M N : Mat₂ R) :
    (M * N * M.adjugate * N.adjugate).trace - 2 * M.det * N.det = -(M * N - N * M).det := by
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.adjugate_fin_two,
    Matrix.det_fin_two]
  ring

/-- Explicit commutator trace formula (Fricke identity solved for `tr [A, B]`):
`tr (A * B * A⁻¹ * B⁻¹) = tr A ^ 2 + tr B ^ 2 + tr (A * B) ^ 2 - tr A * tr B * tr (A * B) - 2`. -/
theorem tr_commutator :
    tr (A * B * A⁻¹ * B⁻¹) =
      tr A ^ 2 + tr B ^ 2 + tr (A * B) ^ 2 - tr A * tr B * tr (A * B) - 2 := by
  have h := trace_commutator_aux A.val B.val
  rw [A.det_coe, B.det_coe] at h
  simpa [tr, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv] using h

/-- **The Fricke relation** for `A, B ∈ SL₂(R)`:
`tr A ^ 2 + tr B ^ 2 + tr (A * B) ^ 2 - tr A * tr B * tr (A * B) = tr [A, B] + 2`. -/
theorem fricke_relation :
    tr A ^ 2 + tr B ^ 2 + tr (A * B) ^ 2 - tr A * tr B * tr (A * B) =
      tr (A * B * A⁻¹ * B⁻¹) + 2 := by
  rw [tr_commutator]
  ring

/-- Determinant form of the commutator trace:
`tr (A * B * A⁻¹ * B⁻¹) - 2 = -det (A B - B A)`. -/
theorem tr_commutator_sub_two :
    tr (A * B * A⁻¹ * B⁻¹) - 2 = -(A.val * B.val - B.val * A.val).det := by
  have h := trace_commutator_sub_aux A.val B.val
  rw [A.det_coe, B.det_coe] at h
  simpa [tr, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv] using h

/-- Polarization / triple-trace identity (Paper X l. 6105–6109):
`2 a b c = a² b² + c² - tr (A * B⁻¹)²`. -/
theorem two_mul_trace_triple :
    2 * tr A * tr B * tr (A * B) =
      tr A ^ 2 * tr B ^ 2 + tr (A * B) ^ 2 - tr (A * B⁻¹) ^ 2 := by
  rw [tr_mul_inv]
  ring

/-- Product of `tr (A * B)` and `tr (A * B⁻¹)`:
`tr (A * B) * tr (A * B⁻¹) = tr A ^ 2 + tr B ^ 2 - 2 - tr (A * B * A⁻¹ * B⁻¹)`. -/
theorem tr_mul_mul_tr_mul_inv :
    tr (A * B) * tr (A * B⁻¹) =
      tr A ^ 2 + tr B ^ 2 - 2 - tr (A * B * A⁻¹ * B⁻¹) := by
  rw [tr_mul_inv, tr_commutator]
  ring

/-- Quadratic relation satisfied by `c = tr (A * B)` over `(a, b, d)`:
`c² - a b c + (a² + b² - 2 - d) = 0`. -/
theorem tr_mul_quadratic :
    tr (A * B) ^ 2 - tr A * tr B * tr (A * B) +
      (tr A ^ 2 + tr B ^ 2 - 2 - tr (A * B * A⁻¹ * B⁻¹)) = 0 := by
  rw [tr_commutator]
  ring

/-- The conjugate trace `c' = tr (A * B⁻¹)` satisfies the same quadratic over `(a, b, d)`. -/
theorem tr_mul_inv_quadratic :
    tr (A * B⁻¹) ^ 2 - tr A * tr B * tr (A * B⁻¹) +
      (tr A ^ 2 + tr B ^ 2 - 2 - tr (A * B * A⁻¹ * B⁻¹)) = 0 := by
  rw [tr_mul_inv, tr_commutator]
  ring

end Core

/-! ### Section 2: Pair-of-pants identities -/

section Pants

variable (A B : SL₂ R)

/-- **Pair-of-pants triple-trace square** (Paper X §8.6, l. 5505–5519):
`z² = x y w`, where `x = (tr A)²`, `y = (tr B)²`, `w = (tr (A * B))²`, and `z = tr A tr B tr (A B)`.
-/
theorem pants_triple_sq :
    tripleTr A B ^ 2 = sqTr A * sqTr B * sqTr (A * B) := by
  simp only [tripleTr, sqTr]
  ring

/-- **Pair-of-pants reducible factorization**:
`(x + y + w - 4)² - x y w = (d - 2) (x + y + w + z - 4)`. -/
theorem pants_reducible_factorization :
    (sqTr A + sqTr B + sqTr (A * B) - 4) ^ 2 - sqTr A * sqTr B * sqTr (A * B) =
      (tr (A * B * A⁻¹ * B⁻¹) - 2) *
        (sqTr A + sqTr B + sqTr (A * B) + tripleTr A B - 4) := by
  simp only [sqTr, tripleTr, tr_commutator]
  ring

end Pants

/-! ### Section 3: Punctured-torus quadratic and discriminant -/

section PuncturedTorus

variable (A B : SL₂ R)

/-- **Punctured-torus quadratic relation** (Paper X §8.6, l. 5505–5519):
`z² - x y z + x y (x + y - 2 - d) = 0`. -/
theorem puncturedTorus_quadratic :
    tripleTr A B ^ 2 - sqTr A * sqTr B * tripleTr A B +
      sqTr A * sqTr B * (sqTr A + sqTr B - 2 - tr (A * B * A⁻¹ * B⁻¹)) = 0 := by
  simp only [tripleTr, sqTr, tr_commutator]
  ring

/-- **Punctured-torus discriminant identity** (Paper X §8.6, l. 5505–5519):
`(2 z - x y)² = x y ((x - 4) (y - 4) + 4 (d - 2))`. -/
theorem puncturedTorus_discriminant :
    (2 * tripleTr A B - sqTr A * sqTr B) ^ 2 =
      sqTr A * sqTr B *
        ((sqTr A - 4) * (sqTr B - 4) + 4 * (tr (A * B * A⁻¹ * B⁻¹) - 2)) := by
  simp only [tripleTr, sqTr, tr_commutator]
  ring

end PuncturedTorus

/-! ### Section 4: Shifted trace `Z = 2 c - a b` and Galois norm -/

section ShiftedTrace

variable (A B : SL₂ R)

/-- The shifted trace equals the trace difference `Z = tr (A * B) - tr (A * B⁻¹)`. -/
theorem shiftedTr_eq_sub :
    shiftedTr A B = tr (A * B) - tr (A * B⁻¹) := by
  simp only [shiftedTr]
  rw [tr_mul_inv]
  ring

/-- Relation between the punctured-torus discriminant coordinate and the shifted trace:
`2 z - x y = a b Z`. -/
theorem two_mul_tripleTr_sub_sqTr_mul :
    2 * tripleTr A B - sqTr A * sqTr B = tr A * tr B * shiftedTr A B := by
  simp only [tripleTr, sqTr, shiftedTr]
  ring

/-- **Shifted trace square** (Paper X eq. (3.7) / Lemma 10.1, l. 6105–6129):
`Z² = (a² - 4) (b² - 4) + 4 (d - 2)`. -/
theorem shiftedTrace_sq :
    shiftedTr A B ^ 2 =
      (sqTr A - 4) * (sqTr B - 4) + 4 * (tr (A * B * A⁻¹ * B⁻¹) - 2) := by
  simp only [shiftedTr, sqTr, tr_commutator]
  ring

/-- **Punctured-torus Galois norm** under the involution `d ↦ -d`
(Paper X §8.6, l. 5505–5519):
`((x - 4) (y - 4) + 4 (d - 2)) ((x - 4) (y - 4) + 4 (-d - 2)) = ((x - 4) (y - 4) - 8)² - 16 d²`.
-/
theorem puncturedTorus_norm (x y d : R) :
    ((x - 4) * (y - 4) + 4 * (d - 2)) * ((x - 4) * (y - 4) + 4 * (-d - 2)) =
      ((x - 4) * (y - 4) - 8) ^ 2 - 16 * d ^ 2 := by
  ring

/-- `SL₂` form of the punctured-torus norm, expressing the product of `Z²` with its `d ↦ -d`
conjugate purely in terms of the squared traces `(x, y, d²)`. -/
theorem puncturedTorus_norm_SL2 :
    shiftedTr A B ^ 2 *
        ((sqTr A - 4) * (sqTr B - 4) + 4 * (-tr (A * B * A⁻¹ * B⁻¹) - 2)) =
      ((sqTr A - 4) * (sqTr B - 4) - 8) ^ 2 - 16 * sqTr (A * B * A⁻¹ * B⁻¹) := by
  rw [shiftedTrace_sq A B]
  exact puncturedTorus_norm (sqTr A) (sqTr B) (tr (A * B * A⁻¹ * B⁻¹))

/-- `SL₂` norm identity for the punctured-torus discriminant coordinate `2 z - x y`. -/
theorem puncturedTorus_discriminant_norm_SL2 :
    (2 * tripleTr A B - sqTr A * sqTr B) ^ 2 *
        ((sqTr A - 4) * (sqTr B - 4) + 4 * (-tr (A * B * A⁻¹ * B⁻¹) - 2)) =
      sqTr A * sqTr B *
        (((sqTr A - 4) * (sqTr B - 4) - 8) ^ 2 - 16 * sqTr (A * B * A⁻¹ * B⁻¹)) := by
  rw [puncturedTorus_discriminant A B, mul_assoc, puncturedTorus_norm]

end ShiftedTrace

/-! ### Section 5: Reducible (`d = 2`) and commuting specializations -/

section Reducible

variable {A B : SL₂ R}

/-- On the reducible locus `tr [A, B] = 2`, the shifted trace satisfies `Z² = (x - 4) (y - 4)`. -/
theorem shiftedTrace_sq_of_tr_comm_eq_two (hd : tr (A * B * A⁻¹ * B⁻¹) = 2) :
    shiftedTr A B ^ 2 = (sqTr A - 4) * (sqTr B - 4) := by
  rw [shiftedTrace_sq A B, hd]
  ring

/-- On the reducible locus `tr [A, B] = 2`, the pair-of-pants relation degenerates to
`(x + y + w - 4)² = x y w`. -/
theorem pants_reducible_of_tr_comm_eq_two (hd : tr (A * B * A⁻¹ * B⁻¹) = 2) :
    (sqTr A + sqTr B + sqTr (A * B) - 4) ^ 2 = sqTr A * sqTr B * sqTr (A * B) := by
  have h := pants_reducible_factorization A B
  rw [hd] at h
  simpa [sub_self, zero_mul, sub_eq_zero] using h

/-- On the reducible locus `tr [A, B] = 2`, the punctured-torus discriminant simplifies to
`(2 z - x y)² = x y (x - 4) (y - 4)`. -/
theorem puncturedTorus_discriminant_of_tr_comm_eq_two (hd : tr (A * B * A⁻¹ * B⁻¹) = 2) :
    (2 * tripleTr A B - sqTr A * sqTr B) ^ 2 =
      sqTr A * sqTr B * (sqTr A - 4) * (sqTr B - 4) := by
  rw [puncturedTorus_discriminant A B, hd]
  ring

/-- Commuting elements of `SL₂(R)` have commutator trace `2`. -/
theorem tr_commutator_of_commute (hc : Commute A B) :
    tr (A * B * A⁻¹ * B⁻¹) = 2 := by
  have h1 : A * B * A⁻¹ * B⁻¹ = 1 := by
    rw [hc.eq, mul_assoc B A A⁻¹, mul_inv_cancel, mul_one, mul_inv_cancel]
  rw [h1]
  exact tr_one

/-- For commuting `A, B ∈ SL₂(R)`, `Z² = (x - 4) (y - 4)`. -/
theorem shiftedTrace_sq_of_commute (hc : Commute A B) :
    shiftedTr A B ^ 2 = (sqTr A - 4) * (sqTr B - 4) :=
  shiftedTrace_sq_of_tr_comm_eq_two (tr_commutator_of_commute hc)

/-- For commuting `A, B ∈ SL₂(R)`, `(x + y + w - 4)² = x y w`. -/
theorem pants_reducible_of_commute (hc : Commute A B) :
    (sqTr A + sqTr B + sqTr (A * B) - 4) ^ 2 = sqTr A * sqTr B * sqTr (A * B) :=
  pants_reducible_of_tr_comm_eq_two (tr_commutator_of_commute hc)

/-- For commuting `A, B ∈ SL₂(R)`, `(2 z - x y)² = x y (x - 4) (y - 4)`. -/
theorem puncturedTorus_discriminant_of_commute (hc : Commute A B) :
    (2 * tripleTr A B - sqTr A * sqTr B) ^ 2 =
      sqTr A * sqTr B * (sqTr A - 4) * (sqTr B - 4) :=
  puncturedTorus_discriminant_of_tr_comm_eq_two (tr_commutator_of_commute hc)

end Reducible

/-! ### Section 6: Peripheral sign-flip symmetries (`A ↦ -A`, `B ↦ -B`) -/

section SignFlip

variable (A B : SL₂ R)

private theorem neg_mul_sl2 : (-A) * B = -(A * B) := by
  ext i j
  change ((-A.val) * B.val) i j = (-(A.val * B.val)) i j
  rw [Matrix.neg_mul]

private theorem mul_neg_sl2 : A * (-B) = -(A * B) := by
  ext i j
  change (A.val * (-B.val)) i j = (-(A.val * B.val)) i j
  rw [Matrix.mul_neg]

private theorem neg_mul_neg_sl2 : (-A) * (-B) = A * B := by
  ext i j
  change ((-A.val) * (-B.val)) i j = (A.val * B.val) i j
  rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg]

private theorem inv_neg_sl2 : (-A)⁻¹ = -A⁻¹ := by
  ext i j
  change (-A.val).adjugate i j = (-A.val.adjugate) i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]

/-- Squared trace is invariant under peripheral sign flip: `sqTr (-A) = sqTr A`. -/
theorem sqTr_neg : sqTr (-A) = sqTr A := by
  simp only [sqTr, tr_neg, neg_sq]

/-- Product squared trace is invariant under `A ↦ -A`. -/
theorem sqTr_neg_mul : sqTr ((-A) * B) = sqTr (A * B) := by
  rw [neg_mul_sl2, sqTr_neg]

/-- Product squared trace is invariant under `B ↦ -B`. -/
theorem sqTr_mul_neg : sqTr (A * (-B)) = sqTr (A * B) := by
  rw [mul_neg_sl2, sqTr_neg]

/-- Product squared trace is invariant under `(A, B) ↦ (-A, -B)`. -/
theorem sqTr_neg_mul_neg : sqTr ((-A) * (-B)) = sqTr (A * B) := by
  rw [neg_mul_neg_sl2]

/-- Triple trace `z = tr A * tr B * tr (A * B)` is invariant under `A ↦ -A`. -/
theorem tripleTr_neg_left : tripleTr (-A) B = tripleTr A B := by
  simp only [tripleTr, neg_mul_sl2, tr_neg]
  ring

/-- Triple trace `z = tr A * tr B * tr (A * B)` is invariant under `B ↦ -B`. -/
theorem tripleTr_neg_right : tripleTr A (-B) = tripleTr A B := by
  simp only [tripleTr, mul_neg_sl2, tr_neg]
  ring

/-- Triple trace `z = tr A * tr B * tr (A * B)` is invariant under `(A, B) ↦ (-A, -B)`. -/
theorem tripleTr_neg_neg : tripleTr (-A) (-B) = tripleTr A B := by
  simp only [tripleTr, neg_mul_neg_sl2, tr_neg]
  ring

/-- The commutator `[A, B]` is unchanged by `A ↦ -A`. -/
theorem commutator_neg_left : (-A) * B * (-A)⁻¹ * B⁻¹ = A * B * A⁻¹ * B⁻¹ := by
  rw [neg_mul_sl2, inv_neg_sl2, neg_mul_neg_sl2]

/-- The commutator `[A, B]` is unchanged by `B ↦ -B`. -/
theorem commutator_neg_right : A * (-B) * A⁻¹ * (-B)⁻¹ = A * B * A⁻¹ * B⁻¹ := by
  rw [mul_neg_sl2, neg_mul_sl2, inv_neg_sl2, neg_mul_neg_sl2]

/-- The commutator `[A, B]` is unchanged by `(A, B) ↦ (-A, -B)`. -/
theorem commutator_neg_neg : (-A) * (-B) * (-A)⁻¹ * (-B)⁻¹ = A * B * A⁻¹ * B⁻¹ := by
  rw [commutator_neg_left, commutator_neg_right]

/-- The shifted trace `Z` changes sign under `A ↦ -A`. -/
theorem shiftedTr_neg_left : shiftedTr (-A) B = -shiftedTr A B := by
  simp only [shiftedTr, neg_mul_sl2, tr_neg]
  ring

/-- The shifted trace `Z` changes sign under `B ↦ -B`. -/
theorem shiftedTr_neg_right : shiftedTr A (-B) = -shiftedTr A B := by
  simp only [shiftedTr, mul_neg_sl2, tr_neg]
  ring

/-- The shifted trace `Z` is invariant under simultaneous sign flip `(A, B) ↦ (-A, -B)`. -/
theorem shiftedTr_neg_neg : shiftedTr (-A) (-B) = shiftedTr A B := by
  simp only [shiftedTr, neg_mul_neg_sl2, tr_neg]
  ring

/-- Peripheral sign flip `A ↦ -A` preserves the full `PGL₂` coordinate tuple `(x, y, w, z, d)`. -/
theorem signFlip_left_invariance :
    (sqTr (-A), sqTr B, sqTr ((-A) * B), tripleTr (-A) B, tr ((-A) * B * (-A)⁻¹ * B⁻¹)) =
      (sqTr A, sqTr B, sqTr (A * B), tripleTr A B, tr (A * B * A⁻¹ * B⁻¹)) := by
  rw [sqTr_neg, sqTr_neg_mul, tripleTr_neg_left, commutator_neg_left]

/-- Peripheral sign flip `B ↦ -B` preserves the full `PGL₂` coordinate tuple `(x, y, w, z, d)`. -/
theorem signFlip_right_invariance :
    (sqTr A, sqTr (-B), sqTr (A * (-B)), tripleTr A (-B), tr (A * (-B) * A⁻¹ * (-B)⁻¹)) =
      (sqTr A, sqTr B, sqTr (A * B), tripleTr A B, tr (A * B * A⁻¹ * B⁻¹)) := by
  rw [sqTr_neg, sqTr_mul_neg, tripleTr_neg_right, commutator_neg_right]

/-- Simultaneous sign flip `(A, B) ↦ (-A, -B)` preserves `(x, y, w, z, d, Z)`. -/
theorem signFlip_both_invariance :
    (sqTr (-A), sqTr (-B), sqTr ((-A) * (-B)), tripleTr (-A) (-B),
        tr ((-A) * (-B) * (-A)⁻¹ * (-B)⁻¹), shiftedTr (-A) (-B)) =
      (sqTr A, sqTr B, sqTr (A * B), tripleTr A B, tr (A * B * A⁻¹ * B⁻¹), shiftedTr A B) := by
  rw [sqTr_neg, sqTr_neg, sqTr_neg_mul_neg, tripleTr_neg_neg, commutator_neg_neg, shiftedTr_neg_neg]

end SignFlip

/-! ### Section 7: Swap, inversion, and `SL₂`-conjugation invariance -/

section ConjugationAndSymmetry

variable (G A B : SL₂ R)

/-- Trace is invariant under `SL₂`-conjugation: `tr (G * A * G⁻¹) = tr A`. -/
theorem tr_conj : tr (G * A * G⁻¹) = tr A := by
  rw [tr_mul_comm, ← mul_assoc, inv_mul_cancel, one_mul]

/-- Product trace is invariant under simultaneous `SL₂`-conjugation. -/
theorem tr_mul_conj : tr ((G * A * G⁻¹) * (G * B * G⁻¹)) = tr (A * B) := by
  have h : (G * A * G⁻¹) * (G * B * G⁻¹) = G * (A * B) * G⁻¹ := by
    simp only [mul_assoc, inv_mul_cancel_left]
  rw [h, tr_conj]

/-- Commutator trace is invariant under simultaneous `SL₂`-conjugation. -/
theorem tr_commutator_conj :
    tr ((G * A * G⁻¹) * (G * B * G⁻¹) * (G * A * G⁻¹)⁻¹ * (G * B * G⁻¹)⁻¹) =
      tr (A * B * A⁻¹ * B⁻¹) := by
  have h : (G * A * G⁻¹) * (G * B * G⁻¹) * (G * A * G⁻¹)⁻¹ * (G * B * G⁻¹)⁻¹ =
      G * (A * B * A⁻¹ * B⁻¹) * G⁻¹ := by
    simp only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
  rw [h, tr_conj]

/-- Squared trace is invariant under `SL₂`-conjugation. -/
theorem sqTr_conj : sqTr (G * A * G⁻¹) = sqTr A := by
  simp only [sqTr, tr_conj]

/-- Product squared trace is invariant under simultaneous `SL₂`-conjugation. -/
theorem sqTr_mul_conj : sqTr ((G * A * G⁻¹) * (G * B * G⁻¹)) = sqTr (A * B) := by
  simp only [sqTr, tr_mul_conj]

/-- Triple trace `z` is invariant under simultaneous `SL₂`-conjugation. -/
theorem tripleTr_conj : tripleTr (G * A * G⁻¹) (G * B * G⁻¹) = tripleTr A B := by
  simp only [tripleTr, tr_conj, tr_mul_conj]

/-- Shifted trace `Z` is invariant under simultaneous `SL₂`-conjugation. -/
theorem shiftedTr_conj : shiftedTr (G * A * G⁻¹) (G * B * G⁻¹) = shiftedTr A B := by
  simp only [shiftedTr, tr_conj, tr_mul_conj]

/-- All nine surface trace invariants `(a, b, c, d, x, y, w, z, Z)` are invariant under
simultaneous `SL₂`-conjugation `(A, B) ↦ (G A G⁻¹, G B G⁻¹)`. -/
theorem conj_invariance :
    (tr (G * A * G⁻¹), tr (G * B * G⁻¹), tr ((G * A * G⁻¹) * (G * B * G⁻¹)),
        tr ((G * A * G⁻¹) * (G * B * G⁻¹) * (G * A * G⁻¹)⁻¹ * (G * B * G⁻¹)⁻¹),
        sqTr (G * A * G⁻¹), sqTr (G * B * G⁻¹), sqTr ((G * A * G⁻¹) * (G * B * G⁻¹)),
        tripleTr (G * A * G⁻¹) (G * B * G⁻¹), shiftedTr (G * A * G⁻¹) (G * B * G⁻¹)) =
      (tr A, tr B, tr (A * B), tr (A * B * A⁻¹ * B⁻¹),
        sqTr A, sqTr B, sqTr (A * B), tripleTr A B, shiftedTr A B) := by
  rw [tr_conj, tr_conj, tr_mul_conj, tr_commutator_conj, sqTr_conj, sqTr_conj, sqTr_mul_conj,
    tripleTr_conj, shiftedTr_conj]

/-- Swapping `A` and `B` preserves the commutator trace: `tr [B, A] = tr [A, B]`. -/
theorem tr_commutator_swap : tr (B * A * B⁻¹ * A⁻¹) = tr (A * B * A⁻¹ * B⁻¹) := by
  have h : (A * B * A⁻¹ * B⁻¹)⁻¹ = B * A * B⁻¹ * A⁻¹ := by
    simp only [mul_inv_rev, inv_inv, mul_assoc]
  rw [← h, tr_inv]

/-- Replacing `B` by `B⁻¹` preserves the commutator trace: `tr [A, B⁻¹] = tr [A, B]`. -/
theorem tr_commutator_inv_right : tr (A * B⁻¹ * A⁻¹ * B) = tr (A * B * A⁻¹ * B⁻¹) := by
  have h : A * B⁻¹ * A⁻¹ * B = B⁻¹ * (B * A * B⁻¹ * A⁻¹) * (B⁻¹)⁻¹ := by
    simp only [inv_inv, mul_assoc, inv_mul_cancel_left]
  rw [h, tr_conj, tr_commutator_swap]

/-- Swapping `A` and `B` preserves the shifted trace `Z`. -/
theorem shiftedTr_swap : shiftedTr B A = shiftedTr A B := by
  simp only [shiftedTr, tr_mul_comm B A, mul_comm (tr B)]

/-- Replacing `B` by `B⁻¹` negates the shifted trace `Z`. -/
theorem shiftedTr_inv_right : shiftedTr A B⁻¹ = -shiftedTr A B := by
  simp only [shiftedTr, tr_inv, tr_mul_inv]
  ring

end ConjugationAndSymmetry

end ExoticS4.SurfaceTraceIdentities
