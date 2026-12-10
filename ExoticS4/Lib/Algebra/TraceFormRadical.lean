/-
Trace form nondegeneracy on matrix algebras over commutative rings.
-/
module

public import Mathlib

/-!
# Trace form nondegeneracy on `Matrix n n R`

This is the nondegeneracy of the trace pairing on `Matrix n n R`, over any commutative
ring `R` (no characteristic hypothesis). It is **not** Burnside's theorem, and it is **not**
the adjoint-invariant identity (`tr Ad(g) = tr g · tr g⁻¹ − 1`) used in the pencil step of
`blueprint/notes-B-sec6-7.md` item C.2 (PGL₂ trace identities, paper
l.3488-3512), steps (b) and (c):
if `Ad(c)` pairs trivially — `tr(Ad(c) · Ad(v)) = tr(Ad(v))` for a spanning set of `v` —
then `Ad(c) = 1`.

Concretely, the bilinear form `(A, B) ↦ tr(A * B)` on `Matrix n n R` is perfect: if
`tr (A * B) = 0` for every `B`, then `A = 0`, because matrix units
`E_{j i} = Matrix.single j i 1` satisfy `tr (A * E_{j i}) = A i j`. The same conclusion
follows if `tr (A * B) = 0` only for `B` in a spanning set `S` of `Matrix n n R` viewed as an
`R`-module.

What is **not** proved here: the full Burnside theorem on matrix algebras, irreducibility of
representations, or any statement about `Ad`/`sl₂`/PGL₂. This is only the linear-algebraic
nondegeneracy pairing used inside those arguments.
-/

@[expose] public section

namespace ExoticS4.TraceFormRadical

open Matrix

attribute [local instance] Classical.propDecidable

variable {R : Type*} [CommRing R] {n : Type*} [Fintype n]

/-- The trace pairing against a matrix unit picks out a single entry:
`tr (A * E_{j i}) = A i j`, where `E_{j i} = Matrix.single j i 1` is the matrix unit with `1`
at position `(j, i)`.

This is the matrix-unit computation behind the nondegeneracy of the trace form on
`Matrix n n R` over any commutative ring `R` (no characteristic hypothesis is needed); it
underlies the pencil argument of `blueprint/notes-B-sec6-7.md` item C.2, paper l.3488-3512. -/
theorem trace_mul_single_one (A : Matrix n n R) (j i : n) :
    Matrix.trace (A * Matrix.single j i (1 : R)) = A i j := by
  rw [Matrix.trace_mul_single]
  simp

/-- **Nondegeneracy of the trace form on matrix algebras**: if `tr (A * B) = 0` for every
`B : Matrix n n R`, then `A = 0`.

This is the matrix-algebra trace-form nondegeneracy used in the pencil argument of
`blueprint/notes-B-sec6-7.md` item C.2 (paper l.3488-3512). It is *not* the full
Burnside theorem. -/
theorem tr_mul_eq_zero (A : Matrix n n R) (h : ∀ B : Matrix n n R, Matrix.trace (A * B) = 0) :
    A = 0 := by
  ext i j
  have := h (Matrix.single j i (1 : R))
  rw [trace_mul_single_one] at this
  exact this

/-- If `tr (A * B) = 0` for all `B` in a spanning set `S` of `Matrix n n R` (as an `R`-module),
then `A = 0`.

Linear extension of the functional `B ↦ tr (A * B)` from the spanning set to the whole module.
This is the form of the trace-form nondegeneracy used in the pencil argument of
`blueprint/notes-B-sec6-7.md` item C.2 (paper l.3488-3512); it is *not* the full
Burnside theorem. -/
theorem eq_zero_of_forall_trace_mul_eq_zero (A : Matrix n n R) (S : Set (Matrix n n R))
    (hspan : Submodule.span R S = ⊤) (h : ∀ B ∈ S, Matrix.trace (A * B) = 0) : A = 0 := by
  apply tr_mul_eq_zero
  intro B
  have hB : B ∈ Submodule.span R S := hspan ▸ Submodule.mem_top
  refine Submodule.span_induction (p := fun B _ => Matrix.trace (A * B) = 0) ?_ ?_ ?_ ?_ hB
  · intro B hB
    exact h B hB
  · simp
  · intro x y _ _ hx hy
    rw [mul_add, Matrix.trace_add, hx, hy, add_zero]
  · intro a x _ hx
    rw [Matrix.mul_smul, Matrix.trace_smul, hx, smul_zero]

/-- **"Pairing trivially" form**: if `tr (A * B) = tr (A' * B)` for every `B` in a spanning
set `S` of `Matrix n n R`, then `A = A'`.

Equivalently: the trace form `(A, B) ↦ tr (A * B)` separates points of `Matrix n n R` when
paired against a spanning set. This is the exact shape of the hypothesis used in the pencil
argument of `blueprint/notes-B-sec6-7.md` item C.2(c), paper l.3488-3512 (the Burnside
step is (b)); it is *not* the full Burnside theorem, and it does not prove
`tr Ad(g) = tr(g) tr(g⁻¹) − 1`. -/
theorem sub_eq_zero_of_forall_trace_mul_eq (A A' : Matrix n n R) (S : Set (Matrix n n R))
    (hspan : Submodule.span R S = ⊤)
    (h : ∀ B ∈ S, Matrix.trace (A * B) = Matrix.trace (A' * B)) : A = A' := by
  have hzero : A - A' = 0 := by
    apply eq_zero_of_forall_trace_mul_eq_zero (A - A') S hspan
    intro B hB
    have hB' := h B hB
    rw [sub_mul, Matrix.trace_sub, hB', sub_self]
  exact sub_eq_zero.mp hzero

/-- Variant with the difference hypothesis `tr ((A - A') * B) = 0` for every `B` in a
spanning set `S`: the trace form `(A, B) ↦ tr (A * B)` separates points of `Matrix n n R`.
This is the reformulation of the pencil argument of
`blueprint/notes-B-sec6-7.md` item C.2 (paper l.3488-3512); it is *not* the full
Burnside theorem. -/
theorem eq_of_forall_trace_mul_eq_trace_mul (A A' : Matrix n n R) (S : Set (Matrix n n R))
    (hspan : Submodule.span R S = ⊤)
    (h : ∀ B ∈ S, Matrix.trace ((A - A') * B) = 0) : A = A' := by
  have hzero : A - A' = 0 := eq_zero_of_forall_trace_mul_eq_zero (A - A') S hspan h
  exact sub_eq_zero.mp hzero

end ExoticS4.TraceFormRadical
