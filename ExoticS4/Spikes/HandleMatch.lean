module

public import Mathlib.Algebra.DualNumber
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.Tactic.Ring

/-!
# Testing a marked edge in handle 45

In the one-vertex, two-loop graph for handle 45, the first positive layer has one
mark of degree two. Its two edge copies lie in degree one. The near face evaluates
at the vertex and the far face uses the two holonomies. X 5366–5378, 5388–5405,
5587–5595, 6417–6432. The chart and coefficient representation enter as inputs.
-/

@[expose] public section

namespace ExoticS4.Spikes.HandleMatch

open scoped TensorProduct

variable {S M : Type*} [CommRing S] [AddCommGroup M] [Module S M]

/-- The two near endpoints of the rose map to the same vertex (X 5591–5593). -/
def nearFace : M × M →ₗ[S] M :=
  LinearMap.coprod LinearMap.id LinearMap.id

/-- Transport at the two far endpoints, in the chosen edge orientations (X 5591–5593). -/
def farFace (A B : M ≃ₗ[S] M) : M × M →ₗ[S] M :=
  LinearMap.coprod A.toLinearMap B.toLinearMap

variable {T : Type*} [AddCommGroup T] [Module S T]

/-- Test a scalar insertion at both ends. The same formula applies termwise in a
resolution of a right test, without a flatness hypothesis on the test (X 5391–5394). -/
theorem tested_faces (A B : M ≃ₗ[S] M) (s : S) (t : T) (x y : M) :
    (nearFace (S := S)).lTensor T ((s • t) ⊗ₜ[S] (x, y)) = t ⊗ₜ[S] (s • (x + y)) ∧
    (farFace A B).lTensor T ((s • t) ⊗ₜ[S] (x, y)) = t ⊗ₜ[S] (s • (A x + B y)) := by
  simp only [nearFace, farFace, LinearMap.lTensor_tmul, LinearMap.coprod_apply, LinearMap.id_apply,
    LinearEquiv.coe_toLinearMap, TensorProduct.smul_tmul,
    map_smul, smul_add, and_self]

open TrivSqZeroExt

variable {K : Type*} [CommRing K]

/-- The diagonal entries of the test holonomy modulo the square of the arc parameter.
The inner dual number is the test scalar, the outer one is the arc jet (X 5551–5559). -/
def diagonalJet (r dr : K) : DualNumber (DualNumber K) :=
  ⟨inl r, inr dr⟩

/-- First coefficient of the squared trace of the diagonal jet with diagonal
constants `a,b` and slopes `aε,-bε` (take `ab=1` on the chart of X 6127–6129). -/
theorem squaredTrace_firstJet (a b : K) :
    ((diagonalJet a a + diagonalJet b (-b)) ^ 2).snd =
      (inr (2 * (a + b) * (a - b)) : DualNumber K) := by
  rw [pow_two, DualNumber.snd_mul]
  change ((inl a + inl b : DualNumber K) * (inr a + inr (-b)) +
    (inr a + inr (-b)) * (inl a + inl b)) = _
  rw [← inl_add, ← inr_add, mul_comm (inr _), inl_mul_inr, ← inr_add]
  exact congrArg inr (by simp only [smul_eq_mul]; ring)

/-- In an eigendirection with eigenvalue `r ≠ 0,1`, inserting a nonzero nilpotent
jet gives distinct nonzero values at the two endpoints (X 5557–5559, 5591–5593). -/
theorem live_endpoints {F : Type*} [Field F] {c r : F}
    (hc : c ≠ 0) (hr : r ≠ 0) (hr1 : r ≠ 1) :
    (inr c : DualNumber F) ≠ 0 ∧ (inl r * inr c : DualNumber F) ≠ 0 ∧
    (inl r * inr c : DualNumber F) ≠ inr c := by
  simp only [inl_mul_inr, smul_eq_mul, ← inr_zero (R := F), ne_eq, inr_injective.eq_iff]
  exact ⟨hc, mul_ne_zero hr hc, fun h ↦ hr1 ((mul_left_inj' hc).mp (h.trans (one_mul c).symm))⟩

end ExoticS4.Spikes.HandleMatch
