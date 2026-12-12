/-
Paper X, Proposition 14.2: sign idempotents of the cable profile algebra and collision.
-/
module

public import Mathlib

/-!
# Sign idempotents of the profile algebra (X l.≈8356-8364, ≈8444-8448)

In the proof of Proposition 14.2 of paper X, the horizontal bidegree-`(0, 0)` part of the joint
cable side is computed as `A₀₀ ⊗ ⨂_{(i,j) ∈ I × J} k[v_ij]/(v_ij² − 1)` (X l.≈8356-8358), and
the argument uses that "every sign idempotent in this expression is nonzero" (X l.≈8359). At
coincidence, all insertions of a recipient are in the same color, so the profiles collide,
`v_(i,j) ↦ v_j`, and "a function on `Ω^I` restricts to the stated diagonal" (X l.≈8444-8448).

This file proves the underlying commutative algebra. For a commutative ring `k` in which `2` is
invertible and a finite type `σ`, let `ProfileAlgebra k σ = k[v_s : s ∈ σ]/(v_s² − 1)`, the
tensor product over `s ∈ σ` of the algebras `k[v_s]/(v_s² − 1)`. For a sign vector
`ω : σ → ℤˣ`, the sign idempotent is `e_ω = ∏_s (1 + ω_s v_s)/2`.

**Results.**
* `signIdempotent_mul_signIdempotent`: `e_ω e_ω' = e_ω` if `ω = ω'` and `0` otherwise;
  `sum_signIdempotent`: `∑_ω e_ω = 1`; `v_mul_signIdempotent`: `v_s e_ω = ω_s e_ω`.
* `signIdempotent_ne_zero`: every sign idempotent is nonzero if `k` is nontrivial.
* `evalEquiv`: the algebra isomorphism `ProfileAlgebra k σ ≃ₐ[k] ((σ → ℤˣ) → k)` evaluating
  `v_s` at the sign `ω_s`; it sends `e_ω` to the indicator function of `ω`
  (`evalEquiv_signIdempotent`), so the `e_ω` form a basis (`signBasis`).
* `collision`: the algebra map `ProfileAlgebra k (I × J) →ₐ[k] ProfileAlgebra k J`,
  `v_(i,j) ↦ v_j`. Under `evalEquiv` it is pullback along the diagonal
  `diag : (J → ℤˣ) → (I × J → ℤˣ)`, `(diag η)_(i,j) = η_j` (`evalEquiv_collision`). Hence
  `collision e_ω = ∑_{diag η = ω} e_η` (`collision_signIdempotent`), which is `e_η` if
  `ω = diag η` and `I` is nonempty (`collision_signIdempotent_diag`), and `0` if `ω` is not
  constant in `i` (`collision_signIdempotent_eq_zero`).

**Scope.** Only the algebra of the profile factor is formalized; its identification with the
bidegree-`(0, 0)` part of the cable cohomology (X l.≈8350-8358) and the horizontality of the
sign idempotents are not treated here.
-/

@[expose] public noncomputable section

namespace ExoticS4.SignIdempotents

open MvPolynomial

variable (k : Type*) [CommRing k] (σ : Type*)

/-- The profile algebra `k[v_s : s ∈ σ]/(v_s² − 1)`, the tensor product over `s ∈ σ` of the
algebras `k[v_s]/(v_s² − 1)` (X l.≈8356-8358). -/
abbrev ProfileAlgebra : Type _ :=
  MvPolynomial σ k ⧸ Ideal.span (Set.range fun s : σ => (X s ^ 2 - 1 : MvPolynomial σ k))

namespace ProfileAlgebra

variable {k σ}

/-- The generator `v_s` of the profile algebra. -/
def v (s : σ) : ProfileAlgebra k σ :=
  Ideal.Quotient.mk _ (X s)

theorem v_sq (s : σ) : v (k := k) s ^ 2 = 1 := by
  rw [← sub_eq_zero, v, ← map_pow, ← map_one (Ideal.Quotient.mk _), ← map_sub,
    Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span ⟨s, rfl⟩

/-- Two algebra maps out of the profile algebra agree if they agree on the generators. -/
@[ext high]
theorem algHom_ext {A : Type*} [Semiring A] [Algebra k A] {f g : ProfileAlgebra k σ →ₐ[k] A}
    (h : ∀ s, f (v s) = g (v s)) : f = g :=
  Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext h)

/-- The algebra map out of the profile algebra sending `v_s` to an element `a s` with
`a s ^ 2 = 1`. -/
def lift {A : Type*} [CommRing A] [Algebra k A] (a : σ → A) (ha : ∀ s, a s ^ 2 = 1) :
    ProfileAlgebra k σ →ₐ[k] A :=
  Ideal.Quotient.liftₐ _ (aeval a) fun x hx => by
    refine Submodule.span_induction ?_ (map_zero _) (fun _ _ _ _ h₁ h₂ => by simp [h₁, h₂])
      (fun c _ _ h => by simp [h]) hx
    rintro _ ⟨s, rfl⟩
    simp [ha]

@[simp]
theorem lift_v {A : Type*} [CommRing A] [Algebra k A] (a : σ → A) (ha : ∀ s, a s ^ 2 = 1)
    (s : σ) : lift (k := k) a ha (v s) = a s := by
  rw [lift, Ideal.Quotient.liftₐ_apply, v]
  exact aeval_X a s

end ProfileAlgebra

open ProfileAlgebra

variable {k σ}

/-- The sign idempotent `e_ω = ∏_s (1 + ω_s v_s)/2` of a sign vector `ω : σ → ℤˣ`
(X l.≈8359). -/
def signIdempotent [Fintype σ] [Invertible (2 : k)] (ω : σ → ℤˣ) :
    ProfileAlgebra k σ :=
  ∏ s, ⅟(2 : k) • (1 + (ω s : ℤ) • v s)

section Basic

variable [Invertible (2 : k)]

theorem units_int_sq (u : ℤˣ) {R : Type*} [Ring R] : ((u : ℤ) : R) * (u : ℤ) = 1 := by
  rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]

theorem v_mul_factor (s : σ) (ε : ℤˣ) :
    v s * (⅟(2 : k) • (1 + (ε : ℤ) • v s) : ProfileAlgebra k σ) =
      (ε : ℤ) • (⅟(2 : k) • (1 + (ε : ℤ) • v s)) := by
  have h := v_sq (k := k) s
  rw [sq] at h
  rw [mul_smul_comm, smul_comm, mul_add, mul_one, zsmul_eq_mul, zsmul_eq_mul, mul_left_comm, h,
    mul_one, mul_add, mul_one, ← mul_assoc, units_int_sq, one_mul, add_comm]

/-- `v_s e_ω = ω_s e_ω`. -/
theorem v_mul_signIdempotent [Fintype σ] (s : σ) (ω : σ → ℤˣ) :
    v s * signIdempotent (k := k) ω = (ω s : ℤ) • signIdempotent ω := by
  classical
  rw [signIdempotent, ← Finset.mul_prod_erase _ _ (Finset.mem_univ s), ← mul_assoc,
    v_mul_factor, smul_mul_assoc]

/-- `∑_ω e_ω = 1`. -/
theorem sum_signIdempotent [Fintype σ] [DecidableEq σ] :
    ∑ ω : σ → ℤˣ, signIdempotent (k := k) ω = 1 := by
  classical
  have h : ∀ s : σ, ∑ ε : ℤˣ, (⅟(2 : k) • (1 + (ε : ℤ) • v s) : ProfileAlgebra k σ) = 1 := by
    intro s
    rw [show (Finset.univ : Finset ℤˣ) = {1, -1} from by decide, Finset.sum_pair (by decide)]
    simp only [Units.val_one, one_smul, Units.val_neg, neg_smul, ← smul_add]
    rw [add_add_add_comm, add_neg_cancel, add_zero, ← two_smul k (1 : ProfileAlgebra k σ),
      smul_smul, invOf_mul_self, one_smul]
  simp_rw [signIdempotent]
  rw [← Fintype.prod_sum
    (fun s (ε : ℤˣ) => (⅟(2 : k) • (1 + (ε : ℤ) • v s) : ProfileAlgebra k σ))]
  exact Finset.prod_eq_one fun s _ => h s

end Basic

/-! ### Evaluation at sign vectors -/

/-- Evaluation of the profile algebra at all sign vectors: `v_s ↦ (ω ↦ ω_s)`. -/
def eval : ProfileAlgebra k σ →ₐ[k] ((σ → ℤˣ) → k) :=
  lift (fun s ω => ((ω s : ℤ) : k)) fun s => funext fun ω => by
    simp [sq, units_int_sq]

@[simp]
theorem eval_v (s : σ) (ω : σ → ℤˣ) : eval (v s) ω = ((ω s : ℤ) : k) := by
  simp [eval]

section Eval

variable [Fintype σ] [Invertible (2 : k)]

theorem eval_signIdempotent (ω : σ → ℤˣ) :
    eval (signIdempotent (k := k) ω) = Pi.single ω 1 := by
  classical
  funext η
  have hfac : ∀ s, ⅟(2 : k) * (1 + ((ω s : ℤ) : k) * ((η s : ℤ) : k)) =
      if ω s = η s then 1 else 0 := by
    intro s
    split_ifs with h
    · rw [h, units_int_sq, one_add_one_eq_two, invOf_mul_self]
    · rcases Int.units_eq_one_or (ω s) with hω | hω <;>
        rcases Int.units_eq_one_or (η s) with hη | hη <;> simp_all
  rw [signIdempotent, map_prod, Finset.prod_apply]
  simp only [map_smul, map_add, map_one, map_zsmul, eval_v, Pi.smul_apply, Pi.add_apply,
    Pi.one_apply, smul_eq_mul]
  simp only [zsmul_eq_mul, hfac, Finset.prod_ite_zero, Finset.prod_const_one, Pi.single_apply]
  by_cases h : ω = η
  · subst h; simp
  · have h' : ¬ ∀ s ∈ Finset.univ, ω s = η s :=
      fun h' => h (funext fun s => h' s (Finset.mem_univ s))
    rw [ite_eq_right_of_eq_false _ _ (eq_false h'),
      ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm h))]

/-- Multiplication by `e_ω` acts by the value at `ω`: `x e_ω = x(ω) e_ω`. -/
theorem mul_signIdempotent (x : ProfileAlgebra k σ) (ω : σ → ℤˣ) :
    x * signIdempotent ω = eval x ω • signIdempotent ω := by
  classical
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [show Ideal.Quotient.mk _ (C a) = algebraMap k (ProfileAlgebra k σ) a from rfl,
      Algebra.smul_def, AlgHom.commutes, Pi.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply]
  | add p q hp hq => simp only [map_add, add_mul, hp, hq, Pi.add_apply, add_smul]
  | mul_X p s hp =>
    rw [map_mul, mul_assoc, show Ideal.Quotient.mk _ (X s) = v (k := k) s from rfl,
      v_mul_signIdempotent, mul_smul_comm, hp, map_mul, Pi.mul_apply, eval_v, mul_smul,
      Int.cast_smul_eq_zsmul]
    exact smul_comm _ _ _

/-- Every element is the combination `x = ∑_ω x(ω) e_ω`. -/
theorem sum_eval_smul_signIdempotent [DecidableEq σ] (x : ProfileAlgebra k σ) :
    ∑ ω, eval x ω • signIdempotent ω = x := by
  conv_rhs => rw [← mul_one x, ← sum_signIdempotent, Finset.mul_sum]
  simp [mul_signIdempotent]

omit [Fintype σ] in
theorem eval_injective [Finite σ] : Function.Injective (eval : ProfileAlgebra k σ → _) := by
  classical
  have := Fintype.ofFinite σ
  intro x y h
  rw [← sum_eval_smul_signIdempotent x, ← sum_eval_smul_signIdempotent y, h]

omit [Fintype σ] in
theorem eval_surjective [Finite σ] : Function.Surjective (eval : ProfileAlgebra k σ → _) := by
  intro f
  classical
  have := Fintype.ofFinite σ
  refine ⟨∑ ω, f ω • signIdempotent ω, ?_⟩
  simp only [map_sum, map_smul, eval_signIdempotent]
  funext η
  simp [Pi.single_apply]

omit [Fintype σ] in
variable (k σ) in
/-- The profile algebra is the algebra of `k`-valued functions on sign vectors. -/
def evalEquiv [Finite σ] : ProfileAlgebra k σ ≃ₐ[k] ((σ → ℤˣ) → k) :=
  AlgEquiv.ofBijective eval ⟨eval_injective, eval_surjective⟩

omit [Fintype σ] in
@[simp]
theorem evalEquiv_apply [Finite σ] (x : ProfileAlgebra k σ) : evalEquiv k σ x = eval x := rfl

/-- `evalEquiv` sends `e_ω` to the indicator function of `ω`. -/
theorem evalEquiv_signIdempotent (ω : σ → ℤˣ) :
    evalEquiv k σ (signIdempotent ω) = Pi.single ω 1 :=
  eval_signIdempotent ω

/-- `e_ω e_ω' = e_ω` if `ω = ω'`, and `0` otherwise. -/
theorem signIdempotent_mul_signIdempotent (ω ω' : σ → ℤˣ) :
    signIdempotent (k := k) ω * signIdempotent ω' = if ω = ω' then signIdempotent ω else 0 := by
  classical
  rw [mul_signIdempotent, eval_signIdempotent, Pi.single_apply]
  split_ifs with h h' h' <;> simp_all [eq_comm]

theorem signIdempotent_mul_self (ω : σ → ℤˣ) :
    signIdempotent (k := k) ω * signIdempotent ω = signIdempotent ω := by
  simp [signIdempotent_mul_signIdempotent]

theorem isIdempotentElem_signIdempotent (ω : σ → ℤˣ) :
    IsIdempotentElem (signIdempotent (k := k) ω) :=
  signIdempotent_mul_self ω

/-- Every sign idempotent is nonzero (X l.≈8359). -/
theorem signIdempotent_ne_zero [Nontrivial k] (ω : σ → ℤˣ) :
    signIdempotent (k := k) ω ≠ 0 := fun h => by
  classical
  have := congr_fun (eval_signIdempotent (k := k) ω) ω
  simp [h] at this

omit [Fintype σ] in
variable (k σ) in
/-- The sign idempotents form a basis of the profile algebra. -/
def signBasis [Finite σ] : Module.Basis (σ → ℤˣ) k (ProfileAlgebra k σ) :=
  (Pi.basisFun k (σ → ℤˣ)).map (evalEquiv k σ).symm.toLinearEquiv

@[simp]
theorem signBasis_apply (ω : σ → ℤˣ) : signBasis k σ ω = signIdempotent ω := by
  classical
  rw [signBasis, Module.Basis.map_apply, Pi.basisFun_apply, AlgEquiv.toLinearEquiv_apply,
    AlgEquiv.symm_apply_eq, evalEquiv_signIdempotent]

end Eval

/-! ### Collision -/

variable {I J : Type*}

/-- The diagonal `(J → ℤˣ) → (I × J → ℤˣ)`, `(diag η)_(i,j) = η_j`. -/
def diag (η : J → ℤˣ) : I × J → ℤˣ := fun p => η p.2

/-- The collision `v_(i,j) ↦ v_j` of the profiles at coincidence (X l.≈8444-8448). -/
def collision : ProfileAlgebra k (I × J) →ₐ[k] ProfileAlgebra k J :=
  lift (fun p => v p.2) fun p => v_sq p.2

@[simp]
theorem collision_v (p : I × J) : collision (v p) = v (k := k) p.2 :=
  ProfileAlgebra.lift_v _ _ p

/-- Under `eval`, the collision is pullback along the diagonal. -/
theorem eval_collision (x : ProfileAlgebra k (I × J)) (η : J → ℤˣ) :
    eval (collision x) η = eval x (diag η) := by
  have : (eval.comp collision : ProfileAlgebra k (I × J) →ₐ[k] _) =
      (AlgHom.pi fun η => Pi.evalAlgHom k (fun _ => k) (diag (I := I) η)).comp eval := by
    ext p η
    simp [diag]
  exact congr_fun (AlgHom.congr_fun this x) η

section Collision

/-- Under `evalEquiv`, the collision is pullback along the diagonal. -/
theorem evalEquiv_collision [Finite I] [Finite J] [Invertible (2 : k)]
    (x : ProfileAlgebra k (I × J)) :
    evalEquiv k J (collision x) = evalEquiv k (I × J) x ∘ diag :=
  funext fun η => eval_collision x η

variable [Fintype I] [Fintype J] [Invertible (2 : k)]

/-- `collision e_ω = ∑_{diag η = ω} e_η`. -/
theorem collision_signIdempotent [DecidableEq J] (ω : I × J → ℤˣ) :
    collision (signIdempotent (k := k) ω) =
      ∑ η ∈ Finset.univ.filter (fun η : J → ℤˣ => diag η = ω), signIdempotent η := by
  classical
  apply eval_injective
  funext η
  rw [eval_collision, eval_signIdempotent, map_sum, Finset.sum_apply]
  simp_rw [eval_signIdempotent, Pi.single_apply]
  rw [Finset.sum_ite_eq]
  simp

/-- If `I` is nonempty, `collision e_(diag η) = e_η`. -/
theorem collision_signIdempotent_diag [Nonempty I] (η : J → ℤˣ) :
    collision (signIdempotent (k := k) (diag (I := I) η)) = signIdempotent η := by
  classical
  have hinj : Function.Injective (diag (I := I) (J := J)) := fun η η' h =>
    funext fun j => congr_fun h (Classical.arbitrary I, j)
  rw [collision_signIdempotent, Finset.sum_eq_single_of_mem η (by simp)]
  intro η' hη' hne
  exact absurd (hinj (Finset.mem_filter.1 hη').2) hne

/-- If `ω_(i,j) = ω'_j` for all `i` and `j` and `I` is nonempty, then `collision e_ω = e_ω'`. -/
theorem collision_signIdempotent_of_eq [Nonempty I] {ω : I × J → ℤˣ} {ω' : J → ℤˣ}
    (h : ∀ i j, ω (i, j) = ω' j) : collision (signIdempotent (k := k) ω) = signIdempotent ω' := by
  obtain rfl : ω = diag ω' := funext fun p => h p.1 p.2
  exact collision_signIdempotent_diag ω'

/-- If `ω` is not constant in `i`, then `collision e_ω = 0`. -/
theorem collision_signIdempotent_eq_zero {ω : I × J → ℤˣ} {i i' : I} {j : J}
    (h : ω (i, j) ≠ ω (i', j)) : collision (signIdempotent (k := k) ω) = 0 := by
  classical
  rw [collision_signIdempotent, Finset.sum_eq_zero]
  intro η hη
  obtain rfl := (Finset.mem_filter.1 hη).2
  exact absurd rfl h

end Collision

end ExoticS4.SignIdempotents
