module

public import Mathlib

/-!
# The square-root split of `R[x]/(x² - c²)`

This is the algebraic core of the sector splitting of paper X, Section 13.1 (X l.8081–8094):
there `p_χ = ∏_j (1 + χ_j u_j)/2` with `u_j² = 1`. The one-involution case of that formula is the
two idempotents `(1 ± u)/2`; here the involution playing the role of `u` is multiplication by
`c⁻¹x` (which squares to `1` because `x² = c²`), not the negation `x ↦ -x`. Under `evalProd`,
`(1, 0)` and `(0, 1)` are the images of the idempotents `(1 + c⁻¹x)/2` and `(1 − c⁻¹x)/2` in
`R[x]/(x² - c²)`; these are the `+1` and `−1` eigenspaces of `c⁻¹x`.

The paper's `p_χ` is stated for a family of commuting involutions in the sewn algebra; here we
prove only the one-factor algebraic splitting for `R[x]/(x² - c²)`, in a commutative ring with
`2` invertible and `c` a unit. The identification of that splitting with the eigenspaces of
`c⁻¹x` is the content of `evalPlus` and `evalMinus`.
-/

open Polynomial

@[expose] public section

namespace ExoticS4.SquareSplit

variable {R : Type*} [CommRing R] [Invertible (2 : R)] {c : R}

/-- The algebra `R[x]/(x² - c*c)`. -/
abbrev adjoinRoot (c : R) : Type _ :=
  AdjoinRoot (X ^ 2 - C (c ^ 2) : R[X])

/-- The image of `x` in `adjoinRoot c`. -/
noncomputable def root (c : R) : adjoinRoot c := AdjoinRoot.root _

omit [Invertible (2 : R)] in
theorem root_sq (c : R) : root c * root c = algebraMap R (adjoinRoot c) (c ^ 2) := by
  have h := AdjoinRoot.eval₂_root (X ^ 2 - C (c ^ 2) : R[X])
  simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C] at h
  rw [sub_eq_zero] at h
  have : AdjoinRoot.root (X ^ 2 - C (c ^ 2) : R[X]) ^ 2 =
      algebraMap R (adjoinRoot c) (c ^ 2) := h
  rw [pow_two] at this
  exact this

/-- Evaluation at `c`. -/
noncomputable def evalPlus (c : R) : adjoinRoot c →ₐ[R] R :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId R R) c (by
    simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]
    exact sub_self _)

/-- Evaluation at `-c`. -/
noncomputable def evalMinus (c : R) : adjoinRoot c →ₐ[R] R :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId R R) (-c) (by
    simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]
    norm_num [pow_two])

omit [Invertible (2 : R)] in
theorem evalPlus_root (c : R) : evalPlus c (root c) = c :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

omit [Invertible (2 : R)] in
theorem evalMinus_root (c : R) : evalMinus c (root c) = -c :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

/-- The joint map `adjoinRoot c → R × R`. -/
noncomputable def evalProd (c : R) : adjoinRoot c →ₐ[R] R × R :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId R (R × R)) (c, -c) (by
    simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero]
    ext <;> simp)

omit [Invertible (2 : R)] in
theorem evalProd_root (c : R) : evalProd c (root c) = (c, -c) :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

/-- The inverse of the joint evaluation. -/
noncomputable def invProd (c : R) [Invertible c] : R × R → adjoinRoot c :=
  fun p =>
    algebraMap R (adjoinRoot c) (⅟(2 : R) * (p.1 + p.2)) +
      algebraMap R (adjoinRoot c) (⅟(2 : R) * (p.1 - p.2) * ⅟c) * root c

theorem invProd_evalProd (c : R) [Invertible c] (p : R × R) :
    evalProd c (invProd c p) = p := by
  have hroot : evalProd c (root c) = (c, -c) := evalProd_root c
  have h2 : (2 : R) * ⅟(2 : R) = 1 := mul_invOf_self _
  have h2i : ⅟(2 : R) * 2 = 1 := invOf_mul_self _
  have hc : (⅟c * c) = 1 := invOf_mul_self c
  have hmap : ∀ r : R, evalProd c (algebraMap R (adjoinRoot c) r) = (r, r) := by
    intro r
    change (AdjoinRoot.liftAlgHom _ (Algebra.ofId R (R × R)) (c, -c) _)
        (AdjoinRoot.of (X ^ 2 - C (c ^ 2) : R[X]) r) = (r, r)
    rw [AdjoinRoot.liftAlgHom_of]
    rfl
  simp only [invProd, map_add, map_mul, map_sub, hmap, hroot]
  ext <;> simp only [Prod.mk_add_mk, Prod.mk_mul_mk, Prod.mk_sub_mk] at *
  · have hc' : ⅟c * c = 1 := invOf_mul_self c
    have h2' : (2 : R) * ⅟(2 : R) = 1 := mul_invOf_self _
    have h1 : ⅟(2 : R) * (p.1 + p.2) + ⅟(2 : R) * (p.1 - p.2) = p.1 := by
      have h : (⅟(2 : R)) * ((p.1 + p.2) + (p.1 - p.2)) = p.1 := by
        rw [show (p.1 + p.2) + (p.1 - p.2) = 2 * p.1 by ring]
        rw [← mul_assoc, h2i, one_mul]
      rw [← mul_add]
      exact h
    calc (⅟(2 : R) * (p.1 + p.2) + (⅟(2 : R) * (p.1 - p.2) * ⅟c) * c)
        = ⅟(2 : R) * (p.1 + p.2) + ⅟(2 : R) * (p.1 - p.2) * (⅟c * c) := by ring
      _ = ⅟(2 : R) * (p.1 + p.2) + ⅟(2 : R) * (p.1 - p.2) := by rw [hc', mul_one]
      _ = p.1 := h1
  · have hc' : ⅟c * c = 1 := invOf_mul_self c
    have h2' : (2 : R) * ⅟(2 : R) = 1 := mul_invOf_self _
    have h2 : ⅟(2 : R) * (p.1 + p.2) - ⅟(2 : R) * (p.1 - p.2) = p.2 := by
      have h : (⅟(2 : R)) * ((p.1 + p.2) - (p.1 - p.2)) = p.2 := by
        rw [show (p.1 + p.2) - (p.1 - p.2) = 2 * p.2 by ring]
        rw [← mul_assoc, h2i, one_mul]
      rw [← mul_sub]
      exact h
    calc (⅟(2 : R) * (p.1 + p.2) + (⅟(2 : R) * (p.1 - p.2) * ⅟c) * (-c))
        = ⅟(2 : R) * (p.1 + p.2) - ⅟(2 : R) * (p.1 - p.2) * (⅟c * c) := by ring
      _ = ⅟(2 : R) * (p.1 + p.2) - ⅟(2 : R) * (p.1 - p.2) := by rw [hc', mul_one]
      _ = p.2 := h2

/-- `evalProd` is surjective: `invProd` is a right inverse. -/
theorem evalProd_surjective (c : R) [Invertible c] : Function.Surjective (evalProd c) :=
  fun p => ⟨invProd c p, invProd_evalProd c p⟩

/-- `evalProd` is injective on representatives `p = C a + C b * X` of degree `< 2`;
every element has such a representative. -/
theorem evalProd_injective (c : R) [Invertible c] :
    Function.Injective (evalProd c) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · intro x y _
    have hsub : Subsingleton (AdjoinRoot (X ^ 2 - C (c ^ 2) : R[X])) := by
      let _i : Subsingleton R[X] := inferInstance
      unfold AdjoinRoot
      infer_instance
    exact @Subsingleton.elim _ hsub x y
  · set_option linter.style.haveILetI false in
    haveI := hR
    have hm : Monic (X ^ 2 - C (c ^ 2) : R[X]) := monic_X_pow_sub_C _ (by norm_num)
    have hq : (X ^ 2 - C (c ^ 2) : R[X]) ≠ 1 := by
      intro h
      have hnat : natDegree (X ^ 2 - C (c ^ 2) : R[X]) = 0 := by
        have := congrArg natDegree h
        simpa using this
      rw [natDegree_X_pow_sub_C] at hnat
      omega
    have key : ∀ p : R[X], evalProd c (AdjoinRoot.mk (X ^ 2 - C (c ^ 2) : R[X]) p) = 0 →
        AdjoinRoot.mk (X ^ 2 - C (c ^ 2) : R[X]) p = 0 := by
      intro p hp
      set q := p %ₘ (X ^ 2 - C (c ^ 2) : R[X]) with hqdef
      have hdeg : q.natDegree < 2 := by
        have h := natDegree_modByMonic_lt p hm hq
        rwa [natDegree_X_pow_sub_C] at h
      obtain ⟨a, b, hab⟩ : ∃ a b, q = C a + C b * X := by
        have hsum : q = C (q.coeff 0) + C (q.coeff 1) * X := by
          have h2 := q.as_sum_range_C_mul_X_pow' hdeg
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h2
          simpa [pow_zero, pow_one] using h2
        exact ⟨q.coeff 0, q.coeff 1, hsum⟩
      have hqeq : AdjoinRoot.mk (X ^ 2 - C (c ^ 2) : R[X]) q =
          AdjoinRoot.mk (X ^ 2 - C (c ^ 2) : R[X]) p := by
        rw [hqdef]
        have hl := AdjoinRoot.mk_leftInverse hm (AdjoinRoot.mk (X ^ 2 - C (c ^ 2) : R[X]) p)
        rwa [AdjoinRoot.modByMonicHom_mk] at hl
      rw [← hqeq] at hp ⊢
      rw [hab] at hp ⊢
      simp only [evalProd, AdjoinRoot.liftAlgHom_mk, eval₂_add, eval₂_mul, eval₂_C, eval₂_X] at hp
      have h2 : (2 : R) ≠ 0 := by
        intro h0
        have h1' : (⅟ (2 : R)) * (0 : R) = 1 := by simpa [h0] using (invOf_mul_self (2 : R))
        simp at h1'
      have h1 : a + b * c = 0 ∧ a + b * (-c) = 0 := by
        have h := hp
        rw [Prod.ext_iff] at h
        exact ⟨h.1, h.2⟩
      have hb : b = 0 := by
        have hsub : b * c + b * c = 0 := by linear_combination h1.1 - h1.2
        have h2c : (2 : R) * b * c = 0 := by linear_combination hsub
        have h : c * (2 * b) = 0 := by simpa [mul_assoc, mul_comm] using h2c
        have h2b : 2 * b = 0 := (isUnit_of_invertible c).mul_right_eq_zero.mp h
        exact (isUnit_of_invertible (2 : R)).mul_right_eq_zero.mp h2b
      have ha : a = 0 := by
        have h1' := h1.1
        rw [hb, zero_mul, add_zero] at h1'
        exact h1'
      rw [ha, hb]
      simp [map_zero]
    intro x y hxy
    have hsub : evalProd c (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    induction x using AdjoinRoot.induction_on with
    | ih px =>
      induction y using AdjoinRoot.induction_on with
      | ih py =>
        have hsub' : evalProd c (AdjoinRoot.mk (X ^ 2 - C (c ^ 2) : R[X]) (px - py)) = 0 := by
          have : (AdjoinRoot.mk (X ^ 2 - C (c ^ 2) : R[X]) px) -
              (AdjoinRoot.mk (X ^ 2 - C (c ^ 2) : R[X]) py) =
              AdjoinRoot.mk (X ^ 2 - C (c ^ 2) : R[X]) (px - py) := by
            rw [← map_sub]
          rw [← this]
          exact hsub
        have h0 := key (px - py) hsub'
        have : (AdjoinRoot.mk (X ^ 2 - C (c ^ 2) : R[X]) px) -
            (AdjoinRoot.mk (X ^ 2 - C (c ^ 2) : R[X]) py) = 0 := by
          rw [← map_sub]
          exact h0
        exact sub_eq_zero.mp this

/-- `evalProd` is bijective. -/
theorem evalProd_bijective (c : R) [Invertible c] :
    Function.Bijective (evalProd c) := ⟨evalProd_injective c, evalProd_surjective c⟩

/-- `evalProd` is an isomorphism `adjoinRoot c ≃ₐ[R] R × R`. -/
noncomputable def evalProdEquiv (c : R) [Invertible c] : adjoinRoot c ≃ₐ[R] R × R :=
  AlgEquiv.ofBijective (evalProd c) (evalProd_bijective c)

@[simp]
theorem evalProdEquiv_apply (c : R) [Invertible c] (x : adjoinRoot c) :
    evalProdEquiv c x = evalProd c x := by
  rfl

/-- The inverse equivalence sends `(a, b)` to `((a + b)/2) + ((a - b)/(2c)) * x`. -/
theorem evalProdEquiv_symm (c : R) [Invertible c] (p : R × R) :
    (evalProdEquiv c).symm p = invProd c p := by
  apply evalProd_injective c
  show evalProd c ((evalProdEquiv c).symm p) = evalProd c (invProd c p)
  have h : evalProd c ((evalProdEquiv c).symm p) = p :=
    (evalProdEquiv c).apply_symm_apply p
  rw [h]
  exact (invProd_evalProd c p).symm

end ExoticS4.SquareSplit
