module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Polynomial.Laurent
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Diagonal.Normalizer
import Mathlib.Algebra.Polynomial.Roots

/-! # Diagonal torus interpolation for the density argument in X -/

@[expose] public section

open Matrix Polynomial

namespace ExoticS4.Characters.TranscendentalDensity

variable {K : Type*} [Field K]

local notation "SL₂" => SpecialLinearGroup (Fin 2) K
local notation "L" => LaurentPolynomial K

/-- The determinant-one diagonal matrix parametrized by a unit (X l.1195–1207). -/
noncomputable def diagonalHom : Kˣ →* SL₂ where
  toFun := SpecialLinearGroup.diag2nUnit (show (0 : Fin 2) ≠ 1 by decide)
  map_one' := SpecialLinearGroup.diag2nUnit_one _
  map_mul' s t := by
    apply Subtype.ext
    simp [SpecialLinearGroup.coe_mul, SpecialLinearGroup.diag2nUnit_coe,
      Matrix.diagonal_mul_diagonal, apply_ite₂, mul_comm]

/-- The entries of the diagonal parameter (X l.1195–1207). -/
theorem diagonalHom_val (t : Kˣ) :
    (diagonalHom t).val = !![(t : K), 0; 0, ((t⁻¹ : Kˣ) : K)] := by
  change (SpecialLinearGroup.diag2nUnit (show (0 : Fin 2) ≠ 1 by decide) t).val = _
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- A Laurent polynomial with infinitely many roots in the unit group is zero.
Multiplying by a power of the parameter clears all negative exponents (X l.1198–1207). -/
theorem laurent_eq_zero_of_infinite_eval (q : L) {S : Set Kˣ} (hS : S.Infinite)
    (hq : ∀ t ∈ S, LaurentPolynomial.eval₂ (RingHom.id K) t q = 0) : q = 0 := by
  obtain ⟨n, p, hp⟩ := LaurentPolynomial.exists_T_pow q
  have hp0 : p = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot _ ((hS.image Units.val_injective.injOn).mono ?_)
    rintro _ ⟨t, ht, rfl⟩
    change p.eval (t : K) = 0
    rw [← Polynomial.eval₂_id, ← LaurentPolynomial.eval₂_toLaurent (x := t), hp,
      map_mul, hq t ht, zero_mul]
  have hmul : q * LaurentPolynomial.T (n : ℤ) = 0 := hp.symm.trans (by simp [hp0])
  exact (mul_eq_zero.mp hmul).resolve_right (LaurentPolynomial.isUnit_T _).ne_zero

/-- Powers of an infinite-order unit interpolate every Laurent polynomial on the torus
(X l.1198–1207, 1529–1535, 5631–5635). -/
theorem laurent_eq_zero_of_eval_powers {z : Kˣ} (hz : ¬ IsOfFinOrder z) (q : L)
    (hq : ∀ n : ℕ, LaurentPolynomial.eval₂ (RingHom.id K) (z ^ n) q = 0) : q = 0 :=
  laurent_eq_zero_of_infinite_eval q
    (Set.infinite_range_of_injective (injective_pow_iff_not_isOfFinOrder.mpr hz))
    (by rintro _ ⟨n, rfl⟩; exact hq n)

/-- Evaluating after Laurent substitution amounts to evaluating at the specialized
matrix entries (X l.1198–1207). -/
theorem eval_laurent_subst (t : Kˣ) (A : Matrix (Fin 2) (Fin 2) L)
    (P : MvPolynomial (Fin 2 × Fin 2) K) :
    LaurentPolynomial.eval₂ (RingHom.id K) t
      (MvPolynomial.eval₂ LaurentPolynomial.C (fun ij => A ij.1 ij.2) P) =
    MvPolynomial.eval (fun ij =>
      LaurentPolynomial.eval₂ (RingHom.id K) t (A ij.1 ij.2)) P := by
  rw [MvPolynomial.eval₂_comp_left]
  have hC : (LaurentPolynomial.eval₂ (RingHom.id K) t).comp LaurentPolynomial.C =
      RingHom.id K := RingHom.ext fun c => LaurentPolynomial.eval₂_C _ _ _
  rw [hC, MvPolynomial.eval₂_id]
  rfl

/-- The powers of an infinite-order regular diagonal element are polynomially dense in
its diagonal torus (X l.1198–1207, 1529–1535, 5631–5635). -/
theorem eval_diagonal_eq_zero_of_eval_powers {z : Kˣ} (hz : ¬ IsOfFinOrder z)
    (P : MvPolynomial (Fin 2 × Fin 2) K)
    (hP : ∀ n : ℕ, MvPolynomial.eval (fun ij => ((diagonalHom z) ^ n).val ij.1 ij.2) P = 0)
    (t : Kˣ) : MvPolynomial.eval (fun ij => (diagonalHom t).val ij.1 ij.2) P = 0 := by
  let A : Matrix (Fin 2) (Fin 2) L := !![LaurentPolynomial.T 1, 0; 0, LaurentPolynomial.T (-1)]
  let q := MvPolynomial.eval₂ LaurentPolynomial.C (fun ij => A ij.1 ij.2) P
  have he (u : Kˣ) : LaurentPolynomial.eval₂ (RingHom.id K) u q =
      MvPolynomial.eval (fun ij => (diagonalHom u).val ij.1 ij.2) P := by
    rw [show LaurentPolynomial.eval₂ (RingHom.id K) u q = _ from
      eval_laurent_subst u A P, diagonalHom_val]
    congr 2
    funext ij
    rcases ij with ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp [A, LaurentPolynomial.eval₂_T]
  have hq : q = 0 := laurent_eq_zero_of_eval_powers hz q
    (fun n => by rw [he, map_pow]; exact hP n)
  rw [← he, hq, map_zero]

/-- In the eigenbasis, diagonal and antidiagonal matrices are the matrices
which preserve the unordered pair of coordinate lines (X l.1195–1207). -/
def PreservesCoordinatePair (g : SL₂) : Prop :=
  (g.val 0 1 = 0 ∧ g.val 1 0 = 0) ∨ (g.val 0 0 = 0 ∧ g.val 1 1 = 0)

private theorem coordinatePair_of_columns {g : SL₂}
    (h0 : g.val 0 0 = 0 ∨ g.val 1 0 = 0) (h1 : g.val 0 1 = 0 ∨ g.val 1 1 = 0) :
    PreservesCoordinatePair g := by
  have hd := g.det_coe
  rw [Matrix.det_fin_two] at hd
  rcases h0 with h00 | h10 <;> rcases h1 with h01 | h11
  · simp [h00, h01] at hd
  · exact Or.inr ⟨h00, h11⟩
  · exact Or.inl ⟨h01, h10⟩
  · simp [h10, h11] at hd

private theorem exists_mixed_column (H : Subgroup SL₂)
    (hline : ∀ i : Fin 2, ∃ g ∈ H, g.val (1 - i) i ≠ 0)
    (hpair : ∃ g ∈ H, ¬ PreservesCoordinatePair g) (i : Fin 2) :
    ∃ g ∈ H, g.val 0 i ≠ 0 ∧ g.val 1 i ≠ 0 := by
  by_contra! h
  have hunmixed (g : SL₂) (hg : g ∈ H) : g.val 0 i = 0 ∨ g.val 1 i = 0 :=
    or_iff_not_imp_left.mpr (h g hg)
  obtain ⟨w, hw, hoff⟩ := hline i
  have hdiag : w.val i i = 0 := by
    have hz := hunmixed w hw
    fin_cases i
    · exact hz.resolve_right hoff
    · exact hz.resolve_left hoff
  have hother (g : SL₂) (hg : g ∈ H) : g.val 0 (1 - i) = 0 ∨ g.val 1 (1 - i) = 0 := by
    have hentry (j : Fin 2) :
        (g * w).val j i = g.val j (1 - i) * w.val (1 - i) i := by
      fin_cases i
      · change w.val 0 0 = 0 at hdiag
        simp [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hdiag]
      · change w.val 1 1 = 0 at hdiag
        simp [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hdiag]
    simpa only [hentry, mul_eq_zero, hoff, or_false] using hunmixed (g * w) (H.mul_mem hg hw)
  obtain ⟨g, hg, hn⟩ := hpair
  exact hn (by
    fin_cases i
    · exact coordinatePair_of_columns (hunmixed g hg) (hother g hg)
    · exact coordinatePair_of_columns (hother g hg) (hunmixed g hg))

/-- If a subgroup containing the diagonal torus fixes neither coordinate line and
does not preserve their unordered pair, it contains a matrix with every entry
nonzero. Move both coordinate lines off the pair by using the two mixed columns
and avoiding finitely many diagonal parameters (X l.1195–1207, 1529–1535,
5615–5619). -/
theorem exists_all_entries_ne_zero [Infinite K] (H : Subgroup SL₂)
    (htorus : ∀ t : Kˣ, diagonalHom t ∈ H)
    (hline : ∀ i : Fin 2, ∃ g ∈ H, g.val (1 - i) i ≠ 0)
    (hpair : ∃ g ∈ H, ¬ PreservesCoordinatePair g) :
    ∃ g ∈ H, ∀ i j, g.val i j ≠ 0 := by
  obtain ⟨g, hg, hg0, hg1⟩ := exists_mixed_column H hline hpair 0
  obtain ⟨k, hk, hk0, hk1⟩ := exists_mixed_column H hline hpair 1
  have hcol (i : Fin 2) : g.val i 0 ≠ 0 := by
    fin_cases i
    · exact hg0
    · exact hg1
  have hrow (j : Fin 2) : (k⁻¹).val 0 j ≠ 0 := by
    fin_cases j <;> simp [SpecialLinearGroup.coe_inv, adjugate_fin_two, hk0, hk1]
  let p (ij : Fin 2 × Fin 2) : K[X] :=
    C (g.val ij.1 0 * (k⁻¹).val 0 ij.2) * X ^ 2 + C (g.val ij.1 1 * (k⁻¹).val 1 ij.2)
  have hp (ij : Fin 2 × Fin 2) : p ij ≠ 0 := by
    intro hz
    have hc := congrArg (fun q : K[X] => q.coeff 2) hz
    simp only [p, coeff_add, coeff_C_mul_X_pow, coeff_C,
      Nat.reduceEqDiff, ite_false, add_zero, coeff_zero] at hc
    exact (mul_ne_zero (hcol _) (hrow _)) hc
  let Q : K[X] := X * ∏ ij, p ij
  have hQ : Q ≠ 0 := mul_ne_zero X_ne_zero (Finset.prod_ne_zero_iff.mpr fun ij _ => hp ij)
  obtain ⟨x, hx⟩ : ∃ x, Q.eval x ≠ 0 := by
    by_contra! h
    exact hQ (Polynomial.zero_of_eval_zero Q h)
  have hxprod : x * (∏ j, p j).eval x ≠ 0 := by
    simpa only [Q, eval_mul, eval_X] using hx
  have hx0 : x ≠ 0 := (mul_ne_zero_iff.mp hxprod).1
  have hpval (ij : Fin 2 × Fin 2) : (p ij).eval x ≠ 0 := by
    have hprod : (∏ j, p j).eval x ≠ 0 :=
      (mul_ne_zero_iff.mp hxprod).2
    rw [eval_prod] at hprod
    exact Finset.prod_ne_zero_iff.mp hprod ij (Finset.mem_univ _)
  let t := Units.mk0 x hx0
  refine ⟨g * diagonalHom t * k⁻¹, H.mul_mem (H.mul_mem hg (htorus t)) (H.inv_mem hk), ?_⟩
  intro i j hz
  apply hpval (i, j)
  have h : (p (i, j)).eval x = (g * diagonalHom t * k⁻¹).val i j * x := by
    simp [p, SpecialLinearGroup.coe_mul, diagonalHom_val, Matrix.mul_apply, Fin.sum_univ_two,
      t, Units.val_inv_eq_inv_val]
    field_simp
  rw [h, hz, zero_mul]

/-- The diagonal torus normalizer violates the pair exclusion. It contains the
infinite-order diagonal parameter and has no common invariant line, yet
the polynomial `X₀₀ X₁₀` vanishes on it and is nonzero at the lower transvection
of parameter one (X l.1195–1207, 5615–5619). -/
theorem diagonalNormalizer_counterexample {z : Kˣ} (hz : ¬ IsOfFinOrder z) :
    let N := Subgroup.normalizer (SpecialLinearGroup.diagonalTorus K 2 : Set SL₂)
    diagonalHom z ∈ N ∧
    (¬ ∃ v : Fin 2 → K, v ≠ 0 ∧ ∀ g ∈ N, ∃ c : K, g.val *ᵥ v = c • v) ∧
    (∀ g ∈ N, PreservesCoordinatePair g) ∧
    ∃ (P : MvPolynomial (Fin 2 × Fin 2) K) (A : SL₂),
      (∀ g ∈ N, MvPolynomial.eval (fun ij => g.val ij.1 ij.2) P = 0) ∧
      MvPolynomial.eval (fun ij => A.val ij.1 ij.2) P ≠ 0 := by
  intro N
  have hz2 : z ^ 2 ≠ 1 := fun h =>
    hz (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, h⟩)
  have : Nontrivial Kˣ := nontrivial_of_ne z 1 (by
    intro h
    exact hz2 (by simp [h]))
  have hsep := SpecialLinearGroup.diagonalTorusSeparatesCoordinates_of_exists_sq_ne_one
    ⟨z, hz2⟩ (n := 2)
  have hd : diagonalHom z ∈ N :=
    Subgroup.le_normalizer (SpecialLinearGroup.mem_diagonalTorus_iff.mpr (by
      rw [diagonalHom_val]
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all))
  let w : SL₂ := ⟨!![0, -1; 1, 0], by simp [det_fin_two_of]⟩
  have hw : w ∈ N := by
    apply (SpecialLinearGroup.mem_normalizer_diagonalTorus_iff_toGL_mem hsep).mpr
    apply TauCeti.mem_normalizer_diagonalTorus_iff_exists.mpr
    refine ⟨![-1, 1], Equiv.swap 0 1, Units.ext ?_⟩
    rw [show (SpecialLinearGroup.toGL w).val = w.val from rfl]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [w, Equiv.swap_apply_left, Equiv.swap_apply_right]
  have hpair (g : SL₂) (hg : g ∈ N) : PreservesCoordinatePair g := by
    obtain ⟨d, σ, he⟩ := TauCeti.mem_normalizer_diagonalTorus_iff_exists.mp
      ((SpecialLinearGroup.mem_normalizer_diagonalTorus_iff_toGL_mem hsep).mp hg)
    apply coordinatePair_of_columns
    · by_cases h : σ 0 = 0
      · right
        simpa [h, Matrix.GeneralLinearGroup.coe_diagonal_apply, Matrix.diagonal_apply] using
          congrArg (fun M : GL (Fin 2) K => M.val 1 0) he
      · left
        simpa [h, Ne.symm h, Matrix.GeneralLinearGroup.coe_diagonal_apply, Matrix.diagonal_apply] using
          congrArg (fun M : GL (Fin 2) K => M.val 0 0) he
    · by_cases h : σ 1 = 0
      · right
        simpa [h, Matrix.GeneralLinearGroup.coe_diagonal_apply, Matrix.diagonal_apply] using
          congrArg (fun M : GL (Fin 2) K => M.val 1 1) he
      · left
        simpa [h, Ne.symm h, Matrix.GeneralLinearGroup.coe_diagonal_apply, Matrix.diagonal_apply] using
          congrArg (fun M : GL (Fin 2) K => M.val 0 1) he
  refine ⟨hd, ?_, hpair,
    MvPolynomial.X (0, 0) * MvPolynomial.X (1, 0),
    ⟨!![1, 0; 1, 1], by simp [det_fin_two_of]⟩, ?_, by simp⟩
  · rintro ⟨v, hv, h⟩
    obtain ⟨c, hc⟩ := h w hw
    have hc0 : -v 1 = c * v 0 := by
      simpa [w, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hc 0
    have hc1 : v 0 = c * v 1 := by
      simpa [w, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hc 1
    have hv0 : v 0 ≠ 0 := fun h0 => hv (by
      have h1 : v 1 = 0 := by simpa [h0] using hc0
      ext i
      fin_cases i <;> assumption)
    have hv1 : v 1 ≠ 0 := fun h1 => hv (by
      have h0 : v 0 = 0 := by simpa [h1] using hc1
      ext i
      fin_cases i <;> assumption)
    obtain ⟨a, ha⟩ := h (diagonalHom z) hd
    have ha0 : (z : K) = a := by
      simpa [diagonalHom_val, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hv0]
        using congrFun ha 0
    have ha1 : ((z⁻¹ : Kˣ) : K) = a := by
      simpa [diagonalHom_val, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hv1]
        using congrFun ha 1
    have he : z = z⁻¹ := Units.ext (ha0.trans ha1.symm)
    exact hz2 ((pow_two z).trans ((congrArg (· * z) he).trans (inv_mul_cancel z)))
  · intro g hg
    rcases hpair g hg with h | h
    · simp [h.2]
    · simp [h.1]

end ExoticS4.Characters.TranscendentalDensity
