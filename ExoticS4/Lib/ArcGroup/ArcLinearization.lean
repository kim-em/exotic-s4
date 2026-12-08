module

public import ExoticS4.Lib.ArcGroup.ArcPresentation
public import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Order-`m` linearization of affine arc coefficients

For every `m ≥ 1`, expanding `ArcPresentation.coeff f m` separates the terms that use an
order-`m` ambient coordinate (each multiplied by order-zero factors, giving the formal partial
derivatives `pderiv v f` at order zero) from the remainder `Q_m f` involving only variables of
order strictly less than `m` (X l.6147–6163).
-/

@[expose] public noncomputable section

open scoped PowerSeries

namespace ExoticS4.ArcPresentation

open MvPolynomial

variable {k σ : Type*} [CommRing k]

/-- The truncated universal power series keeping only ambient coordinates of order `< m`. -/
def seriesFin (m : ℕ) (v : σ) : (MvPolynomial (σ × Fin m) k)⟦X⟧ :=
  PowerSeries.mk fun n => if h : n < m then X (v, ⟨n, h⟩) else 0

/-- The lower-order remainder `Q_m f` as a polynomial directly in variables of order `< m`. -/
def coeffLowerPoly (f : MvPolynomial σ k) (m : ℕ) : MvPolynomial (σ × Fin m) k :=
  PowerSeries.coeff m (aeval (seriesFin (k := k) m) f)

/-- Weight assignment `(v, j) ↦ j` on variables of order `< m`. -/
def finWeight (m : ℕ) : σ × Fin m → ℤ := fun p => (p.2.val : ℤ)

/-- Lift a lower-order variable `(v, j)` (`j < m`) into `P.Variable`. -/
def finToVar (P : ArcPresentation k σ) (m : ℕ) : σ × Fin m → P.Variable :=
  fun p => .inl (p.1, p.2.val)

/-- The lower-order remainder `Q_m f` inside `MvPolynomial P.Variable k`. -/
def coeffLower (P : ArcPresentation k σ) (f : MvPolynomial σ k) (m : ℕ) :
    MvPolynomial P.Variable k :=
  rename (P.finToVar m) (coeffLowerPoly f m)

/-- The order-0 coefficient of `f` is `f` renamed to order-0 variables. -/
theorem coeff_zero_eq_rename (P : ArcPresentation k σ) (f : MvPolynomial σ k) :
    P.coeff f 0 = rename (fun v => (.inl (v, 0) : P.Variable)) f := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp [coeff, PowerSeries.algebraMap_apply, MvPolynomial.algebraMap_eq]
  | add f g hf hg =>
    rw [coeff, map_add, map_add, map_add, ← coeff, ← coeff, hf, hg]
  | mul_X f v hf =>
    rw [coeff, map_mul (aeval P.series), PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff, ← coeff, hf, aeval_X, series,
      PowerSeries.coeff_mk, map_mul, rename_X]

private theorem coeff_aeval_congr_lt {R : Type*} [CommRing R] [Algebra k R]
    {s t : σ → R⟦X⟧} {m : ℕ}
    (hst : ∀ v n, n < m → PowerSeries.coeff n (s v) = PowerSeries.coeff n (t v))
    (f : MvPolynomial σ k) :
    ∀ n, n < m → PowerSeries.coeff n (aeval s f) = PowerSeries.coeff n (aeval t f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    intro n _
    simp
  | add f g hf hg =>
    intro n hn
    simp [hf n hn, hg n hn]
  | mul_X f v hf =>
    intro n hn
    rw [map_mul (aeval s), map_mul (aeval t), PowerSeries.coeff_mul, PowerSeries.coeff_mul,
      aeval_X, aeval_X]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hsum : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
    rw [hf p.1 (by omega), hst v p.2 (by omega)]

/-- The truncated universal series embedded inside `MvPolynomial P.Variable k`. -/
private def truncSeries (P : ArcPresentation k σ) (m : ℕ) (v : σ) :
    (MvPolynomial P.Variable k)⟦X⟧ :=
  PowerSeries.mk fun n => if n < m then X (.inl (v, n)) else 0

private theorem coeffLower_eq_trunc (P : ArcPresentation k σ) (f : MvPolynomial σ k) (m : ℕ) :
    P.coeffLower f m = PowerSeries.coeff m (aeval (P.truncSeries m) f) := by
  have hmap : (PowerSeries.mapAlgHom (rename (P.finToVar m))).comp
      (aeval (seriesFin (k := k) m)) = aeval (P.truncSeries m) := by
    ext v : 1
    simp only [AlgHom.comp_apply, aeval_X, PowerSeries.mapAlgHom_apply]
    refine PowerSeries.ext fun n => ?_
    simp only [PowerSeries.coeff_map, seriesFin, truncSeries, PowerSeries.coeff_mk,
      AlgHom.coe_toRingHom]
    split_ifs with h
    · simp [finToVar]
    · simp
  have h := DFunLike.congr_fun hmap f
  simpa only [AlgHom.comp_apply, PowerSeries.mapAlgHom_apply, PowerSeries.coeff_map,
    AlgHom.coe_toRingHom, coeffLower, coeffLowerPoly] using congrArg (PowerSeries.coeff m) h

/-- Every variable appearing in `P.coeffLower f m` has the form `.inl (v, j)` with `j < m`. -/
theorem coeffLower_vars (P : ArcPresentation k σ) (f : MvPolynomial σ k) (m : ℕ) :
    ∀ x ∈ (P.coeffLower f m).vars, ∃ v j, j < m ∧ x = .inl (v, j) := by
  intro x hx
  classical
  have hsub := MvPolynomial.vars_rename (P.finToVar m) (coeffLowerPoly f m)
  obtain ⟨⟨v, j⟩, _, rfl⟩ := Finset.mem_image.mp (hsub hx)
  exact ⟨v, j.val, j.isLt, rfl⟩

/-- `coeffLowerPoly f m` is weighted homogeneous of weight `m`. -/
theorem coeffLowerPoly_weight (f : MvPolynomial σ k) (m : ℕ) :
    IsWeightedHomogeneous (finWeight (σ := σ) m) (coeffLowerPoly f m) (m : ℤ) := by
  suffices h : ∀ n, IsWeightedHomogeneous (finWeight (σ := σ) m)
      (PowerSeries.coeff n (aeval (seriesFin (k := k) m) f)) (n : ℤ) from h m
  induction f using MvPolynomial.induction_on with
  | C a =>
    intro n
    rw [aeval_C, PowerSeries.algebraMap_apply, MvPolynomial.algebraMap_eq]
    cases n with
    | zero => simpa using isWeightedHomogeneous_C (finWeight (σ := σ) m) a
    | succ n => simp [isWeightedHomogeneous_zero]
  | add f g hf hg =>
    intro n
    simpa using (hf n).add (hg n)
  | mul_X f v hf =>
    intro n
    rw [map_mul, PowerSeries.coeff_mul, aeval_X]
    refine IsWeightedHomogeneous.sum _ _ _ fun p hp => ?_
    have hp' : (p.1 : ℤ) + (p.2 : ℤ) = n := by
      exact_mod_cast Finset.mem_antidiagonal.mp hp
    simp only [seriesFin, PowerSeries.coeff_mk]
    split_ifs with hlt
    · simpa only [finWeight, hp'] using
        (hf p.1).mul (isWeightedHomogeneous_X (R := k) (finWeight (σ := σ) m) (v, ⟨p.2, hlt⟩))
    · simp [isWeightedHomogeneous_zero]

/-- `P.coeffLower f m` is weighted homogeneous of weight `m` for `P.weight`. -/
theorem coeffLower_weight (P : ArcPresentation k σ) (f : MvPolynomial σ k) (m : ℕ) :
    IsWeightedHomogeneous P.weight (P.coeffLower f m) (m : ℤ) := by
  have hw : ∀ p : σ × Fin m, P.weight (P.finToVar m p) = finWeight m p := fun _ => rfl
  have h := coeffLowerPoly_weight f m
  rw [coeffLower]
  refine IsWeightedHomogeneous.induction_on
    (motive := fun q _ => IsWeightedHomogeneous P.weight (rename (P.finToVar m) q) (m : ℤ))
    ?_ ?_ ?_ h
  · rw [map_zero]
    exact isWeightedHomogeneous_zero k P.weight m
  · intro p q _ _ hp hq
    rw [map_add]
    exact hp.add hq
  · intro d r hd
    classical
    rw [rename_monomial]
    intro c hc
    have hce : c = Finsupp.mapDomain (P.finToVar m) d := by
      by_contra hne
      rw [coeff_monomial, ite_eq_right (Ne.symm hne)] at hc
      exact hc rfl
    rw [hce, Finsupp.weight_apply,
      Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_mul])]
    simpa only [Finsupp.weight_apply, hw] using hd

/-- Order-`m` linearization of `ArcPresentation.coeff`: for `m ≥ 1`, every order-`m` ambient
variable appears linearly with coefficient the order-zero partial derivative, plus the
lower-order remainder `P.coeffLower f m` using only variables of order `< m` (X l.6147–6163). -/
theorem coeff_linearize [Fintype σ] (P : ArcPresentation k σ)
    (f : MvPolynomial σ k) {m : ℕ} (hm : 1 ≤ m) :
    P.coeff f m =
      (∑ v : σ, P.coeff (pderiv v f) 0 * X (.inl (v, m))) + P.coeffLower f m := by
  classical
  have htrunc_lt (g : MvPolynomial σ k) (n : ℕ) (hn : n < m) :
      P.coeff g n = PowerSeries.coeff n (aeval (P.truncSeries m) g) :=
    coeff_aeval_congr_lt (fun v j hj => by simp [series, truncSeries, hj]) g n hn
  induction f using MvPolynomial.induction_on with
  | C a =>
    have h0 : P.coeff (C a) m = 0 := by
      rw [coeff, aeval_C, PowerSeries.algebraMap_apply, PowerSeries.coeff_C,
        ite_eq_right (by omega)]
    have h1 : P.coeffLower (C a) m = 0 := by
      rw [coeffLower_eq_trunc, aeval_C, PowerSeries.algebraMap_apply, PowerSeries.coeff_C,
        ite_eq_right (by omega)]
    rw [h0, h1]
    simp [coeff]
  | add f g hf hg =>
    have hadd : P.coeff (f + g) m = P.coeff f m + P.coeff g m := by simp [coeff]
    have hlow : P.coeffLower (f + g) m = P.coeffLower f m + P.coeffLower g m := by
      simp [coeffLower_eq_trunc]
    rw [hadd, hlow, hf, hg]
    simp only [map_add, coeff, add_mul, Finset.sum_add_distrib]
    abel
  | mul_X f w hf =>
    have hsub : P.coeff (f * X w) m - P.coeffLower (f * X w) m =
        (P.coeff f m - P.coeffLower f m) * X (.inl (w, 0)) +
          P.coeff f 0 * X (.inl (w, m)) := by
      rw [coeff, coeffLower_eq_trunc, map_mul (aeval P.series), map_mul (aeval (P.truncSeries m)),
        PowerSeries.coeff_mul, PowerSeries.coeff_mul, aeval_X, aeval_X, ← Finset.sum_sub_distrib]
      have h0m : (0, m) ∈ Finset.antidiagonal m := Finset.mem_antidiagonal.mpr (zero_add m)
      have hm0 : (m, 0) ∈ Finset.antidiagonal m := Finset.mem_antidiagonal.mpr (add_zero m)
      have hne : (0, m) ≠ (m, 0) := fun h => by
        have := congrArg Prod.fst h
        omega
      rw [← Finset.add_sum_erase _ _ h0m,
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, hm0⟩)]
      have hrest : ∑ p ∈ (Finset.antidiagonal m).erase (0, m) |>.erase (m, 0),
          (PowerSeries.coeff p.1 (aeval P.series f) * PowerSeries.coeff p.2 (P.series w) -
            PowerSeries.coeff p.1 (aeval (P.truncSeries m) f) *
              PowerSeries.coeff p.2 (P.truncSeries m w)) = 0 := by
        refine Finset.sum_eq_zero fun p hp => ?_
        have hp1 : p ≠ (m, 0) := (Finset.mem_erase.mp hp).1
        have hp2 : p ≠ (0, m) := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1
        have hsum : p.1 + p.2 = m :=
          Finset.mem_antidiagonal.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2
        have hlt1 : p.1 < m := by
          by_contra h
          exact hp1 (Prod.ext (by omega) (by omega))
        have hlt2 : p.2 < m := by
          by_contra h
          exact hp2 (Prod.ext (by omega) (by omega))
        have h1 := htrunc_lt f p.1 hlt1
        simp only [coeff] at h1
        simp [series, truncSeries, hlt2, h1]
      rw [hrest, add_zero]
      have hfm : PowerSeries.coeff m (aeval (P.truncSeries m) f) = P.coeffLower f m :=
        (P.coeffLower_eq_trunc f m).symm
      have hm_lt : 0 < m := by omega
      simp only [series, truncSeries, PowerSeries.coeff_mk, lt_irrefl, ite_false, mul_zero,
        sub_zero, hm_lt, ite_true, hfm, coeff]
      ring
    have hstep : P.coeff (f * X w) m =
        (P.coeff f m - P.coeffLower f m) * X (.inl (w, 0)) +
          P.coeff f 0 * X (.inl (w, m)) + P.coeffLower (f * X w) m :=
      eq_add_of_sub_eq hsub
    rw [hstep, hf, add_sub_cancel_right]
    have hderiv : ∑ v : σ, P.coeff (pderiv v (f * X w)) 0 * X (.inl (v, m)) =
        (∑ v : σ, P.coeff (pderiv v f) 0 * X (.inl (v, m))) * X (.inl (w, 0)) +
          P.coeff f 0 * X (.inl (w, m)) := by
      have hterm (v : σ) : P.coeff (pderiv v (f * X w)) 0 * X (.inl (v, m)) =
          P.coeff (pderiv v f) 0 * X (.inl (v, m)) * X (.inl (w, 0)) +
            (if v = w then P.coeff f 0 * X (.inl (v, m)) else 0) := by
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, pderiv_X]
        by_cases hvw : v = w
        · subst hvw
          simp only [Pi.single_eq_same, ↓reduceIte, mul_one, coeff, map_add, map_mul,
            PowerSeries.coeff_zero_eq_constantCoeff, aeval_X, series,
            PowerSeries.constantCoeff_mk]
          ring
        · simp only [Pi.single_eq_of_ne (Ne.symm hvw), hvw, ↓reduceIte, mul_zero, zero_add,
            add_zero, coeff, map_mul, PowerSeries.coeff_zero_eq_constantCoeff, aeval_X, series,
            PowerSeries.constantCoeff_mk]
          ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_mul]
      simp
    rw [← hderiv]

end ExoticS4.ArcPresentation
