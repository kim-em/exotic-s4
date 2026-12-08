module

public import ExoticS4.Lib.ArcGroup.ArcLinearization
public import ExoticS4.Paper.Handles.MatchedJacobian
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.Integral

/-!
# All-orders polynomial equivalence and domain transfer for matched arcs

On the ordinary open where `exteriorMinorTest a` is inverted (`pivotJacobian_isUnit`), the
order-`m` linearization of `ArcPresentation.coeff` yields by induction on `n` a weight-preserving
algebra equivalence
  `R₀[a^{[1]}, …, a^{[n]}] ≃ₐ[R₀] R₀[s₁, …, sₙ, F^{[1]}, …, F^{[n]}]`
with explicit inverse `p_m ↦ J_piv⁻¹ (F^{[m]} - J_free s_m - Q_m)`.

Quotienting by `(F^{[0]}, …, F^{[n]})` gives `A_n ≃ₐ[A₀] MvPolynomial (Fin 4 × Fin n) A₀`,
passing to all orders gives `MatchedArcs.Ring a tests false ≃ₐ[A₀] MvPolynomial (Fin 4 × ℕ+) A₀`
preserving arc weight, and whenever `A₀` is an integral domain both `MatchedArcs.Ring a tests false`
and the first-jet localization `MatchedArcs.Ring a tests true` are integral domains
(X l.6090–6177).
-/

@[expose] public noncomputable section

namespace ExoticS4.Handles.MatchedArcs

open MvPolynomial
open scoped PowerSeries

variable {k : Type} [CommRing k]

/-! ### Coordinate partition into 9 pivots and 4 free coordinates -/

/-- The four free ambient coordinates complementary to `pivotCoordinate` (X l.6147–6156). -/
def freeCoordinate (j : Fin 4) : Coordinate :=
  ![.inl .a03, .inl .a12, .inl .frame03, .inl .frame12] j

/-- Inverse map decomposing `Coordinate` into `Fin 9 ⊕ Fin 4`. -/
def coordInv : Coordinate → Fin 9 ⊕ Fin 4
  | .inr 0 => .inl 0
  | .inr 1 => .inl 1
  | .inr 2 => .inl 2
  | .inr 3 => .inl 3
  | .inl .ab45 => .inl 4
  | .inl .a45 => .inl 5
  | .inl .b45 => .inl 6
  | .inl .b12 => .inl 7
  | .inl .b03 => .inl 8
  | .inl .a03 => .inr 0
  | .inl .a12 => .inr 1
  | .inl .frame03 => .inr 2
  | .inl .frame12 => .inr 3

/-- Partition of `MatchedArcs.Coordinate` into the 9 pivot coordinates and 4 free coordinates. -/
def coordEquiv : Fin 9 ⊕ Fin 4 ≃ Coordinate where
  toFun := Sum.elim pivotCoordinate freeCoordinate
  invFun := coordInv
  left_inv := by
    rintro (i | j)
    · fin_cases i <;> rfl
    · fin_cases j <;> rfl
  right_inv := by
    rintro (h | j)
    · cases h <;> rfl
    · fin_cases j <;> rfl

/-- `MatchedArcs.Coordinate` is finite (13 coordinates). -/
@[instance_reducible] def fintypeCoordinate : Fintype Coordinate :=
  Fintype.ofEquiv (Fin 9 ⊕ Fin 4) coordEquiv

attribute [local instance] fintypeCoordinate

/-- `pivotRow` is a permutation of `Fin 9`. -/
def pivotRowEquiv : Fin 9 ≃ Fin 9 where
  toFun := pivotRow
  invFun := ![0, 1, 8, 2, 3, 7, 5, 6, 4]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

theorem sum_coordinate {M : Type*} [AddCommMonoid M] (g : Coordinate → M) :
    (∑ v : Coordinate, g v) =
      (∑ i : Fin 9, g (pivotCoordinate i)) + (∑ j : Fin 4, g (freeCoordinate j)) := by
  rw [← Equiv.sum_comp coordEquiv, Fintype.sum_sum_type]
  rfl

/-! ### Localized order-zero ambient ring `R₀` and order-zero matched ring `A₀` -/

/-- Variables of the order-0 localized ambient ring: the 13 coordinates and test inverses. -/
abbrev OrdZeroVar (tests : Set (MvPolynomial Coordinate k)) :=
  Coordinate ⊕ ordinary tests

/-- Inverse relations for the ordinary tests at order zero. -/
def ordZeroLocRelations (tests : Set (MvPolynomial Coordinate k)) :
    Set (MvPolynomial (OrdZeroVar tests) k) :=
  Set.range (fun d : ordinary tests => rename Sum.inl d.val * X (.inr d) - 1)

/-- The localized order-zero ambient ring `R₀`, inverting `ordinary tests` (X l.6147–6156). -/
abbrev AmbientZero (tests : Set (MvPolynomial Coordinate k)) :=
  MvPolynomial (OrdZeroVar tests) k ⧸ Ideal.span (ordZeroLocRelations tests)

/-- Canonical map from ordinary polynomials into the localized order-zero ambient ring `R₀`. -/
def ambientZeroMap (tests : Set (MvPolynomial Coordinate k)) :
    MvPolynomial Coordinate k →ₐ[k] AmbientZero tests :=
  (Ideal.Quotient.mkₐ k (Ideal.span (ordZeroLocRelations tests))).comp (rename Sum.inl)

/-- Formal inverse of an ordinary test inside `R₀`. -/
def ambientZeroInv (tests : Set (MvPolynomial Coordinate k)) (d : ordinary tests) :
    AmbientZero tests :=
  Ideal.Quotient.mkₐ k (Ideal.span (ordZeroLocRelations tests)) (X (.inr d))

theorem ambientZeroMap_mul_inv (tests : Set (MvPolynomial Coordinate k)) (d : ordinary tests) :
    ambientZeroMap tests d.val * ambientZeroInv tests d = 1 := by
  apply sub_eq_zero.mp
  rw [ambientZeroMap, ambientZeroInv, AlgHom.comp_apply, ← map_mul,
    ← map_one (Ideal.Quotient.mkₐ k (Ideal.span (ordZeroLocRelations tests))), ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨d, rfl⟩)

theorem ambientZeroMap_ordinary_unit (tests : Set (MvPolynomial Coordinate k))
    (d : ordinary tests) : IsUnit (ambientZeroMap tests d.val) :=
  IsUnit.of_mul_eq_one (ambientZeroInv tests d) (ambientZeroMap_mul_inv tests d)

/-- The nine order-0 matching equations in `R₀`, in `pivotRow` order. -/
def eqZero (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k)) (i : Fin 9) :
    AmbientZero tests :=
  ambientZeroMap tests (equation a (pivotRow i))

/-- The order-zero matched ring `A₀ = R₀ / (F^{[0]})` (X l.6147–6159). -/
abbrev OrderZeroRing (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k)) :=
  AmbientZero tests ⧸ Ideal.span (Set.range (eqZero a tests))

/-- Quotient map `R₀ → A₀`. -/
def ambientToOrderZero (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k)) :
    AmbientZero tests →ₐ[k] OrderZeroRing a tests :=
  Ideal.Quotient.mkₐ k (Ideal.span (Set.range (eqZero a tests)))

theorem ambientToOrderZero_eqZero (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    (i : Fin 9) : ambientToOrderZero a tests (eqZero a tests i) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩)

theorem ambientToOrderZero_equation (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    (i : Fin 9) : ambientToOrderZero a tests (ambientZeroMap tests (equation a i)) = 0 := by
  have hi : i = pivotRow (pivotRowEquiv.symm i) := (pivotRowEquiv.apply_symm_apply i).symm
  rw [hi]
  exact ambientToOrderZero_eqZero a tests (pivotRowEquiv.symm i)

/-! ### Pivot and free Jacobian blocks over `R₀` -/

/-- The 9×9 pivot Jacobian block `J_piv` evaluated in `R₀`. -/
def pivotJac (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k)) :
    Matrix (Fin 9) (Fin 9) (AmbientZero tests) :=
  (ambientZeroMap tests).toRingHom.mapMatrix (pivotJacobian a)

/-- The 9×4 free Jacobian block `J_free` evaluated in `R₀`. -/
def freeJac (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k)) :
    Matrix (Fin 9) (Fin 4) (AmbientZero tests) :=
  fun i j => ambientZeroMap tests (pderiv (freeCoordinate j) (equation a (pivotRow i)))

/-- `J_piv` is invertible in `Matrix (Fin 9) (Fin 9) R₀` once `exteriorMinorTest a` is in
`ordinary tests` (X l.6147–6156). -/
theorem pivotJac_isUnit (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    (htest : exteriorMinorTest a ∈ ordinary tests) :
    IsUnit (pivotJac a tests) :=
  pivotJacobian_isUnit a (ambientZeroMap tests).toRingHom
    (ambientZeroMap_ordinary_unit tests ⟨exteriorMinorTest a, htest⟩)

/-- The inverse pivot Jacobian `J_piv⁻¹` over `R₀`. -/
def pivotJacInv (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k)) :
    Matrix (Fin 9) (Fin 9) (AmbientZero tests) :=
  (pivotJac a tests)⁻¹

theorem pivotJac_mul_inv (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    (htest : exteriorMinorTest a ∈ ordinary tests) :
    pivotJac a tests * pivotJacInv a tests = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (pivotJac_isUnit a tests htest))

theorem pivotJacInv_mul (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    (htest : exteriorMinorTest a ∈ ordinary tests) :
    pivotJacInv a tests * pivotJac a tests = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (pivotJac_isUnit a tests htest))

/-! ### Finite-order polynomial rings, linearization, and inductive coordinate change -/

/-- Ambient polynomial ring `R₀[a^{[1]}, …, a^{[n]}]` of orders `1` through `n`. -/
abbrev PolyAmbient (tests : Set (MvPolynomial Coordinate k)) (n : ℕ) :=
  MvPolynomial (Coordinate × Fin n) (AmbientZero tests)

/-- Solved polynomial ring `R₀[s₁, …, sₙ, F^{[1]}, …, F^{[n]}]` of orders `1` through `n`. -/
abbrev PolySolved (tests : Set (MvPolynomial Coordinate k)) (n : ℕ) :=
  MvPolynomial ((Fin 4 ⊕ Fin 9) × Fin n) (AmbientZero tests)

/-- Arc weight on `PolyAmbient tests n`: order `r + 1` has weight `r + 1`. -/
def ambientWeight (n : ℕ) : Coordinate × Fin n → ℤ := fun p => (p.2.val + 1 : ℤ)

/-- Arc weight on `PolySolved tests n`: both `s_{j, r+1}` and `F_i^{[r+1]}` have weight `r + 1`. -/
def solvedWeight (n : ℕ) : (Fin 4 ⊕ Fin 9) × Fin n → ℤ := fun p => (p.2.val + 1 : ℤ)

/-- Arc weight on free variables `Fin 4 × Fin n`. -/
def freeFinWeight (n : ℕ) : Fin 4 × Fin n → ℤ := fun p => (p.2.val + 1 : ℤ)

/-- Arc weight on all-orders free variables `Fin 4 × ℕ+`. -/
def freeAllWeight : Fin 4 × ℕ+ → ℤ := fun p => (p.2.val : ℤ)

/-- An `R`-algebra hom of `MvPolynomial` rings preserves weighted homogeneity if it sends
each variable `X a` to a weighted-homogeneous polynomial of weight `w₁ a`. -/
theorem aeval_isWeightedHomogeneous {R σ τ : Type*} [CommRing R]
    {w₁ : σ → ℤ} {w₂ : τ → ℤ} {f : σ → MvPolynomial τ R}
    (hf : ∀ a, IsWeightedHomogeneous w₂ (f a) (w₁ a))
    {p : MvPolynomial σ R} {d : ℤ} (hp : IsWeightedHomogeneous w₁ p d) :
    IsWeightedHomogeneous w₂ (aeval f p) d := by
  refine IsWeightedHomogeneous.induction_on
    (motive := fun q _ => IsWeightedHomogeneous w₂ (aeval f q) d) ?_ ?_ ?_ hp
  · rw [map_zero]
    exact isWeightedHomogeneous_zero R w₂ d
  · intro q₁ q₂ _ _ h₁ h₂
    rw [map_add]
    exact h₁.add h₂
  · intro m r hm
    rw [aeval_monomial]
    have hprod : IsWeightedHomogeneous w₂ (∏ a ∈ m.support, f a ^ m a)
        (∑ a ∈ m.support, (m a : ℤ) * w₁ a) := by
      classical
      induction m.support using Finset.induction_on with
      | empty =>
        simpa using isWeightedHomogeneous_one R w₂
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha]
        have hpow : IsWeightedHomogeneous w₂ (f a ^ m a) ((m a : ℤ) * w₁ a) := by
          simpa [nsmul_eq_mul] using (hf a).pow (m a)
        exact hpow.mul ih
    have hsum : (∑ a ∈ m.support, (m a : ℤ) * w₁ a) = d := by
      rw [← hm, Finsupp.weight_apply, Finsupp.sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp
    rw [hsum] at hprod
    have hC : IsWeightedHomogeneous w₂ (algebraMap R (MvPolynomial τ R) r) 0 := by
      simpa [MvPolynomial.algebraMap_eq] using isWeightedHomogeneous_C w₂ r
    simpa [Finsupp.prod, zero_add] using hC.mul hprod

/-- `rename` preserves weighted homogeneity when weights match. -/
theorem rename_isWeightedHomogeneous {R σ τ : Type*} [CommRing R]
    {w₁ : σ → ℤ} {w₂ : τ → ℤ} {e : σ → τ} (he : ∀ a, w₂ (e a) = w₁ a)
    {p : MvPolynomial σ R} {d : ℤ} (hp : IsWeightedHomogeneous w₁ p d) :
    IsWeightedHomogeneous w₂ (rename e p) d := by
  have h : rename e = aeval (R := R) (fun a => (X (e a) : MvPolynomial τ R)) := by
    ext a : 1
    simp
  rw [h]
  exact aeval_isWeightedHomogeneous (fun a => by
    rw [← he a]; exact isWeightedHomogeneous_X R w₂ (e a)) hp

/-- `MvPolynomial.map` preserves weighted homogeneity. -/
theorem map_isWeightedHomogeneous {R S σ : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) {w : σ → ℤ} {p : MvPolynomial σ R} {d : ℤ}
    (hp : IsWeightedHomogeneous w p d) :
    IsWeightedHomogeneous w (MvPolynomial.map f p) d := by
  refine IsWeightedHomogeneous.induction_on
    (motive := fun q _ => IsWeightedHomogeneous w (MvPolynomial.map f q) d) ?_ ?_ ?_ hp
  · rw [map_zero]
    exact isWeightedHomogeneous_zero S w d
  · intro q₁ q₂ _ _ h₁ h₂
    rw [map_add]
    exact h₁.add h₂
  · intro m r hm
    rw [map_monomial]
    exact isWeightedHomogeneous_monomial w m (f r) hm

/-- Universal truncated power series in `PolyAmbient tests n` (orders `0` through `n`). -/
def ambientSeries (tests : Set (MvPolynomial Coordinate k)) (n : ℕ) (v : Coordinate) :
    (PolyAmbient tests n)⟦X⟧ :=
  PowerSeries.mk fun m =>
    match m with
    | 0 => C (ambientZeroMap tests (X v))
    | m' + 1 => if h : m' < n then X (v, ⟨m', h⟩) else 0

/-- The order-`(r + 1)` coefficient of the `i`-th matching equation (`pivotRow i`) inside
`PolyAmbient tests n`. -/
def eqPoly (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k)) (n : ℕ)
    (i : Fin 9) (r : Fin n) : PolyAmbient tests n :=
  PowerSeries.coeff (r.val + 1) (aeval (ambientSeries tests n) (equation a (pivotRow i)))

/-- Map from variables of order `< n + 1` (over `k`) into `PolyAmbient tests n`. -/
def evalLowerPoly (tests : Set (MvPolynomial Coordinate k)) (n : ℕ) :
    MvPolynomial (Coordinate × Fin (n + 1)) k →ₐ[k] PolyAmbient tests n :=
  aeval fun p =>
    match p.2.val, p.2.isLt with
    | 0, _ => C (ambientZeroMap tests (X p.1))
    | j + 1, hj => X (p.1, ⟨j, Nat.lt_of_succ_lt_succ hj⟩)

/-- The lower-order remainder `Q_{n+1}` of `equation a (pivotRow i)`, living strictly in
`PolyAmbient tests n` (variables of orders `1, …, n`). -/
def eqLower (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k)) (n : ℕ)
    (i : Fin 9) : PolyAmbient tests n :=
  evalLowerPoly tests n (ArcPresentation.coeffLowerPoly (equation a (pivotRow i)) (n + 1))

private def varToAmbient (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k)) (n : ℕ) :
    MvPolynomial (presentation a tests false).Variable k →ₐ[k] PolyAmbient tests n :=
  aeval fun v =>
    match v with
    | .inl (c, 0) => C (ambientZeroMap tests (X c))
    | .inl (c, m + 1) => if h : m < n then X (c, ⟨m, h⟩) else 0
    | .inr (.inl d) => C (ambientZeroInv tests d)
    | .inr (.inr d) => False.elim d.property

private theorem varToAmbient_coeff (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    (n : ℕ) (f : MvPolynomial Coordinate k) (m : ℕ) :
    varToAmbient a tests n ((presentation a tests false).coeff f m) =
      PowerSeries.coeff m (aeval (ambientSeries tests n) f) := by
  have hmap := ArcPresentation.mapUniversalSeries (presentation a tests false)
    (varToAmbient a tests n)
  have hs : (fun v => PowerSeries.mk fun j => varToAmbient a tests n (X (.inl (v, j)))) =
      ambientSeries tests n := by
    funext v
    refine PowerSeries.ext fun j => ?_
    cases j <;> simp [ambientSeries, varToAmbient]
  rw [hs] at hmap
  have h := DFunLike.congr_fun hmap f
  simpa only [AlgHom.comp_apply, PowerSeries.mapAlgHom_apply, PowerSeries.coeff_map,
    AlgHom.coe_toRingHom, ArcPresentation.coeff] using congrArg (PowerSeries.coeff m) h

private theorem varToAmbient_coeff_zero (a : ActiveData k)
    (tests : Set (MvPolynomial Coordinate k)) (n : ℕ) (f : MvPolynomial Coordinate k) :
    varToAmbient a tests n ((presentation a tests false).coeff f 0) =
      C (ambientZeroMap tests f) := by
  rw [ArcPresentation.coeff_zero_eq_rename]
  have h : (varToAmbient a tests n).comp (rename (fun v => (.inl (v, 0) :
      (presentation a tests false).Variable))) =
      ((IsScalarTower.toAlgHom k (AmbientZero tests) (PolyAmbient tests n)).comp
        (ambientZeroMap tests)) := by
    ext v : 1
    simp [varToAmbient, ambientZeroMap, MvPolynomial.algebraMap_eq]
  simpa [MvPolynomial.algebraMap_eq] using DFunLike.congr_fun h f

private theorem varToAmbient_coeffLower (a : ActiveData k)
    (tests : Set (MvPolynomial Coordinate k)) (n : ℕ) (f : MvPolynomial Coordinate k) :
    varToAmbient a tests (n + 1) ((presentation a tests false).coeffLower f (n + 1)) =
      rename (Prod.map id Fin.castSucc)
        (evalLowerPoly tests n (ArcPresentation.coeffLowerPoly f (n + 1))) := by
  rw [ArcPresentation.coeffLower]
  have h : (varToAmbient a tests (n + 1)).comp
      (rename ((presentation a tests false).finToVar (n + 1))) =
      ((rename (Prod.map id Fin.castSucc) :
        PolyAmbient tests n →ₐ[AmbientZero tests] PolyAmbient tests (n + 1)).restrictScalars k).comp
        (evalLowerPoly tests n) := by
    ext ⟨v, j⟩ : 1
    rcases j with ⟨j, hj⟩
    cases j with
    | zero =>
      simp [varToAmbient, ArcPresentation.finToVar, evalLowerPoly]
    | succ j =>
      have hle : j ≤ n := by omega
      simp [varToAmbient, ArcPresentation.finToVar, evalLowerPoly, hle]
  exact DFunLike.congr_fun h (ArcPresentation.coeffLowerPoly f (n + 1))

/-- Order-`(n + 1)` linearization of `eqPoly`:
`F^{[n+1]} = J_piv p_{n+1} + J_free s_{n+1} + Q_{n+1}` in `PolyAmbient tests (n + 1)`
(X l.6147–6163). -/
theorem eqPoly_last_linearize (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    (n : ℕ) (i : Fin 9) :
    eqPoly a tests (n + 1) i (Fin.last n) =
      (∑ j : Fin 9, C (pivotJac a tests i j) * X (pivotCoordinate j, Fin.last n)) +
      (∑ l : Fin 4, C (freeJac a tests i l) * X (freeCoordinate l, Fin.last n)) +
      rename (Prod.map id Fin.castSucc) (eqLower a tests n i) := by
  have hlin := ArcPresentation.coeff_linearize (presentation a tests false)
    (equation a (pivotRow i)) (Nat.succ_pos n)
  have happ := congrArg (varToAmbient a tests (n + 1)) hlin
  rw [varToAmbient_coeff, map_add, map_sum, varToAmbient_coeffLower] at happ
  have hsum : (∑ v : Coordinate,
      varToAmbient a tests (n + 1)
        ((presentation a tests false).coeff (pderiv v (equation a (pivotRow i))) 0 *
          X (.inl (v, n + 1)))) =
      (∑ j : Fin 9, C (pivotJac a tests i j) * X (pivotCoordinate j, Fin.last n)) +
      (∑ l : Fin 4, C (freeJac a tests i l) * X (freeCoordinate l, Fin.last n)) := by
    rw [sum_coordinate]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, varToAmbient_coeff_zero]
      simp [varToAmbient, pivotJac, pivotJacobian, Fin.last]
    · refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_mul, varToAmbient_coeff_zero]
      simp [varToAmbient, freeJac, Fin.last]
  rw [hsum] at happ
  exact happ

/-- Compatibility of `eqPoly` under `PolyAmbient tests n → PolyAmbient tests (n + 1)`. -/
theorem eqPoly_castSucc (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    (n : ℕ) (i : Fin 9) (r : Fin n) :
    eqPoly a tests (n + 1) i r.castSucc =
      rename (Prod.map id Fin.castSucc) (eqPoly a tests n i r) := by
  have hmap : (PowerSeries.mapAlgHom ((rename (Prod.map id Fin.castSucc) :
      PolyAmbient tests n →ₐ[AmbientZero tests] PolyAmbient tests (n + 1)).restrictScalars k)).comp
      (aeval (ambientSeries tests n)) =
      aeval (fun v => PowerSeries.mk fun m =>
        match m with
        | 0 => C (ambientZeroMap tests (X v))
        | m' + 1 => if h : m' < n then X (v, (⟨m', h⟩ : Fin n).castSucc) else 0) := by
    ext v : 1
    simp only [AlgHom.comp_apply, aeval_X, PowerSeries.mapAlgHom_apply]
    refine PowerSeries.ext fun m => ?_
    cases m with
    | zero => simp [ambientSeries]
    | succ m' =>
      simp only [PowerSeries.coeff_map, ambientSeries, PowerSeries.coeff_mk, AlgHom.coe_toRingHom]
      split_ifs <;> simp
  have hcongr : ∀ (f : MvPolynomial Coordinate k) (m : ℕ), m ≤ n →
      PowerSeries.coeff m (aeval (ambientSeries tests (n + 1)) f) =
        PowerSeries.coeff m (aeval (fun v => PowerSeries.mk fun j =>
          match j with
          | 0 => C (ambientZeroMap tests (X v))
          | j' + 1 => if h : j' < n then X (v, (⟨j', h⟩ : Fin n).castSucc) else 0) f) := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C c => intro m _; simp
    | add f g hf hg => intro m hm; simp [hf m hm, hg m hm]
    | mul_X f v hf =>
      intro m hm
      rw [map_mul (aeval _), map_mul (aeval _), PowerSeries.coeff_mul, PowerSeries.coeff_mul,
        aeval_X, aeval_X]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hsum : p.1 + p.2 = m := Finset.mem_antidiagonal.mp hp
      rw [hf p.1 (by omega)]
      cases hp2 : p.2 with
      | zero => simp [ambientSeries]
      | succ j =>
        rw [hp2] at hsum
        have hjn : j < n := by omega
        have hle : j ≤ n := by omega
        simp [ambientSeries, hjn, hle]
  have hr : r.val + 1 ≤ n := r.isLt
  rw [eqPoly, Fin.val_castSucc, hcongr _ _ hr]
  have h := congrArg (PowerSeries.coeff (r.val + 1))
    (DFunLike.congr_fun hmap (equation a (pivotRow i)))
  simpa only [AlgHom.comp_apply, PowerSeries.mapAlgHom_apply, PowerSeries.coeff_map,
    AlgHom.coe_toRingHom, AlgHom.coe_restrictScalars', eqPoly] using h.symm

/-- `eqPoly a tests n i r` is weighted homogeneous of weight `r + 1`. -/
theorem eqPoly_weight (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    (n : ℕ) (i : Fin 9) (r : Fin n) :
    IsWeightedHomogeneous (ambientWeight n) (eqPoly a tests n i r) (r.val + 1 : ℤ) := by
  suffices h : ∀ (f : MvPolynomial Coordinate k) (m : ℕ),
      IsWeightedHomogeneous (ambientWeight n)
        (PowerSeries.coeff m (aeval (ambientSeries tests n) f)) (m : ℤ) by
    simpa [eqPoly] using h (equation a (pivotRow i)) (r.val + 1)
  intro f
  induction f using MvPolynomial.induction_on with
  | C c =>
    intro m
    rw [aeval_C, PowerSeries.algebraMap_apply]
    cases m with
    | zero =>
      rw [PowerSeries.coeff_zero_C,
        IsScalarTower.algebraMap_apply k (AmbientZero tests) (PolyAmbient tests n),
        MvPolynomial.algebraMap_eq]
      exact isWeightedHomogeneous_C (ambientWeight n) _
    | succ m =>
      rw [PowerSeries.coeff_C, ite_eq_right (Nat.succ_ne_zero m)]
      exact isWeightedHomogeneous_zero (AmbientZero tests) (ambientWeight n) _
  | add f g hf hg =>
    intro m
    simpa using (hf m).add (hg m)
  | mul_X f v hf =>
    intro m
    rw [map_mul (aeval _), PowerSeries.coeff_mul, aeval_X]
    refine IsWeightedHomogeneous.sum _ _ _ fun p hp => ?_
    have hsum : p.1 + p.2 = m := Finset.mem_antidiagonal.mp hp
    have hp' : (p.1 : ℤ) + (p.2 : ℤ) = (m : ℤ) := by exact_mod_cast hsum
    cases hp2 : p.2 with
    | zero =>
      simp only [ambientSeries, PowerSeries.coeff_mk]
      have h0 := (hf p.1).mul
        (isWeightedHomogeneous_C (ambientWeight n) (ambientZeroMap tests (X v)))
      have hdeg : (p.1 : ℤ) + 0 = (m : ℤ) := by omega
      rwa [hdeg] at h0
    | succ j =>
      simp only [ambientSeries, PowerSeries.coeff_mk]
      split_ifs with hj
      · have hX := isWeightedHomogeneous_X (R := AmbientZero tests) (ambientWeight n) (v, ⟨j, hj⟩)
        have hmul := (hf p.1).mul hX
        have hdeg : (p.1 : ℤ) + ambientWeight n (v, ⟨j, hj⟩) = (m : ℤ) := by
          simp only [ambientWeight]
          omega
        rwa [hdeg] at hmul
      · rw [mul_zero]
        exact isWeightedHomogeneous_zero (AmbientZero tests) (ambientWeight n) (m : ℤ)

/-- `eqLower a tests n i` is weighted homogeneous of weight `n + 1` in `PolyAmbient tests n`. -/
theorem eqLower_weight (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    (n : ℕ) (i : Fin 9) :
    IsWeightedHomogeneous (ambientWeight n) (eqLower a tests n i) (n + 1 : ℤ) := by
  have h := ArcPresentation.coeffLowerPoly_weight (equation a (pivotRow i)) (n + 1)
  rw [eqLower]
  refine IsWeightedHomogeneous.induction_on
    (motive := fun q _ => IsWeightedHomogeneous (ambientWeight n)
      (evalLowerPoly tests n q) ((n + 1 : ℕ) : ℤ)) ?_ ?_ ?_ h
  · rw [map_zero]
    exact isWeightedHomogeneous_zero (AmbientZero tests) _ _
  · intro p q _ _ hp hq
    rw [map_add]
    exact hp.add hq
  · intro d r hd
    rw [evalLowerPoly, aeval_monomial]
    have hprod : IsWeightedHomogeneous (ambientWeight n)
        (∏ p ∈ d.support,
          (match p.2.val, p.2.isLt with
          | 0, _ => C (ambientZeroMap tests (X p.1))
          | j + 1, hj => X (p.1, ⟨j, Nat.lt_of_succ_lt_succ hj⟩)) ^ d p)
        (∑ p ∈ d.support, (d p : ℤ) * ArcPresentation.finWeight (n + 1) p) := by
      classical
      induction d.support using Finset.induction_on with
      | empty => simpa using isWeightedHomogeneous_one (AmbientZero tests) (ambientWeight n)
      | insert p s hp ih =>
        rw [Finset.prod_insert hp, Finset.sum_insert hp]
        have hvar : IsWeightedHomogeneous (ambientWeight n)
            (match p.2.val, p.2.isLt with
            | 0, _ => C (ambientZeroMap tests (X p.1))
            | j + 1, hj => X (p.1, ⟨j, Nat.lt_of_succ_lt_succ hj⟩))
            (ArcPresentation.finWeight (n + 1) p) := by
          rcases p with ⟨v, ⟨j, hj⟩⟩
          cases j with
          | zero => simpa [ArcPresentation.finWeight] using
              isWeightedHomogeneous_C (ambientWeight n) (ambientZeroMap tests (X v))
          | succ j =>
            simpa [ArcPresentation.finWeight, ambientWeight] using
              isWeightedHomogeneous_X (R := AmbientZero tests) (ambientWeight n)
                (v, ⟨j, Nat.lt_of_succ_lt_succ hj⟩)
        have hpow : IsWeightedHomogeneous (ambientWeight n)
            ((match p.2.val, p.2.isLt with
              | 0, _ => C (ambientZeroMap tests (X p.1))
              | j + 1, hj => X (p.1, ⟨j, Nat.lt_of_succ_lt_succ hj⟩)) ^ d p)
            ((d p : ℤ) * ArcPresentation.finWeight (n + 1) p) := by
          simpa [nsmul_eq_mul] using hvar.pow (d p)
        exact hpow.mul ih
    have hsum : (∑ p ∈ d.support, (d p : ℤ) * ArcPresentation.finWeight (n + 1) p) =
        ((n + 1 : ℕ) : ℤ) := by
      rw [← hd, Finsupp.weight_apply, Finsupp.sum]
      refine Finset.sum_congr rfl fun p _ => by simp
    rw [hsum] at hprod
    have hC : IsWeightedHomogeneous (ambientWeight n) (algebraMap k (PolyAmbient tests n) r) 0 := by
      rw [IsScalarTower.algebraMap_apply k (AmbientZero tests) (PolyAmbient tests n),
        MvPolynomial.algebraMap_eq]
      exact isWeightedHomogeneous_C (ambientWeight n) _
    simpa [Finsupp.prod, zero_add] using hC.mul hprod

/-- Forward substitution `R₀[s₁,…,sₙ, F^{[1]},…,F^{[n]}] →ₐ[R₀] R₀[a^{[1]},…,a^{[n]}]`:
`s_{l, r+1} ↦ a_{free l}^{[r+1]}` and `F_i^{[r+1]} ↦ eqPoly a tests n i r`. -/
def solvedToAmbient (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k)) (n : ℕ) :
    PolySolved tests n →ₐ[AmbientZero tests] PolyAmbient tests n :=
  aeval fun p =>
    match p.1 with
    | .inl l => X (freeCoordinate l, p.2)
    | .inr i => eqPoly a tests n i p.2

/-- Explicit inverse substitution `R₀[a^{[1]},…,a^{[n]}] →ₐ[R₀] R₀[s₁,…,sₙ, F^{[1]},…,F^{[n]}]`,
defined by induction on `n` via `p_m ↦ J_piv⁻¹ (F^{[m]} - J_free s_m - Q_m)` (X l.6147–6163). -/
def ambientToSolved (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k)) :
    ∀ n : ℕ, PolyAmbient tests n →ₐ[AmbientZero tests] PolySolved tests n
  | 0 => aeval fun p => Fin.elim0 p.2
  | n + 1 =>
    aeval fun p =>
      Fin.lastCases
        (match coordEquiv.symm p.1 with
        | .inr l => X (.inl l, Fin.last n)
        | .inl j =>
          ∑ i : Fin 9, C (pivotJacInv a tests j i) *
            (X (.inr i, Fin.last n) -
              (∑ l : Fin 4, C (freeJac a tests i l) * X (.inl l, Fin.last n)) -
              rename (Prod.map id Fin.castSucc) (ambientToSolved a tests n (eqLower a tests n i))))
        (fun r => rename (Prod.map id Fin.castSucc) (ambientToSolved a tests n (X (p.1, r))))
        p.2

private theorem algHom_C {R σ τ : Type*} [CommRing R]
    (f : MvPolynomial σ R →ₐ[R] MvPolynomial τ R) (r : R) : f (C r) = C r := by
  have h := f.commutes r
  simpa only [MvPolynomial.algebraMap_eq] using h

theorem solvedToAmbient_castSucc (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    (n : ℕ) (p : PolySolved tests n) :
    solvedToAmbient a tests (n + 1) (rename (Prod.map id Fin.castSucc) p) =
      rename (Prod.map id Fin.castSucc) (solvedToAmbient a tests n p) := by
  have h : (solvedToAmbient a tests (n + 1)).comp (rename (Prod.map id Fin.castSucc)) =
      (rename (Prod.map id Fin.castSucc)).comp (solvedToAmbient a tests n) := by
    ext ⟨g, r⟩ : 1
    cases g with
    | inl l => simp [solvedToAmbient]
    | inr i => simp [solvedToAmbient, eqPoly_castSucc]
  exact DFunLike.congr_fun h p

theorem ambientToSolved_castSucc (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    (n : ℕ) (p : PolyAmbient tests n) :
    ambientToSolved a tests (n + 1) (rename (Prod.map id Fin.castSucc) p) =
      rename (Prod.map id Fin.castSucc) (ambientToSolved a tests n p) := by
  have h : (ambientToSolved a tests (n + 1)).comp (rename (Prod.map id Fin.castSucc)) =
      (rename (Prod.map id Fin.castSucc)).comp (ambientToSolved a tests n) := by
    ext ⟨v, r⟩ : 1
    simp [ambientToSolved]
  exact DFunLike.congr_fun h p

theorem ambientToSolved_free_last (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    (n : ℕ) (l : Fin 4) :
    ambientToSolved a tests (n + 1) (X (freeCoordinate l, Fin.last n)) =
      X (.inl l, Fin.last n) := by
  have hsym : coordEquiv.symm (freeCoordinate l) = .inr l := coordEquiv.symm_apply_apply (.inr l)
  simp [ambientToSolved, hsym]

theorem ambientToSolved_pivot_last (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    (n : ℕ) (j : Fin 9) :
    ambientToSolved a tests (n + 1) (X (pivotCoordinate j, Fin.last n)) =
      ∑ i : Fin 9, C (pivotJacInv a tests j i) *
        (X (.inr i, Fin.last n) -
          (∑ l : Fin 4, C (freeJac a tests i l) * X (.inl l, Fin.last n)) -
          rename (Prod.map id Fin.castSucc) (ambientToSolved a tests n (eqLower a tests n i))) := by
  have hsym : coordEquiv.symm (pivotCoordinate j) = .inl j := coordEquiv.symm_apply_apply (.inl j)
  simp [ambientToSolved, hsym]

theorem ambientToSolved_comp_solvedToAmbient (a : ActiveData k)
    (tests : Set (MvPolynomial Coordinate k)) (htest : exteriorMinorTest a ∈ ordinary tests) :
    ∀ n : ℕ, (ambientToSolved a tests n).comp (solvedToAmbient a tests n) = AlgHom.id _ _
  | 0 => by ext ⟨_, r⟩ : 1; exact Fin.elim0 r
  | n + 1 => by
    have ih := ambientToSolved_comp_solvedToAmbient a tests htest n
    have hmul := pivotJac_mul_inv a tests htest
    ext ⟨g, r⟩ : 1
    refine Fin.lastCases ?_ ?_ r
    · cases g with
      | inl l =>
        simp [solvedToAmbient, ambientToSolved_free_last]
      | inr i =>
        simp only [AlgHom.comp_apply, AlgHom.id_apply, solvedToAmbient, aeval_X]
        rw [eqPoly_last_linearize, map_add, map_add, map_sum, map_sum, ambientToSolved_castSucc]
        have h1 : (∑ j : Fin 9, ambientToSolved a tests (n + 1)
            (C (pivotJac a tests i j) * X (pivotCoordinate j, Fin.last n))) =
            X (.inr i, Fin.last n) -
              (∑ l : Fin 4, C (freeJac a tests i l) * X (.inl l, Fin.last n)) -
              rename (Prod.map id Fin.castSucc)
                (ambientToSolved a tests n (eqLower a tests n i)) := by
          have hterm (j : Fin 9) : ambientToSolved a tests (n + 1)
              (C (pivotJac a tests i j) * X (pivotCoordinate j, Fin.last n)) =
              ∑ i' : Fin 9, (C (pivotJac a tests i j * pivotJacInv a tests j i')) *
                (X (.inr i', Fin.last n) -
                  (∑ l : Fin 4, C (freeJac a tests i' l) * X (.inl l, Fin.last n)) -
                  rename (Prod.map id Fin.castSucc)
                    (ambientToSolved a tests n (eqLower a tests n i'))) := by
            rw [map_mul, algHom_C, ambientToSolved_pivot_last, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i' _ => by rw [← mul_assoc, ← map_mul]
          simp_rw [hterm]
          rw [Finset.sum_comm]
          have hcollapse (i' : Fin 9) :
              (∑ j : Fin 9, C (pivotJac a tests i j * pivotJacInv a tests j i') *
                (X (.inr i', Fin.last n) -
                  (∑ l : Fin 4, C (freeJac a tests i' l) * X (.inl l, Fin.last n)) -
                  rename (Prod.map id Fin.castSucc)
                    (ambientToSolved a tests n (eqLower a tests n i')))) =
              if i = i' then
                X (.inr i', Fin.last n) -
                  (∑ l : Fin 4, C (freeJac a tests i' l) * X (.inl l, Fin.last n)) -
                  rename (Prod.map id Fin.castSucc)
                    (ambientToSolved a tests n (eqLower a tests n i'))
              else 0 := by
            rw [← Finset.sum_mul, ← map_sum (C : AmbientZero tests →+* PolySolved tests (n + 1))]
            have hentry : (∑ j : Fin 9, pivotJac a tests i j * pivotJacInv a tests j i') =
                if i = i' then 1 else 0 := by
              have h := congrFun (congrFun hmul i) i'
              simpa [Matrix.mul_apply, Matrix.one_apply] using h
            rw [hentry]
            split_ifs <;> simp
          simp_rw [hcollapse]
          simp
        have h2 : (∑ l : Fin 4, ambientToSolved a tests (n + 1)
            (C (freeJac a tests i l) * X (freeCoordinate l, Fin.last n))) =
            ∑ l : Fin 4, C (freeJac a tests i l) * X (.inl l, Fin.last n) := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [map_mul, algHom_C, ambientToSolved_free_last]
        rw [h1, h2]
        abel
    · intro r'
      simp only [AlgHom.comp_apply, AlgHom.id_apply]
      have hX : (X (g, r'.castSucc) : PolySolved tests (n + 1)) =
          rename (Prod.map id Fin.castSucc) (X (g, r')) := by simp
      rw [hX, solvedToAmbient_castSucc, ambientToSolved_castSucc]
      have hih := DFunLike.congr_fun ih (X (g, r'))
      simp only [AlgHom.comp_apply, AlgHom.id_apply] at hih
      rw [hih]

theorem solvedToAmbient_comp_ambientToSolved (a : ActiveData k)
    (tests : Set (MvPolynomial Coordinate k)) (htest : exteriorMinorTest a ∈ ordinary tests) :
    ∀ n : ℕ, (solvedToAmbient a tests n).comp (ambientToSolved a tests n) = AlgHom.id _ _
  | 0 => by ext ⟨_, r⟩ : 1; exact Fin.elim0 r
  | n + 1 => by
    have ih := solvedToAmbient_comp_ambientToSolved a tests htest n
    have hmul := pivotJacInv_mul a tests htest
    ext ⟨v, r⟩ : 1
    refine Fin.lastCases ?_ ?_ r
    · obtain ⟨g, rfl⟩ := coordEquiv.surjective v
      cases g with
      | inr l =>
        simp [coordEquiv, ambientToSolved_free_last, solvedToAmbient]
      | inl j =>
        simp only [coordEquiv, Equiv.coe_fn_mk, Sum.elim_inl, AlgHom.comp_apply, AlgHom.id_apply]
        rw [ambientToSolved_pivot_last, map_sum]
        have hterm (i : Fin 9) : solvedToAmbient a tests (n + 1)
            (C (pivotJacInv a tests j i) *
              (X (.inr i, Fin.last n) -
                (∑ l : Fin 4, C (freeJac a tests i l) * X (.inl l, Fin.last n)) -
                rename (Prod.map id Fin.castSucc)
                  (ambientToSolved a tests n (eqLower a tests n i)))) =
            ∑ j' : Fin 9, C (pivotJacInv a tests j i * pivotJac a tests i j') *
              X (pivotCoordinate j', Fin.last n) := by
          rw [map_mul, algHom_C, map_sub, map_sub, solvedToAmbient_castSucc]
          have hih := DFunLike.congr_fun ih (eqLower a tests n i)
          simp only [AlgHom.comp_apply, AlgHom.id_apply] at hih
          rw [hih]
          have hfree : solvedToAmbient a tests (n + 1)
              (∑ l : Fin 4, C (freeJac a tests i l) * X (.inl l, Fin.last n)) =
              ∑ l : Fin 4, C (freeJac a tests i l) * X (freeCoordinate l, Fin.last n) := by
            rw [map_sum]
            refine Finset.sum_congr rfl fun l _ => by
              rw [map_mul, algHom_C]
              simp [solvedToAmbient]
          have hF : solvedToAmbient a tests (n + 1) (X (.inr i, Fin.last n)) =
              eqPoly a tests (n + 1) i (Fin.last n) := by simp [solvedToAmbient]
          have hcancel :
              eqPoly a tests (n + 1) i (Fin.last n) -
                (∑ l : Fin 4, C (freeJac a tests i l) * X (freeCoordinate l, Fin.last n)) -
                rename (Prod.map id Fin.castSucc) (eqLower a tests n i) =
              ∑ j' : Fin 9, C (pivotJac a tests i j') * X (pivotCoordinate j', Fin.last n) := by
            rw [eqPoly_last_linearize]
            abel
          rw [hF, hfree, hcancel, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j' _ => by rw [← mul_assoc, ← map_mul]
        simp_rw [hterm]
        rw [Finset.sum_comm]
        have hcollapse (j' : Fin 9) :
            (∑ i : Fin 9, C (pivotJacInv a tests j i * pivotJac a tests i j') *
              X (pivotCoordinate j', Fin.last n)) =
            if j = j' then X (pivotCoordinate j', Fin.last n) else 0 := by
          rw [← Finset.sum_mul, ← map_sum (C : AmbientZero tests →+* PolyAmbient tests (n + 1))]
          have hentry : (∑ i : Fin 9, pivotJacInv a tests j i * pivotJac a tests i j') =
              if j = j' then 1 else 0 := by
            have h := congrFun (congrFun hmul j) j'
            simpa [Matrix.mul_apply, Matrix.one_apply] using h
          rw [hentry]
          split_ifs <;> simp
        simp_rw [hcollapse]
        simp
    · intro r'
      simp only [AlgHom.comp_apply, AlgHom.id_apply]
      have hX : (X (v, r'.castSucc) : PolyAmbient tests (n + 1)) =
          rename (Prod.map id Fin.castSucc) (X (v, r')) := by simp
      rw [hX, ambientToSolved_castSucc, solvedToAmbient_castSucc]
      have hih := DFunLike.congr_fun ih (X (v, r'))
      simp only [AlgHom.comp_apply, AlgHom.id_apply] at hih
      rw [hih]

/-- The inductive weight-preserving `R₀`-algebra equivalence
`R₀[a^{[1]}, …, a^{[n]}] ≃ₐ[R₀] R₀[s₁, …, sₙ, F^{[1]}, …, F^{[n]}]` (X l.6147–6163). -/
def coordChangeEquiv (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    (htest : exteriorMinorTest a ∈ ordinary tests) (n : ℕ) :
    PolyAmbient tests n ≃ₐ[AmbientZero tests] PolySolved tests n :=
  AlgEquiv.ofAlgHom (ambientToSolved a tests n) (solvedToAmbient a tests n)
    (ambientToSolved_comp_solvedToAmbient a tests htest n)
    (solvedToAmbient_comp_ambientToSolved a tests htest n)

/-- `solvedToAmbient` preserves arc weight. -/
theorem solvedToAmbient_weight (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    (n : ℕ) {p : PolySolved tests n} {d : ℤ}
    (hp : IsWeightedHomogeneous (solvedWeight n) p d) :
    IsWeightedHomogeneous (ambientWeight n) (solvedToAmbient a tests n p) d := by
  refine aeval_isWeightedHomogeneous (fun ⟨g, r⟩ => ?_) hp
  cases g with
  | inl l =>
    simpa [solvedWeight, ambientWeight] using
      isWeightedHomogeneous_X (R := AmbientZero tests) (ambientWeight n) (freeCoordinate l, r)
  | inr i =>
    simpa [solvedWeight] using eqPoly_weight a tests n i r

/-- `ambientToSolved` preserves arc weight. -/
theorem ambientToSolved_weight (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k)) :
    ∀ (n : ℕ) {p : PolyAmbient tests n} {d : ℤ},
      IsWeightedHomogeneous (ambientWeight n) p d →
      IsWeightedHomogeneous (solvedWeight n) (ambientToSolved a tests n p) d
  | 0, p, d, hp => by
    refine aeval_isWeightedHomogeneous (fun ⟨_, r⟩ => Fin.elim0 r) hp
  | n + 1, p, d, hp => by
    refine aeval_isWeightedHomogeneous (fun ⟨v, r⟩ => ?_) hp
    refine Fin.lastCases ?_ ?_ r
    · obtain ⟨g, rfl⟩ := coordEquiv.surjective v
      cases g with
      | inr l =>
        have hsym : coordEquiv.symm (coordEquiv (.inr l)) = .inr l :=
          coordEquiv.symm_apply_apply (.inr l)
        simp only [Fin.lastCases_last, hsym]
        simpa [ambientWeight, solvedWeight] using
          isWeightedHomogeneous_X (R := AmbientZero tests) (solvedWeight (n + 1))
            (.inl l, Fin.last n)
      | inl j =>
        have hsym : coordEquiv.symm (coordEquiv (.inl j)) = .inl j :=
          coordEquiv.symm_apply_apply (.inl j)
        simp only [Fin.lastCases_last, hsym, ambientWeight, Fin.val_last]
        refine IsWeightedHomogeneous.sum _ _ _ fun i _ => ?_
        have hC := isWeightedHomogeneous_C (solvedWeight (n + 1)) (pivotJacInv a tests j i)
        have hF : IsWeightedHomogeneous (solvedWeight (n + 1))
            (X (.inr i, Fin.last n) : PolySolved tests (n + 1)) (n + 1 : ℤ) := by
          simpa [solvedWeight] using isWeightedHomogeneous_X (R := AmbientZero tests)
            (solvedWeight (n + 1)) (.inr i, Fin.last n)
        have hfree : IsWeightedHomogeneous (solvedWeight (n + 1))
            (∑ l : Fin 4, C (freeJac a tests i l) * X (.inl l, Fin.last n)) (n + 1 : ℤ) := by
          refine IsWeightedHomogeneous.sum _ _ _ fun l _ => ?_
          have hCl := isWeightedHomogeneous_C (solvedWeight (n + 1)) (freeJac a tests i l)
          have hXl : IsWeightedHomogeneous (solvedWeight (n + 1))
              (X (.inl l, Fin.last n) : PolySolved tests (n + 1)) (n + 1 : ℤ) := by
            simpa [solvedWeight] using isWeightedHomogeneous_X (R := AmbientZero tests)
              (solvedWeight (n + 1)) (.inl l, Fin.last n)
          simpa [zero_add] using hCl.mul hXl
        have hQ : IsWeightedHomogeneous (solvedWeight (n + 1))
            (rename (Prod.map id Fin.castSucc)
              (ambientToSolved a tests n (eqLower a tests n i))) (n + 1 : ℤ) :=
          rename_isWeightedHomogeneous (fun _ => rfl)
            (ambientToSolved_weight a tests n (eqLower_weight a tests n i))
        simpa [zero_add] using hC.mul ((hF.sub hfree).sub hQ)
    · intro r'
      simp only [Fin.lastCases_castSucc]
      have hX := isWeightedHomogeneous_X (R := AmbientZero tests) (ambientWeight n) (v, r')
      exact rename_isWeightedHomogeneous (fun _ => rfl) (ambientToSolved_weight a tests n hX)

/-! ### Finite-order quotient `A_n ≃ₐ[A₀] MvPolynomial (Fin 4 × Fin n) A₀` -/

/-- The ideal `(F^{[0]}, F^{[1]}, …, F^{[n]})` in `PolyAmbient tests n`. -/
def finiteOrderIdeal (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k)) (n : ℕ) :
    Ideal (PolyAmbient tests n) :=
  Ideal.span (Set.range (fun i : Fin 9 => C (eqZero a tests i)) ∪
    Set.range (fun p : Fin 9 × Fin n => eqPoly a tests n p.1 p.2))

/-- The finite-order matched ring `A_n = R₀[a^{[1]}, …, a^{[n]}] / (F^{[0]}, …, F^{[n]})`. -/
abbrev OrderRing (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k)) (n : ℕ) :=
  PolyAmbient tests n ⧸ finiteOrderIdeal a tests n

/-- Canonical map `A₀ →ₐ[k] A_n`. -/
def orderZeroToOrderRing (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k)) (n : ℕ) :
    OrderZeroRing a tests →ₐ[k] OrderRing a tests n :=
  Ideal.Quotient.liftₐ (Ideal.span (Set.range (eqZero a tests)))
    ((Ideal.Quotient.mkₐ k (finiteOrderIdeal a tests n)).comp
      (IsScalarTower.toAlgHom k (AmbientZero tests) (PolyAmbient tests n)))
    fun r hr => by
      have hle : Ideal.span (Set.range (eqZero a tests)) ≤
          RingHom.ker ((Ideal.Quotient.mkₐ k (finiteOrderIdeal a tests n)).comp
            (IsScalarTower.toAlgHom k (AmbientZero tests) (PolyAmbient tests n))).toRingHom := by
        apply Ideal.span_le.mpr
        rintro _ ⟨i, rfl⟩
        simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
          AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', MvPolynomial.algebraMap_eq]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inl ⟨i, rfl⟩))
      exact hle hr

/-- `A_n` as an `A₀`-algebra. -/
@[instance_reducible] def orderRingAlgebra (a : ActiveData k)
    (tests : Set (MvPolynomial Coordinate k)) (n : ℕ) :
    Algebra (OrderZeroRing a tests) (OrderRing a tests n) :=
  (orderZeroToOrderRing a tests n).toRingHom.toAlgebra

/-- Project `PolySolved tests n` to `MvPolynomial (Fin 4 × Fin n) A₀` by killing `F^{[0]}` and
all `F_i^{[r+1]}`. -/
def solvedToFree (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k)) (n : ℕ) :
    PolySolved tests n →ₐ[k] MvPolynomial (Fin 4 × Fin n) (OrderZeroRing a tests) :=
  ((aeval (R := OrderZeroRing a tests)
      (fun p : (Fin 4 ⊕ Fin 9) × Fin n =>
        match p.1 with
        | .inl l => (X (l, p.2) : MvPolynomial (Fin 4 × Fin n) (OrderZeroRing a tests))
        | .inr _ => 0)).restrictScalars k).comp
    (MvPolynomial.mapAlgHom (ambientToOrderZero a tests))

@[simp] theorem solvedToFree_C (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    (n : ℕ) (r : AmbientZero tests) :
    solvedToFree a tests n (C r) = C (ambientToOrderZero a tests r) := by
  simp [solvedToFree, MvPolynomial.algebraMap_eq]

@[simp] theorem solvedToFree_X_inl (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    (n : ℕ) (l : Fin 4) (r : Fin n) :
    solvedToFree a tests n (X (.inl l, r)) = X (l, r) := by
  simp [solvedToFree]

@[simp] theorem solvedToFree_X_inr (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    (n : ℕ) (i : Fin 9) (r : Fin n) :
    solvedToFree a tests n (X (.inr i, r)) = 0 := by
  simp [solvedToFree]

theorem solvedToFree_weight (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k)) (n : ℕ)
    {p : PolySolved tests n} {d : ℤ} (hp : IsWeightedHomogeneous (solvedWeight n) p d) :
    IsWeightedHomogeneous (freeFinWeight n) (solvedToFree a tests n p) d := by
  have h1 : IsWeightedHomogeneous (solvedWeight n)
      (MvPolynomial.map (ambientToOrderZero a tests).toRingHom p) d :=
    map_isWeightedHomogeneous _ hp
  refine aeval_isWeightedHomogeneous (fun ⟨g, r⟩ => ?_) h1
  cases g with
  | inl l =>
    simpa [solvedWeight, freeFinWeight] using
      isWeightedHomogeneous_X (R := OrderZeroRing a tests) (freeFinWeight n) (l, r)
  | inr i =>
    exact isWeightedHomogeneous_zero (OrderZeroRing a tests) (freeFinWeight n) _

/-- Forward map `A_n →ₐ[k] MvPolynomial (Fin 4 × Fin n) A₀`. -/
def orderRingToFree (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    (htest : exteriorMinorTest a ∈ ordinary tests) (n : ℕ) :
    OrderRing a tests n →ₐ[k] MvPolynomial (Fin 4 × Fin n) (OrderZeroRing a tests) :=
  Ideal.Quotient.liftₐ (finiteOrderIdeal a tests n)
    ((solvedToFree a tests n).comp ((ambientToSolved a tests n).restrictScalars k))
    fun p hp => by
      have hle : finiteOrderIdeal a tests n ≤
          RingHom.ker ((solvedToFree a tests n).comp
            ((ambientToSolved a tests n).restrictScalars k)).toRingHom := by
        apply Ideal.span_le.mpr
        rintro _ (⟨i, rfl⟩ | ⟨⟨i, r⟩, rfl⟩)
        · simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe,
            AlgHom.coe_toRingHom, AlgHom.comp_apply, AlgHom.coe_restrictScalars', algHom_C,
            solvedToFree_C, ambientToOrderZero_eqZero, map_zero]
        · simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe,
            AlgHom.coe_toRingHom, AlgHom.comp_apply, AlgHom.coe_restrictScalars']
          have hinv := DFunLike.congr_fun
            (ambientToSolved_comp_solvedToAmbient a tests htest n) (X (.inr i, r))
          simp only [AlgHom.comp_apply, AlgHom.id_apply, solvedToAmbient, aeval_X] at hinv
          rw [hinv, solvedToFree_X_inr]
      exact hle hp

/-- Inverse `A₀`-algebra map `MvPolynomial (Fin 4 × Fin n) A₀ →ₐ[A₀] A_n`. -/
def freeToOrderRing (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k)) (n : ℕ) :
    letI := orderRingAlgebra a tests n
    MvPolynomial (Fin 4 × Fin n) (OrderZeroRing a tests) →ₐ[OrderZeroRing a tests]
      OrderRing a tests n :=
  letI := orderRingAlgebra a tests n
  aeval fun p => Ideal.Quotient.mkₐ k (finiteOrderIdeal a tests n) (X (freeCoordinate p.1, p.2))

/-- Finite-order quotient equivalence `A_n ≃ₐ[A₀] MvPolynomial (Fin 4 × Fin n) A₀`
(X l.6147–6163). -/
def orderRingEquiv (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    (htest : exteriorMinorTest a ∈ ordinary tests) (n : ℕ) :
    letI := orderRingAlgebra a tests n
    OrderRing a tests n ≃ₐ[OrderZeroRing a tests]
      MvPolynomial (Fin 4 × Fin n) (OrderZeroRing a tests) := by
  letI := orderRingAlgebra a tests n
  have hcomp_left : ∀ x : OrderRing a tests n,
      freeToOrderRing a tests n (orderRingToFree a tests htest n x) = x := by
    intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective k (finiteOrderIdeal a tests n) x
    obtain ⟨q, rfl⟩ := (coordChangeEquiv a tests htest n).symm.surjective p
    have hring : ((freeToOrderRing a tests n).toRingHom.comp
          (orderRingToFree a tests htest n).toRingHom).comp
        ((Ideal.Quotient.mk (finiteOrderIdeal a tests n)).comp
          (solvedToAmbient a tests n).toRingHom) =
        (Ideal.Quotient.mk (finiteOrderIdeal a tests n)).comp
          (solvedToAmbient a tests n).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r0
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, algHom_C]
        change freeToOrderRing a tests n (solvedToFree a tests n (ambientToSolved a tests n (C r0)))
          = Ideal.Quotient.mk (finiteOrderIdeal a tests n) (C r0)
        rw [algHom_C, MvPolynomial.algebraMap_eq, solvedToFree_C, freeToOrderRing, aeval_C]
        rfl
      · rintro ⟨g, r⟩
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
        change freeToOrderRing a tests n
          (solvedToFree a tests n
            (ambientToSolved a tests n (solvedToAmbient a tests n (X (g, r))))) =
          Ideal.Quotient.mk (finiteOrderIdeal a tests n) (solvedToAmbient a tests n (X (g, r)))
        have hinv := DFunLike.congr_fun
          (ambientToSolved_comp_solvedToAmbient a tests htest n) (X (g, r))
        simp only [AlgHom.comp_apply, AlgHom.id_apply] at hinv
        rw [hinv]
        cases g with
        | inl l =>
          simp [solvedToFree_X_inl, freeToOrderRing, solvedToAmbient]
        | inr i =>
          rw [solvedToFree_X_inr, map_zero]
          simp only [solvedToAmbient, aeval_X]
          symm
          exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inr ⟨(i, r), rfl⟩))
    exact DFunLike.congr_fun hring q
  have hcomp_right : ∀ y : MvPolynomial (Fin 4 × Fin n) (OrderZeroRing a tests),
      orderRingToFree a tests htest n (freeToOrderRing a tests n y) = y := by
    have hring : (orderRingToFree a tests htest n).toRingHom.comp
        (freeToOrderRing a tests n).toRingHom = RingHom.id _ := by
      apply MvPolynomial.ringHom_ext
      · intro a0
        obtain ⟨r0, rfl⟩ := Ideal.Quotient.mkₐ_surjective k _ a0
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
          RingHom.id_apply, freeToOrderRing, aeval_C]
        change solvedToFree a tests n (ambientToSolved a tests n (C r0)) =
          C (ambientToOrderZero a tests r0)
        rw [algHom_C, MvPolynomial.algebraMap_eq, solvedToFree_C]
      · rintro ⟨l, r⟩
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
          RingHom.id_apply, freeToOrderRing, aeval_X]
        change solvedToFree a tests n (ambientToSolved a tests n (X (freeCoordinate l, r))) =
          X (l, r)
        have hinv := DFunLike.congr_fun
          (ambientToSolved_comp_solvedToAmbient a tests htest n) (X (.inl l, r))
        simp only [AlgHom.comp_apply, AlgHom.id_apply, solvedToAmbient, aeval_X] at hinv
        rw [hinv, solvedToFree_X_inl]
    exact DFunLike.congr_fun hring
  have hcomm : ∀ a0 : OrderZeroRing a tests,
      orderRingToFree a tests htest n (algebraMap (OrderZeroRing a tests) (OrderRing a tests n) a0)
        = C a0 := fun a0 => by
    have h := hcomp_right (C a0)
    simpa [freeToOrderRing, MvPolynomial.algebraMap_eq] using h
  exact
    { toFun := orderRingToFree a tests htest n
      invFun := freeToOrderRing a tests n
      left_inv := hcomp_left
      right_inv := hcomp_right
      map_mul' := map_mul _
      map_add' := map_add _
      map_smul' := fun a0 x => by
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, hcomm a0, MvPolynomial.algebraMap_eq] }

/-! ### All-orders polynomial equivalence -/

/-- Lift `MvPolynomial (Fin 4 × Fin n) A₀` to `MvPolynomial (Fin 4 × ℕ+) A₀`. -/
def freeFinToAll (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k)) (n : ℕ) :
    MvPolynomial (Fin 4 × Fin n) (OrderZeroRing a tests) →ₐ[OrderZeroRing a tests]
      MvPolynomial (Fin 4 × ℕ+) (OrderZeroRing a tests) :=
  rename fun p => (p.1, ⟨p.2.val + 1, Nat.succ_pos _⟩)

theorem freeFinToAll_castSucc (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    (n : ℕ) (p : MvPolynomial (Fin 4 × Fin n) (OrderZeroRing a tests)) :
    freeFinToAll a tests (n + 1) (rename (Prod.map id Fin.castSucc) p) =
      freeFinToAll a tests n p := by
  have h : (freeFinToAll a tests (n + 1)).comp (rename (Prod.map id Fin.castSucc)) =
      freeFinToAll a tests n := by
    ext ⟨l, r⟩ : 1
    simp [freeFinToAll]
  exact DFunLike.congr_fun h p

private theorem solvedToFree_castSucc (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    (n : ℕ) (p : PolySolved tests n) :
    solvedToFree a tests (n + 1) (rename (Prod.map id Fin.castSucc) p) =
      rename (Prod.map id Fin.castSucc) (solvedToFree a tests n p) := by
  have hring : (solvedToFree a tests (n + 1)).toRingHom.comp
        (rename (Prod.map id Fin.castSucc)).toRingHom =
      (rename (Prod.map id Fin.castSucc)).toRingHom.comp (solvedToFree a tests n).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r0
      simp
    · rintro ⟨g, r⟩
      cases g <;> simp
  exact DFunLike.congr_fun hring p

/-- Value of ambient coordinate `(v, m)` in `MvPolynomial (Fin 4 × ℕ+) A₀`. -/
def solveCoordAll (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    (v : Coordinate) (m : ℕ) : MvPolynomial (Fin 4 × ℕ+) (OrderZeroRing a tests) :=
  match m with
  | 0 => C (ambientToOrderZero a tests (ambientZeroMap tests (X v)))
  | n + 1 => freeFinToAll a tests (n + 1)
      (solvedToFree a tests (n + 1) (ambientToSolved a tests (n + 1) (X (v, Fin.last n))))

private theorem solveCoordAll_eq_of_lt (a : ActiveData k)
    (tests : Set (MvPolynomial Coordinate k)) (v : Coordinate) :
    ∀ {n m : ℕ} (hm : m < n),
      freeFinToAll a tests n (solvedToFree a tests n (ambientToSolved a tests n (X (v, ⟨m, hm⟩)))) =
        solveCoordAll a tests v (m + 1)
  | 0, _, hm => absurd hm (Nat.not_lt_zero _)
  | n + 1, m, hm => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
    · have hcast : (X (v, ⟨m, hm⟩) : PolyAmbient tests (n + 1)) =
          rename (Prod.map id Fin.castSucc) (X (v, ⟨m, hlt⟩)) := by
        simp [Fin.castSucc]
      rw [hcast, ambientToSolved_castSucc, solvedToFree_castSucc, freeFinToAll_castSucc]
      exact solveCoordAll_eq_of_lt a tests v hlt
    · rfl

private theorem solveCoordAll_weight (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    (v : Coordinate) (m : ℕ) :
    IsWeightedHomogeneous freeAllWeight (solveCoordAll a tests v m) (m : ℤ) := by
  cases m with
  | zero =>
    exact isWeightedHomogeneous_C freeAllWeight _
  | succ n =>
    rw [solveCoordAll]
    have hX : IsWeightedHomogeneous (ambientWeight (n + 1))
        (X (v, Fin.last n) : PolyAmbient tests (n + 1)) ((n + 1 : ℕ) : ℤ) := by
      simpa [ambientWeight] using
        isWeightedHomogeneous_X (R := AmbientZero tests) (ambientWeight (n + 1)) (v, Fin.last n)
    have h1 := ambientToSolved_weight a tests (n + 1) hX
    have h2 := solvedToFree_weight a tests (n + 1) h1
    exact rename_isWeightedHomogeneous (fun _ => rfl) h2

private theorem freeAllPoint_coeff_zero (a : ActiveData k)
    (tests : Set (MvPolynomial Coordinate k)) (f : MvPolynomial Coordinate k) :
    PowerSeries.coeff 0
      (aeval (fun v => PowerSeries.mk (solveCoordAll a tests v)) f) =
      C (ambientToOrderZero a tests (ambientZeroMap tests f)) := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C, PowerSeries.algebraMap_apply, PowerSeries.coeff_zero_C,
      IsScalarTower.algebraMap_apply k (OrderZeroRing a tests)
        (MvPolynomial (Fin 4 × ℕ+) (OrderZeroRing a tests)),
      MvPolynomial.algebraMap_eq]
    simp
  | add f g hf hg =>
    rw [map_add, map_add, map_add, map_add, map_add, hf, hg]
  | mul_X f v hf =>
    rw [map_mul (aeval _), PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff, hf, aeval_X, PowerSeries.coeff_mk,
      solveCoordAll, map_mul, map_mul, map_mul]

/-- The universal point of `presentation a tests false` in `MvPolynomial (Fin 4 × ℕ+) A₀`. -/
def freeAllPoint (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    (htest : exteriorMinorTest a ∈ ordinary tests) :
    (presentation a tests false).Point (MvPolynomial (Fin 4 × ℕ+) (OrderZeroRing a tests)) where
  val v := PowerSeries.mk (solveCoordAll a tests v)
  satisfies := by
    rintro ⟨_, ⟨i, rfl⟩⟩
    refine PowerSeries.ext fun m => ?_
    rw [map_zero]
    cases m with
    | zero =>
      rw [freeAllPoint_coeff_zero, ambientToOrderZero_equation, map_zero]
    | succ n =>
      let φ : PolyAmbient tests (n + 1) →ₐ[k]
          MvPolynomial (Fin 4 × ℕ+) (OrderZeroRing a tests) :=
        ((freeFinToAll a tests (n + 1)).restrictScalars k).comp
          ((solvedToFree a tests (n + 1)).comp
            ((ambientToSolved a tests (n + 1)).restrictScalars k))
      have hφ_series : ∀ (f : MvPolynomial Coordinate k) (r : ℕ), r ≤ n + 1 →
          PowerSeries.coeff r
            (aeval (fun v => PowerSeries.mk (solveCoordAll a tests v)) f) =
          φ (PowerSeries.coeff r (aeval (ambientSeries tests (n + 1)) f)) := by
        intro f
        induction f using MvPolynomial.induction_on with
        | C c =>
          intro r _
          cases r with
          | zero =>
            rw [aeval_C, aeval_C, PowerSeries.algebraMap_apply, PowerSeries.algebraMap_apply,
              PowerSeries.coeff_zero_C, PowerSeries.coeff_zero_C, AlgHom.commutes]
          | succ r =>
            simp [PowerSeries.algebraMap_apply]
        | add f g hf hg =>
          intro r hr
          rw [map_add, map_add, map_add, map_add, map_add, hf r hr, hg r hr]
        | mul_X f v hf =>
          intro r hr
          rw [map_mul (aeval _), map_mul (aeval _), PowerSeries.coeff_mul, PowerSeries.coeff_mul,
            aeval_X, aeval_X, map_sum]
          refine Finset.sum_congr rfl fun p hp => ?_
          have hsum : p.1 + p.2 = r := Finset.mem_antidiagonal.mp hp
          rw [map_mul, hf p.1 (by omega)]
          congr 1
          cases hp2 : p.2 with
          | zero =>
            simp only [PowerSeries.coeff_mk, ambientSeries, solveCoordAll, φ, AlgHom.comp_apply,
              AlgHom.coe_restrictScalars', algHom_C, solvedToFree_C, freeFinToAll]
          | succ j =>
            rw [hp2] at hsum
            have hlt : j < n + 1 := by omega
            simp only [PowerSeries.coeff_mk, ambientSeries, hlt, ↓reduceDIte, φ, AlgHom.comp_apply,
              AlgHom.coe_restrictScalars']
            exact (solveCoordAll_eq_of_lt a tests v hlt).symm
      rw [hφ_series (equation a i) (n + 1) le_rfl]
      have hi : i = pivotRow (pivotRowEquiv.symm i) := (pivotRowEquiv.apply_symm_apply i).symm
      rw [hi]
      change φ (eqPoly a tests (n + 1) (pivotRowEquiv.symm i) (Fin.last n)) = 0
      have hinv := DFunLike.congr_fun
        (ambientToSolved_comp_solvedToAmbient a tests htest (n + 1))
        (X (.inr (pivotRowEquiv.symm i), Fin.last n))
      simp only [AlgHom.comp_apply, AlgHom.id_apply, solvedToAmbient, aeval_X] at hinv
      simp [φ, hinv]
  ordinaryInv d := C (ambientToOrderZero a tests (ambientZeroInv tests ⟨d.val, d.property⟩))
  ordinary_inv d := by
    rw [freeAllPoint_coeff_zero, ← map_mul, ← map_mul]
    have h := ambientZeroMap_mul_inv tests ⟨d.val, d.property⟩
    simpa [ambientZeroInv] using congrArg (fun r => C (ambientToOrderZero a tests r)) h
  firstInv d := False.elim d.property
  first_inv d := False.elim d.property

/-- Forward map `Ring a tests false →ₐ[k] MvPolynomial (Fin 4 × ℕ+) A₀`. -/
def ringFalseToFreeAll (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    (htest : exteriorMinorTest a ∈ ordinary tests) :
    Ring a tests false →ₐ[k] MvPolynomial (Fin 4 × ℕ+) (OrderZeroRing a tests) :=
  (freeAllPoint a tests htest).eval (presentation a tests false)

/-- Evaluation of order-0 variables and ordinary test inverses in `Ring a tests false`. -/
def ambientZeroToArcAux (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k)) :
    MvPolynomial (OrdZeroVar tests) k →ₐ[k] Ring a tests false :=
  aeval fun v =>
    match v with
    | .inl c => (presentation a tests false).read (X c) 0
    | .inr d => Ideal.Quotient.mkₐ k (Ideal.span (presentation a tests false).relations)
        (X (.inr (.inl d)))

/-- Canonical `k`-algebra map `R₀ →ₐ[k] Ring a tests false`. -/
def ambientZeroToArc (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k)) :
    AmbientZero tests →ₐ[k] Ring a tests false :=
  Ideal.Quotient.liftₐ (Ideal.span (ordZeroLocRelations tests)) (ambientZeroToArcAux a tests)
    fun p hp => by
      let P := presentation a tests false
      have hle : Ideal.span (ordZeroLocRelations tests) ≤
          RingHom.ker (ambientZeroToArcAux a tests).toRingHom := by
        apply Ideal.span_le.mpr
        rintro _ ⟨d, rfl⟩
        rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
          map_sub, map_mul, map_one]
        have hfX : ambientZeroToArcAux a tests (X (.inr d)) =
            Ideal.Quotient.mkₐ k (Ideal.span P.relations) (X (.inr (.inl d))) := by
          simp [ambientZeroToArcAux, P]
        have hren : ambientZeroToArcAux a tests (rename Sum.inl d.val) = P.read d.val 0 := by
          rw [show ambientZeroToArcAux a tests (rename Sum.inl d.val) =
            ((ambientZeroToArcAux a tests).comp (rename Sum.inl)) d.val from rfl]
          have hcomp : (ambientZeroToArcAux a tests).comp (rename Sum.inl) =
              (Ideal.Quotient.mkₐ k (Ideal.span P.relations)).comp
                (rename (fun c => (.inl (c, 0) : P.Variable))) := by
            ext c : 1
            simp [ambientZeroToArcAux, ArcPresentation.read, ArcPresentation.coeff_zero_eq_rename,
              P]
          rw [hcomp, AlgHom.comp_apply, ← ArcPresentation.coeff_zero_eq_rename]
          rfl
        rw [hren, hfX, ArcPresentation.read, ← map_mul,
          ← map_one (Ideal.Quotient.mkₐ k (Ideal.span P.relations)), ← map_sub]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inl (Or.inr ⟨d, rfl⟩)))
      exact hle hp

private theorem ambientZeroToArc_mk_inl (a : ActiveData k)
    (tests : Set (MvPolynomial Coordinate k)) (c : Coordinate) :
    ambientZeroToArc a tests
      (Ideal.Quotient.mkₐ k (Ideal.span (ordZeroLocRelations tests)) (X (.inl c))) =
      (presentation a tests false).read (X c) 0 := by
  dsimp only [ambientZeroToArc]
  rw [← AlgHom.comp_apply, Ideal.Quotient.liftₐ_comp]
  simp [ambientZeroToArcAux]

private theorem ambientZeroToArc_mk_inr (a : ActiveData k)
    (tests : Set (MvPolynomial Coordinate k)) (d : ordinary tests) :
    ambientZeroToArc a tests
      (Ideal.Quotient.mkₐ k (Ideal.span (ordZeroLocRelations tests)) (X (.inr d))) =
      Ideal.Quotient.mkₐ k (Ideal.span (presentation a tests false).relations)
        (X (.inr (.inl d))) := by
  dsimp only [ambientZeroToArc]
  rw [← AlgHom.comp_apply, Ideal.Quotient.liftₐ_comp]
  simp [ambientZeroToArcAux]

theorem ambientZeroToArc_map (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    (f : MvPolynomial Coordinate k) :
    ambientZeroToArc a tests (ambientZeroMap tests f) =
      (presentation a tests false).read f 0 := by
  let P := presentation a tests false
  have h : (ambientZeroToArc a tests).comp (ambientZeroMap tests) =
      (Ideal.Quotient.mkₐ k (Ideal.span P.relations)).comp
        (rename (fun c => (.inl (c, 0) : P.Variable))) := by
    ext c : 1
    simp only [AlgHom.comp_apply, ambientZeroMap, rename_X]
    rw [ambientZeroToArc_mk_inl]
    simp [ArcPresentation.read, ArcPresentation.coeff_zero_eq_rename, P]
  have h' := DFunLike.congr_fun h f
  simpa [ArcPresentation.read, ArcPresentation.coeff_zero_eq_rename, P] using h'

/-- Canonical `k`-algebra map `A₀ →ₐ[k] Ring a tests false`. -/
def orderZeroToArc (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k)) :
    OrderZeroRing a tests →ₐ[k] Ring a tests false :=
  Ideal.Quotient.liftₐ (Ideal.span (Set.range (eqZero a tests))) (ambientZeroToArc a tests)
    fun r hr => by
      have hle : Ideal.span (Set.range (eqZero a tests)) ≤
          RingHom.ker (ambientZeroToArc a tests).toRingHom := by
        apply Ideal.span_le.mpr
        rintro _ ⟨i, rfl⟩
        simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
          eqZero, ambientZeroToArc_map]
        exact (presentation a tests false).read_eq_zero
          ⟨equation a (pivotRow i), ⟨pivotRow i, rfl⟩⟩ 0
      exact hle hr

private theorem orderZeroToArc_mk (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    (r : AmbientZero tests) :
    orderZeroToArc a tests (ambientToOrderZero a tests r) = ambientZeroToArc a tests r := by
  dsimp only [orderZeroToArc, ambientToOrderZero]
  rw [← AlgHom.comp_apply, Ideal.Quotient.liftₐ_comp]

/-- `Ring a tests false` as an `A₀`-algebra. -/
@[instance_reducible] def ringFalseAlgebra (a : ActiveData k)
    (tests : Set (MvPolynomial Coordinate k)) :
    Algebra (OrderZeroRing a tests) (Ring a tests false) :=
  (orderZeroToArc a tests).toRingHom.toAlgebra

/-- Inverse `A₀`-algebra map `MvPolynomial (Fin 4 × ℕ+) A₀ →ₐ[A₀] Ring a tests false`. -/
def freeAllToRingFalse (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k)) :
    letI := ringFalseAlgebra a tests
    MvPolynomial (Fin 4 × ℕ+) (OrderZeroRing a tests) →ₐ[OrderZeroRing a tests]
      Ring a tests false :=
  letI := ringFalseAlgebra a tests
  aeval fun p => (presentation a tests false).read (X (freeCoordinate p.1)) p.2.val

theorem ringFalseToFreeAll_orderZeroToArc (a : ActiveData k)
    (tests : Set (MvPolynomial Coordinate k)) (htest : exteriorMinorTest a ∈ ordinary tests)
    (a0 : OrderZeroRing a tests) :
    ringFalseToFreeAll a tests htest (orderZeroToArc a tests a0) = C a0 := by
  have hcomp : (ringFalseToFreeAll a tests htest).comp (orderZeroToArc a tests) =
      IsScalarTower.toAlgHom k (OrderZeroRing a tests)
        (MvPolynomial (Fin 4 × ℕ+) (OrderZeroRing a tests)) := by
    apply Ideal.Quotient.algHom_ext
    apply Ideal.Quotient.algHom_ext
    ext u : 1
    cases u with
    | inl c =>
      simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', MvPolynomial.algebraMap_eq]
      rw [← ambientToOrderZero, orderZeroToArc_mk, ambientZeroToArc_mk_inl]
      rw [ringFalseToFreeAll, ArcPresentation.Point.eval_read]
      simp [freeAllPoint, solveCoordAll, ambientToOrderZero, ambientZeroMap]
    | inr d =>
      simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', MvPolynomial.algebraMap_eq]
      rw [← ambientToOrderZero, orderZeroToArc_mk, ambientZeroToArc_mk_inr]
      rw [ringFalseToFreeAll, ArcPresentation.Point.eval_mk, aeval_X]
      rfl
  simpa [MvPolynomial.algebraMap_eq] using DFunLike.congr_fun hcomp a0

theorem ringFalse_eval_eqPoly (a : ActiveData k)
    (tests : Set (MvPolynomial Coordinate k)) (n : ℕ) (i : Fin 9) (r : Fin (n + 1)) :
    letI : Algebra (AmbientZero tests) (Ring a tests false) :=
      (ambientZeroToArc a tests).toRingHom.toAlgebra
    aeval (R := AmbientZero tests)
      (fun p : Coordinate × Fin (n + 1) => (presentation a tests false).read (X p.1) (p.2.val + 1))
      (eqPoly a tests (n + 1) i r) =
      (presentation a tests false).read (equation a (pivotRow i)) (r.val + 1) := by
  let _ : Algebra (AmbientZero tests) (Ring a tests false) :=
    (ambientZeroToArc a tests).toRingHom.toAlgebra
  let P := presentation a tests false
  let ev : PolyAmbient tests (n + 1) →ₐ[k] P.Ring :=
    (aeval (R := AmbientZero tests)
      (fun p : Coordinate × Fin (n + 1) => P.read (X p.1) (p.2.val + 1))).restrictScalars k
  have hseries : (PowerSeries.mapAlgHom ev).comp (aeval (ambientSeries tests (n + 1))) =
      aeval (fun c => PowerSeries.mk fun j => if j ≤ n + 1 then P.read (X c) j else 0) := by
    ext c : 1
    simp only [AlgHom.comp_apply, aeval_X, PowerSeries.mapAlgHom_apply]
    refine PowerSeries.ext fun j => ?_
    cases j with
    | zero =>
      simp only [PowerSeries.coeff_map, ambientSeries, PowerSeries.coeff_mk, AlgHom.coe_toRingHom,
        Nat.zero_le, ↓reduceIte, ev, AlgHom.coe_restrictScalars', aeval_C]
      exact ambientZeroToArc_map a tests (X c)
    | succ j =>
      simp only [PowerSeries.coeff_map, ambientSeries, PowerSeries.coeff_mk, AlgHom.coe_toRingHom]
      split_ifs with hj1 hj2
      · simp [ev]
      · omega
      · omega
      · simp
  have hcongr : ∀ (f : MvPolynomial Coordinate k) (j : ℕ), j ≤ n + 1 →
      PowerSeries.coeff j (aeval (fun c => PowerSeries.mk fun t =>
        if t ≤ n + 1 then P.read (X c) t else 0) f) = P.read f j := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C c =>
      intro j _
      cases j with
      | zero =>
        simp [ArcPresentation.read, ArcPresentation.coeff, PowerSeries.algebraMap_apply,
          MvPolynomial.algebraMap_eq]
      | succ j =>
        rw [aeval_C, PowerSeries.algebraMap_apply, PowerSeries.coeff_C,
          ite_eq_right (Nat.succ_ne_zero j), ArcPresentation.read, ArcPresentation.coeff,
          aeval_C, PowerSeries.algebraMap_apply, PowerSeries.coeff_C,
          ite_eq_right (Nat.succ_ne_zero j), map_zero]
    | add f g hf hg =>
      intro j hj
      have hadd : P.read (f + g) j = P.read f j + P.read g j := by
        simp [ArcPresentation.read, ArcPresentation.coeff]
      rw [map_add, map_add, hf j hj, hg j hj, hadd]
    | mul_X f c hf =>
      intro j hj
      rw [map_mul (aeval _), PowerSeries.coeff_mul, aeval_X]
      have hread : P.read (f * X c) j =
          ∑ p ∈ Finset.antidiagonal j, P.read f p.1 * P.read (X c) p.2 := by
        simp only [ArcPresentation.read, ArcPresentation.coeff, map_mul (aeval P.series),
          PowerSeries.coeff_mul, aeval_X, map_sum, map_mul, ArcPresentation.series,
          PowerSeries.coeff_mk]
      rw [hread]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hsum : p.1 + p.2 = j := Finset.mem_antidiagonal.mp hp
      rw [hf p.1 (by omega), PowerSeries.coeff_mk, ite_eq_left (by omega)]
  have h1 := congrArg (PowerSeries.coeff (r.val + 1))
    (DFunLike.congr_fun hseries (equation a (pivotRow i)))
  simp only [AlgHom.comp_apply, PowerSeries.mapAlgHom_apply, PowerSeries.coeff_map,
    AlgHom.coe_toRingHom] at h1
  change ev (eqPoly a tests (n + 1) i r) = P.read (equation a (pivotRow i)) (r.val + 1)
  rw [eqPoly, h1, hcongr _ _ r.isLt]

/-- All-orders polynomial equivalence
`MatchedArcs.Ring a tests false ≃ₐ[A₀] MvPolynomial (Fin 4 × ℕ+) A₀` (X l.6147–6163). -/
def ringFalseEquiv (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    (htest : exteriorMinorTest a ∈ ordinary tests) :
    letI := ringFalseAlgebra a tests
    Ring a tests false ≃ₐ[OrderZeroRing a tests]
      MvPolynomial (Fin 4 × ℕ+) (OrderZeroRing a tests) := by
  letI := ringFalseAlgebra a tests
  have hright : ∀ y : MvPolynomial (Fin 4 × ℕ+) (OrderZeroRing a tests),
      ringFalseToFreeAll a tests htest (freeAllToRingFalse a tests y) = y := by
    have hring : (ringFalseToFreeAll a tests htest).toRingHom.comp
        (freeAllToRingFalse a tests).toRingHom = RingHom.id _ := by
      apply MvPolynomial.ringHom_ext
      · intro a0
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
          RingHom.id_apply, freeAllToRingFalse, aeval_C]
        exact ringFalseToFreeAll_orderZeroToArc a tests htest a0
      · rintro ⟨l, m⟩
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
          RingHom.id_apply, freeAllToRingFalse, aeval_X]
        rw [ringFalseToFreeAll, ArcPresentation.Point.eval_read]
        simp only [aeval_X, freeAllPoint, PowerSeries.coeff_mk]
        rcases m with ⟨m, hm⟩
        cases m with
        | zero => exact absurd hm (lt_irrefl 0)
        | succ n =>
          simp only [solveCoordAll, ambientToSolved_free_last, solvedToFree_X_inl, freeFinToAll,
            rename_X]
          rfl
    exact DFunLike.congr_fun hring
  have hleft : ∀ x : Ring a tests false,
      freeAllToRingFalse a tests (ringFalseToFreeAll a tests htest x) = x := by
    suffices h : ((freeAllToRingFalse a tests).restrictScalars k).comp
        (ringFalseToFreeAll a tests htest) = AlgHom.id k (Ring a tests false) from
      DFunLike.congr_fun h
    apply (presentation a tests false).algHom_ext_read
    intro v m
    simp only [AlgHom.comp_apply, AlgHom.coe_restrictScalars', AlgHom.id_apply,
      ringFalseToFreeAll, ArcPresentation.Point.eval_read, aeval_X, freeAllPoint,
      PowerSeries.coeff_mk]
    cases m with
    | zero =>
      simp only [solveCoordAll, freeAllToRingFalse, aeval_C]
      exact ambientZeroToArc_map a tests (X v)
    | succ n =>
      let _ : Algebra (AmbientZero tests) (Ring a tests false) :=
        (ambientZeroToArc a tests).toRingHom.toAlgebra
      let ev : PolyAmbient tests (n + 1) →ₐ[AmbientZero tests] Ring a tests false :=
        aeval fun p => (presentation a tests false).read (X p.1) (p.2.val + 1)
      let back : PolyAmbient tests (n + 1) →ₐ[k] Ring a tests false :=
        ((freeAllToRingFalse a tests).restrictScalars k).comp
          (((freeFinToAll a tests (n + 1)).restrictScalars k).comp
            ((solvedToFree a tests (n + 1)).comp
              ((ambientToSolved a tests (n + 1)).restrictScalars k)))
      have heq : back.toRingHom.comp (solvedToAmbient a tests (n + 1)).toRingHom =
          ev.toRingHom.comp (solvedToAmbient a tests (n + 1)).toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro r0
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, algHom_C]
          change freeAllToRingFalse a tests (freeFinToAll a tests (n + 1)
            (solvedToFree a tests (n + 1) (ambientToSolved a tests (n + 1) (C r0)))) = ev (C r0)
          rw [algHom_C, MvPolynomial.algebraMap_eq, solvedToFree_C, freeFinToAll, rename_C,
          freeAllToRingFalse, aeval_C, aeval_C]
          rfl
        · rintro ⟨g, r⟩
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
          have hinv := DFunLike.congr_fun
            (ambientToSolved_comp_solvedToAmbient a tests htest (n + 1)) (X (g, r))
          simp only [AlgHom.comp_apply, AlgHom.id_apply] at hinv
          cases g with
          | inl l =>
            have hback : back (solvedToAmbient a tests (n + 1) (X (.inl l, r))) =
                (presentation a tests false).read (X (freeCoordinate l)) (r.val + 1) := by
              simp only [back, AlgHom.comp_apply, AlgHom.coe_restrictScalars']
              rw [hinv]
              simp [freeFinToAll, freeAllToRingFalse]
            rw [hback]
            simp [ev, solvedToAmbient]
          | inr i =>
            have hback : back (solvedToAmbient a tests (n + 1) (X (.inr i, r))) = 0 := by
              simp [back, hinv]
            rw [hback]
            simp only [solvedToAmbient, aeval_X]
            rw [ringFalse_eval_eqPoly a tests n i r]
            symm
            exact (presentation a tests false).read_eq_zero
              ⟨equation a (pivotRow i), ⟨pivotRow i, rfl⟩⟩ (r.val + 1)
      have hback_ev := DFunLike.congr_fun heq (ambientToSolved a tests (n + 1) (X (v, Fin.last n)))
      have hinv := DFunLike.congr_fun
        (solvedToAmbient_comp_ambientToSolved a tests htest (n + 1)) (X (v, Fin.last n))
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        AlgHom.comp_apply, AlgHom.id_apply] at hback_ev hinv
      rw [hinv] at hback_ev
      simpa [back, ev, solveCoordAll] using hback_ev
  exact
    { toFun := ringFalseToFreeAll a tests htest
      invFun := freeAllToRingFalse a tests
      left_inv := hleft
      right_inv := hright
      map_mul' := map_mul _
      map_add' := map_add _
      map_smul' := fun a0 x => by
        rw [Algebra.smul_def, Algebra.smul_def, map_mul]
        change ringFalseToFreeAll a tests htest (orderZeroToArc a tests a0) * _ = _
        rw [ringFalseToFreeAll_orderZeroToArc a tests htest a0, MvPolynomial.algebraMap_eq] }

/-- `ringFalseEquiv` maps the free order-`m` coordinate to `X (l, m)`. -/
theorem ringFalseEquiv_read_free (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    (htest : exteriorMinorTest a ∈ ordinary tests) (l : Fin 4) (m : ℕ+) :
    letI := ringFalseAlgebra a tests
    ringFalseEquiv a tests htest ((presentation a tests false).read (X (freeCoordinate l)) m.val) =
      X (l, m) := by
  let _ := ringFalseAlgebra a tests
  have h := (ringFalseEquiv a tests htest).apply_symm_apply (X (l, m))
  simpa [ringFalseEquiv, freeAllToRingFalse] using h

private theorem orderZeroToArc_mem_homogeneousPart_zero (a : ActiveData k)
    (tests : Set (MvPolynomial Coordinate k)) (a0 : OrderZeroRing a tests) :
    orderZeroToArc a tests a0 ∈ (presentation a tests false).homogeneousPart 0 := by
  let P := presentation a tests false
  let _ := P.gradedAlgebra
  obtain ⟨r0, rfl⟩ := Ideal.Quotient.mkₐ_surjective k _ a0
  obtain ⟨p0, rfl⟩ := Ideal.Quotient.mkₐ_surjective k _ r0
  change ambientZeroToArc a tests (Ideal.Quotient.mkₐ k _ p0) ∈ P.homogeneousPart 0
  induction p0 using MvPolynomial.induction_on with
  | C c =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes]
    exact SetLike.algebraMap_mem_graded P.homogeneousPart c
  | add p q hp hq =>
    rw [map_add, map_add]
    exact add_mem hp hq
  | mul_X p u hp =>
    rw [map_mul, map_mul]
    have hu : ambientZeroToArc a tests (Ideal.Quotient.mkₐ k _ (X u)) ∈ P.homogeneousPart 0 := by
      cases u with
      | inl c =>
        rw [ambientZeroToArc_mk_inl]
        exact P.read_mem_homogeneousPart (X c) 0
      | inr d =>
        rw [ambientZeroToArc_mk_inr]
        exact Submodule.mem_map.mpr ⟨X (.inr (.inl d)),
          isWeightedHomogeneous_X k P.weight (.inr (.inl d)), rfl⟩
    simpa using SetLike.mul_mem_graded hp hu

/-- `ringFalseEquiv` preserves arc weight in both directions (X l.6072–6074, 6157–6163). -/
theorem ringFalseEquiv_weight (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    (htest : exteriorMinorTest a ∈ ordinary tests) (x : Ring a tests false) (w : ℤ) :
    x ∈ (presentation a tests false).homogeneousPart w ↔
      IsWeightedHomogeneous freeAllWeight (ringFalseEquiv a tests htest x) w := by
  let _ := ringFalseAlgebra a tests
  let P := presentation a tests false
  constructor
  · intro hx
    obtain ⟨f, hf, rfl⟩ := Submodule.mem_map.mp hx
    change IsWeightedHomogeneous freeAllWeight
      ((freeAllPoint a tests htest).eval P (Ideal.Quotient.mkₐ k _ f)) w
    rw [ArcPresentation.Point.eval_mk]
    refine IsWeightedHomogeneous.induction_on
      (motive := fun q _ => IsWeightedHomogeneous freeAllWeight
        (aeval ((freeAllPoint a tests htest).evalVar P) q) w) ?_ ?_ ?_ hf
    · rw [map_zero]
      exact isWeightedHomogeneous_zero (OrderZeroRing a tests) freeAllWeight w
    · intro p q _ _ hp hq
      rw [map_add]
      exact hp.add hq
    · intro d r hd
      rw [aeval_monomial]
      have hprod : IsWeightedHomogeneous freeAllWeight
          (∏ v ∈ d.support, ((freeAllPoint a tests htest).evalVar P v) ^ d v)
          (∑ v ∈ d.support, (d v : ℤ) * P.weight v) := by
        classical
        induction d.support using Finset.induction_on with
        | empty => simpa using isWeightedHomogeneous_one (OrderZeroRing a tests) freeAllWeight
        | insert v s hv ih =>
          rw [Finset.prod_insert hv, Finset.sum_insert hv]
          have hvar : IsWeightedHomogeneous freeAllWeight
              ((freeAllPoint a tests htest).evalVar P v) (P.weight v) := by
            rcases v with ⟨c, m⟩ | (u | u)
            · simpa [ArcPresentation.Point.evalVar, freeAllPoint, ArcPresentation.weight] using
                solveCoordAll_weight a tests c m
            · simpa [ArcPresentation.Point.evalVar, freeAllPoint, ArcPresentation.weight] using
                isWeightedHomogeneous_C freeAllWeight
                  (ambientToOrderZero a tests (ambientZeroInv tests ⟨u.val, u.property⟩))
            · exact False.elim u.property
          have hpow : IsWeightedHomogeneous freeAllWeight
              (((freeAllPoint a tests htest).evalVar P v) ^ d v) ((d v : ℤ) * P.weight v) := by
            simpa [nsmul_eq_mul] using hvar.pow (d v)
          exact hpow.mul ih
      have hsum : (∑ v ∈ d.support, (d v : ℤ) * P.weight v) = w := by
        rw [← hd, Finsupp.weight_apply, Finsupp.sum]
        refine Finset.sum_congr rfl fun v _ => by rw [nsmul_eq_mul]
      rw [hsum] at hprod
      have hC : IsWeightedHomogeneous freeAllWeight
          (algebraMap k (MvPolynomial (Fin 4 × ℕ+) (OrderZeroRing a tests)) r) 0 := by
        rw [IsScalarTower.algebraMap_apply k (OrderZeroRing a tests)
          (MvPolynomial (Fin 4 × ℕ+) (OrderZeroRing a tests)), MvPolynomial.algebraMap_eq]
        exact isWeightedHomogeneous_C freeAllWeight _
      simpa [Finsupp.prod, zero_add] using hC.mul hprod
  · intro hw
    have hx : x = (ringFalseEquiv a tests htest).symm (ringFalseEquiv a tests htest x) :=
      ((ringFalseEquiv a tests htest).symm_apply_apply x).symm
    rw [hx]
    change freeAllToRingFalse a tests (ringFalseEquiv a tests htest x) ∈ P.homogeneousPart w
    let _ := P.gradedAlgebra
    refine IsWeightedHomogeneous.induction_on
      (motive := fun q _ => freeAllToRingFalse a tests q ∈ P.homogeneousPart w) ?_ ?_ ?_ hw
    · rw [map_zero]
      exact zero_mem _
    · intro p q _ _ hp hq
      rw [map_add]
      exact add_mem hp hq
    · intro d r hd
      rw [freeAllToRingFalse, aeval_monomial]
      have hprod : (∏ p ∈ d.support, (P.read (X (freeCoordinate p.1)) p.2.val) ^ d p) ∈
          P.homogeneousPart w := by
        rw [← hd, Finsupp.weight_apply, Finsupp.sum]
        simpa [Finsupp.prod, freeAllWeight] using
          SetLike.prod_pow_mem_graded P.homogeneousPart freeAllWeight
            (fun p : Fin 4 × ℕ+ => P.read (X (freeCoordinate p.1)) p.2.val) d
            fun p _ => P.read_mem_homogeneousPart (X (freeCoordinate p.1)) p.2.val
      change orderZeroToArc a tests r *
          (∏ p ∈ d.support, (P.read (X (freeCoordinate p.1)) p.2.val) ^ d p) ∈ P.homogeneousPart w
      simpa [zero_add] using
        SetLike.mul_mem_graded (orderZeroToArc_mem_homogeneousPart_zero a tests r) hprod

/-! ### First-jet localization and `IsDomain` transfer -/

/-- The product of the four first-jet polygon coefficients in `Ring a tests false`. -/
def firstJetProduct (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k)) :
    Ring a tests false :=
  ∏ j : Fin 4, polygonCoeff a tests false j 1

theorem toFinal_firstJetProduct_isUnit (a : ActiveData k)
    (tests : Set (MvPolynomial Coordinate k)) :
    IsUnit (toFinal a tests (firstJetProduct a tests)) := by
  rw [firstJetProduct, map_prod]
  refine Finset.prod_induction
    (fun j : Fin 4 => toFinal a tests (polygonCoeff a tests false j 1))
    (fun x : Ring a tests true => IsUnit x)
    (fun _ _ ha hb => ha.mul hb) isUnit_one fun j _ => ?_
  rw [toFinal_polygonCoeff]
  exact firstJet_unit a tests j

/-- `Ring a tests true` as an algebra over `Ring a tests false` via `toFinal`. -/
@[instance_reducible] def ringTrueAlgebra (a : ActiveData k)
    (tests : Set (MvPolynomial Coordinate k)) :
    Algebra (Ring a tests false) (Ring a tests true) :=
  (toFinal a tests).toRingHom.toAlgebra

/-- The final ring `Ring a tests true` is canonically isomorphic to
`Localization.Away (firstJetProduct a tests)` (X l.6049–6052, 6095–6098). -/
def finalEquivLocalization (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k)) :
    letI := ringTrueAlgebra a tests
    Ring a tests true ≃ₐ[Ring a tests false] Localization.Away (firstJetProduct a tests) := by
  letI := ringTrueAlgebra a tests
  let L := Localization.Away (firstJetProduct a tests)
  let π := firstJetProduct a tests
  have hunitL (j : Fin 4) : IsUnit (algebraMap (Ring a tests false) L
      (polygonCoeff a tests false j 1)) := by
    have hdvd : polygonCoeff a tests false j 1 ∣ π :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    exact isUnit_of_dvd_unit (map_dvd (algebraMap _ L) hdvd)
      (IsLocalization.Away.algebraMap_isUnit π)
  let pt : (presentation a tests true).Point L :=
    let u := ArcPresentation.Point.ofHom (presentation a tests false)
      (IsScalarTower.toAlgHom k (Ring a tests false) L)
    { val := u.val
      satisfies := u.satisfies
      ordinaryInv := u.ordinaryInv
      ordinary_inv := u.ordinary_inv
      firstInv := fun d =>
        let j : Fin 4 := Classical.choose (show ∃ j : Fin 4, polygon j = d.val from by
          simpa [presentation] using d.property)
        (((hunitL j).unit⁻¹ : Lˣ) : L)
      first_inv := fun d => by
        let j : Fin 4 := Classical.choose (show ∃ j : Fin 4, polygon j = d.val from by
          simpa [presentation] using d.property)
        have hj : polygon j = d.val := Classical.choose_spec (show ∃ j : Fin 4, polygon j = d.val
          from by simpa [presentation] using d.property)
        have hev : PowerSeries.coeff 1 (aeval u.val d.val) =
            algebraMap (Ring a tests false) L (polygonCoeff a tests false j 1) := by
          rw [← hj]
          have h := ArcPresentation.Point.eval_read (presentation a tests false) u (polygon j) 1
          rw [ArcPresentation.Point.eval_ofHom] at h
          exact h.symm
        rw [hev]
        exact (hunitL j).mul_val_inv }
  let fwd : Ring a tests true →ₐ[k] L := pt.eval (presentation a tests true)
  let bwd : L →ₐ[Ring a tests false] Ring a tests true :=
    IsLocalization.liftAlgHom (M := Submonoid.powers π) (S := L)
      (f := Algebra.ofId (Ring a tests false) (Ring a tests true))
      (fun y => by
        rcases y with ⟨_, n, rfl⟩
        change IsUnit (toFinal a tests (π ^ n))
        rw [map_pow]
        exact (toFinal_firstJetProduct_isUnit a tests).pow n)
  have hfwd_toFinal : fwd.comp (toFinal a tests) =
      IsScalarTower.toAlgHom k (Ring a tests false) L := by
    apply (presentation a tests false).algHom_ext_read
    intro v n
    change fwd (toFinal a tests ((presentation a tests false).read (X v) n)) = _
    have htf : toFinal a tests ((presentation a tests false).read (X v) n) =
        (presentation a tests true).read (X v) n := by
      rw [toFinal, ArcPresentation.Point.eval_read]
      simp [ArcPresentation.Point.ofHom, ArcPresentation.read, ArcPresentation.coeff,
        ArcPresentation.series]
    rw [htf]
    change pt.eval (presentation a tests true) ((presentation a tests true).read (X v) n) = _
    rw [ArcPresentation.Point.eval_read]
    simp [pt, ArcPresentation.Point.ofHom, ArcPresentation.read, ArcPresentation.coeff,
      ArcPresentation.series]
  have hleft : ∀ x : Ring a tests true, bwd (fwd x) = x := by
    suffices h : (bwd.restrictScalars k).comp fwd = AlgHom.id k (Ring a tests true) from
      DFunLike.congr_fun h
    apply (presentation a tests true).algHom_ext_read
    intro v n
    have htf : toFinal a tests ((presentation a tests false).read (X v) n) =
        (presentation a tests true).read (X v) n := by
      rw [toFinal, ArcPresentation.Point.eval_read]
      simp [ArcPresentation.Point.ofHom, ArcPresentation.read, ArcPresentation.coeff,
        ArcPresentation.series]
    have h1 := DFunLike.congr_fun hfwd_toFinal ((presentation a tests false).read (X v) n)
    simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', htf] at h1
    simp only [AlgHom.comp_apply, AlgHom.coe_restrictScalars', AlgHom.id_apply, h1]
    change bwd (algebraMap (Ring a tests false) L ((presentation a tests false).read (X v) n)) = _
    rw [bwd.commutes]
    exact htf
  have hright : ∀ y : L, fwd (bwd y) = y := by
    have hring : fwd.toRingHom.comp bwd.toRingHom = RingHom.id L := by
      apply IsLocalization.ringHom_ext (Submonoid.powers π)
      refine RingHom.ext fun x => ?_
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        RingHom.id_apply]
      change fwd (bwd (algebraMap (Ring a tests false) L x)) = algebraMap (Ring a tests false) L x
      rw [bwd.commutes]
      exact DFunLike.congr_fun hfwd_toFinal x
    exact DFunLike.congr_fun hring
  exact
    { toFun := fwd
      invFun := bwd
      left_inv := hleft
      right_inv := hright
      map_mul' := map_mul fwd
      map_add' := map_add fwd
      map_smul' := fun r x => by
        rw [Algebra.smul_def, Algebra.smul_def, map_mul]
        congr 1
        exact DFunLike.congr_fun hfwd_toFinal r }

/-- `Ring a tests true` satisfies `IsLocalization.Away (firstJetProduct a tests)`
(C10 `PolygonTraceLocalization.localization`, X l.6049–6052). -/
theorem ringTrue_isLocalization (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k)) :
    letI := ringTrueAlgebra a tests
    IsLocalization.Away (firstJetProduct a tests) (Ring a tests true) :=
  letI := ringTrueAlgebra a tests
  IsLocalization.isLocalization_of_algEquiv (Submonoid.powers (firstJetProduct a tests))
    (finalEquivLocalization a tests).symm

/-- Whenever `A₀` is an integral domain and `exteriorMinorTest a ∈ ordinary tests`,
`MatchedArcs.Ring a tests false` is an integral domain (X l.6090–6098). -/
theorem ring_false_isDomain (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    [IsDomain (OrderZeroRing a tests)] (htest : exteriorMinorTest a ∈ ordinary tests) :
    IsDomain (Ring a tests false) := by
  let _ := ringFalseAlgebra a tests
  let e := ringFalseEquiv a tests htest
  have _ : IsDomain (MvPolynomial (Fin 4 × ℕ+) (OrderZeroRing a tests)) := inferInstance
  have _ : NoZeroDivisors (Ring a tests false) :=
    e.injective.noZeroDivisors e (map_zero e) (map_mul e)
  have _ : Nontrivial (Ring a tests false) := e.symm.injective.nontrivial
  exact NoZeroDivisors.to_isDomain _

private theorem read_pivotDet_isUnit (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    (htest : exteriorMinorTest a ∈ ordinary tests) :
    IsUnit ((presentation a tests false).read (pivotDet a) 0) := by
  have hsq : (presentation a tests false).read (exteriorMinorTest a) 0 =
      ((presentation a tests false).read (pivotDet a) 0) ^ 2 := by
    rw [exteriorMinorTest_eq, pivotJacobian_det]
    simp [ArcPresentation.read, ArcPresentation.coeff_zero_eq_rename]
  have hu := (presentation a tests false).ordinary_unit ⟨exteriorMinorTest a, htest⟩
  rw [hsq] at hu
  exact (isUnit_pow_succ_iff (n := 1)).mp hu

private theorem antidiag_one : (Finset.antidiagonal (1 : ℕ)) = {(0, 1), (1, 0)} := by decide

private theorem antidiag_two : (Finset.antidiagonal (2 : ℕ)) = {(0, 2), (1, 1), (2, 0)} := by
  decide

private theorem read_square_coeff1 (P : ArcPresentation k Coordinate)
    (f : MvPolynomial Coordinate k) :
    P.read (f ^ 2) 1 = 2 * P.read f 0 * P.read f 1 := by
  have h : P.coeff (f ^ 2) 1 = 2 * P.coeff f 0 * P.coeff f 1 := by
    rw [sq, ArcPresentation.coeff, map_mul (aeval P.series), PowerSeries.coeff_mul, antidiag_one]
    simp [ArcPresentation.coeff]
    ring
  simp only [ArcPresentation.read, h, map_mul, map_ofNat]

private theorem read_square_coeff2 (P : ArcPresentation k Coordinate)
    (f : MvPolynomial Coordinate k) :
    P.read (f ^ 2) 2 = 2 * P.read f 0 * P.read f 2 + P.read f 1 ^ 2 := by
  have h : P.coeff (f ^ 2) 2 = 2 * P.coeff f 0 * P.coeff f 2 + P.coeff f 1 ^ 2 := by
    rw [sq, ArcPresentation.coeff, map_mul (aeval P.series), PowerSeries.coeff_mul, antidiag_two]
    simp [ArcPresentation.coeff]
    ring
  simp only [ArcPresentation.read, h, map_add, map_mul, map_pow, map_ofNat]

private theorem read_mul_coeff1 (P : ArcPresentation k Coordinate)
    (f g : MvPolynomial Coordinate k) :
    P.read (f * g) 1 = P.read f 0 * P.read g 1 + P.read f 1 * P.read g 0 := by
  have h : P.coeff (f * g) 1 = P.coeff f 0 * P.coeff g 1 + P.coeff f 1 * P.coeff g 0 := by
    rw [ArcPresentation.coeff, map_mul (aeval P.series), PowerSeries.coeff_mul, antidiag_one]
    simp [ArcPresentation.coeff]
  simp only [ArcPresentation.read, h, map_add, map_mul]

private theorem read_mul_coeff2 (P : ArcPresentation k Coordinate)
    (f g : MvPolynomial Coordinate k) :
    P.read (f * g) 2 =
      P.read f 0 * P.read g 2 + P.read f 1 * P.read g 1 + P.read f 2 * P.read g 0 := by
  have h : P.coeff (f * g) 2 =
      P.coeff f 0 * P.coeff g 2 + P.coeff f 1 * P.coeff g 1 + P.coeff f 2 * P.coeff g 0 := by
    rw [ArcPresentation.coeff, map_mul (aeval P.series), PowerSeries.coeff_mul, antidiag_two]
    simp [ArcPresentation.coeff]
    ring
  simp only [ArcPresentation.read, h, map_add, map_mul]

private theorem read_C_coeff_pos (P : ArcPresentation k Coordinate) (c : k) {m : ℕ} (hm : 1 ≤ m) :
    P.read (C c) m = 0 := by
  rw [ArcPresentation.read, ArcPresentation.coeff, aeval_C, PowerSeries.algebraMap_apply,
    PowerSeries.coeff_C, ite_eq_right (by omega), map_zero]

private theorem read_C_mul_coeff (P : ArcPresentation k Coordinate) (c : k)
    (f : MvPolynomial Coordinate k) (m : ℕ) :
    P.read (C c * f) m = algebraMap k P.Ring c * P.read f m := by
  have h : P.coeff (C c * f) m = C c * P.coeff f m := by
    rw [ArcPresentation.coeff, map_mul (aeval P.series), aeval_C, PowerSeries.algebraMap_apply,
      PowerSeries.coeff_C_mul, ArcPresentation.coeff, MvPolynomial.algebraMap_eq]
  rw [ArcPresentation.read, h, map_mul]
  congr 1

private theorem read_longitude_coeff1 (P : ArcPresentation k Coordinate)
    (u v : MvPolynomial Coordinate k) (c h : k) :
    P.read (longitudeCommutator u v c h) 1 =
      algebraMap k P.Ring h *
        ((2 * P.read u 0 - algebraMap k P.Ring c * P.read v 0) * P.read u 1 +
          (2 * P.read v 0 - algebraMap k P.Ring c * P.read u 0) * P.read v 1) := by
  unfold longitudeCommutator
  have h2 : P.read (2 : MvPolynomial Coordinate k) 1 = 0 := by
    rw [← map_ofNat C 2]
    exact read_C_coeff_pos P (2 : k) le_rfl
  have h4 : P.read (4 : MvPolynomial Coordinate k) 1 = 0 := by
    rw [← map_ofNat C 4]
    exact read_C_coeff_pos P (4 : k) le_rfl
  have hc2 : P.read (C c ^ 2 : MvPolynomial Coordinate k) 1 = 0 := by
    rw [← map_pow]
    exact read_C_coeff_pos P (c ^ 2) le_rfl
  have hadd (f g : MvPolynomial Coordinate k) : P.read (f + g) 1 = P.read f 1 + P.read g 1 := by
    simp [ArcPresentation.read, ArcPresentation.coeff]
  rw [hadd, h2, zero_add, read_C_mul_coeff, ArcPresentation.read_sub, h4, sub_zero,
    ArcPresentation.read_sub, hadd, hadd, hc2, add_zero, read_square_coeff1, read_square_coeff1,
    mul_assoc (C c), read_C_mul_coeff, read_mul_coeff1]
  ring

private theorem read_longitude_coeff2 (P : ArcPresentation k Coordinate)
    (u v : MvPolynomial Coordinate k) (c h : k) :
    P.read (longitudeCommutator u v c h) 2 =
      algebraMap k P.Ring h *
        (2 * P.read u 0 * P.read u 2 + P.read u 1 ^ 2 +
          2 * P.read v 0 * P.read v 2 + P.read v 1 ^ 2 -
          algebraMap k P.Ring c *
            (P.read u 0 * P.read v 2 + P.read u 1 * P.read v 1 + P.read u 2 * P.read v 0)) := by
  unfold longitudeCommutator
  have h2 : P.read (2 : MvPolynomial Coordinate k) 2 = 0 := by
    rw [← map_ofNat C 2]
    exact read_C_coeff_pos P (2 : k) (by omega)
  have h4 : P.read (4 : MvPolynomial Coordinate k) 2 = 0 := by
    rw [← map_ofNat C 4]
    exact read_C_coeff_pos P (4 : k) (by omega)
  have hc2 : P.read (C c ^ 2 : MvPolynomial Coordinate k) 2 = 0 := by
    rw [← map_pow]
    exact read_C_coeff_pos P (c ^ 2) (by omega)
  have hadd (f g : MvPolynomial Coordinate k) : P.read (f + g) 2 = P.read f 2 + P.read g 2 := by
    simp [ArcPresentation.read, ArcPresentation.coeff]
  rw [hadd, h2, zero_add, read_C_mul_coeff, ArcPresentation.read_sub, h4, sub_zero,
    ArcPresentation.read_sub, hadd, hadd, hc2, add_zero, read_square_coeff2, read_square_coeff2,
    mul_assoc (C c), read_C_mul_coeff, read_mul_coeff2]
  ring

/-- Unit factors extracted from `exteriorMinorTest a` in `Ring a tests false`. -/
private structure PivotDetUnits (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k)) where
  u2 : IsUnit (2 : Ring a tests false)
  u_x0 : IsUnit ((presentation a tests false).read (handle .a03) 0)
  u_y0 : IsUnit ((presentation a tests false).read (handle .b03) 0)
  u_X0 : IsUnit ((presentation a tests false).read (handle .a12) 0)
  u_Y0 : IsUnit ((presentation a tests false).read (handle .b12) 0)
  u_L : IsUnit ((presentation a tests false).read (longitude03 a) 0)
  u_h03 : IsUnit (algebraMap k (Ring a tests false) a.h03)
  u_piv03 : IsUnit (2 * (presentation a tests false).read (handle .b03) 0 -
    algebraMap k (Ring a tests false) a.c03 * (presentation a tests false).read (handle .a03) 0)

private theorem pivotDetUnits (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    (htest : exteriorMinorTest a ∈ ordinary tests) : PivotDetUnits a tests := by
  let P := presentation a tests false
  have hdet : IsUnit (P.read (pivotDet a) 0) := read_pivotDet_isUnit a tests htest
  have hmul (f g : MvPolynomial Coordinate k) : P.read (f * g) 0 = P.read f 0 * P.read g 0 := by
    simp [ArcPresentation.read, ArcPresentation.coeff_zero_eq_rename]
  have hpow (f : MvPolynomial Coordinate k) (n : ℕ) : P.read (f ^ n) 0 = P.read f 0 ^ n := by
    simp [ArcPresentation.read, ArcPresentation.coeff_zero_eq_rename]
  have hC (c : k) : P.read (C c) 0 = algebraMap k P.Ring c := by
    simp [ArcPresentation.read, ArcPresentation.coeff_zero_eq_rename, MvPolynomial.algebraMap_eq]
  have h2 : P.read (2 : MvPolynomial Coordinate k) 0 = 2 := by
    rw [← map_ofNat C 2, hC, map_ofNat]
  unfold pivotDet at hdet
  simp only [hmul, hpow, hC, P.read_sub, h2] at hdet
  rcases IsUnit.mul_iff.mp hdet with ⟨hdet, _⟩
  rcases IsUnit.mul_iff.mp hdet with ⟨hdet, _⟩
  rcases IsUnit.mul_iff.mp hdet with ⟨hdet, hu_piv03⟩
  rcases IsUnit.mul_iff.mp hdet with ⟨hdet, _⟩
  rcases IsUnit.mul_iff.mp hdet with ⟨hdet, hu_h03⟩
  rcases IsUnit.mul_iff.mp hdet with ⟨hdet, hu_L⟩
  rcases IsUnit.mul_iff.mp hdet with ⟨hdet, hu_M⟩
  rcases IsUnit.mul_iff.mp hdet with ⟨hdet, hu_W⟩
  rcases IsUnit.mul_iff.mp hdet with ⟨hdet, _⟩
  rcases IsUnit.mul_iff.mp hdet with ⟨hu25, hu_u⟩
  have hu2 : IsUnit (2 : P.Ring) := (isUnit_pow_succ_iff (n := 4)).mp hu25
  have hx0_sq : P.read (handle .a03) 0 ^ 2 = P.read (longitude03 a) 0 ^ 2 := by
    have h0 : P.read (handle .a03 ^ 2) 0 = polygonCoeff a tests false 0 0 :=
      handleCoeff_eq_polygon a tests false 0 0
    have h2' : P.read (longitude03 a ^ 2) 0 = polygonCoeff a tests false 0 0 :=
      handleCoeff_eq_polygon a tests false 2 0
    rw [← hpow, ← hpow]
    exact h0.trans h2'.symm
  have hy0_sq : P.read (handle .b03) 0 ^ 2 = P.read (longitude12 a) 0 ^ 2 := by
    have h1 : P.read (handle .b03 ^ 2) 0 = polygonCoeff a tests false 1 0 :=
      handleCoeff_eq_polygon a tests false 1 0
    have h5 : P.read (longitude12 a ^ 2) 0 = polygonCoeff a tests false 1 0 :=
      handleCoeff_eq_polygon a tests false 5 0
    rw [← hpow, ← hpow]
    exact h1.trans h5.symm
  have hX0_sq : P.read (handle .a12) 0 ^ 2 = P.read (handle .a45) 0 ^ 2 := by
    have h3 : P.read (handle .a12 ^ 2) 0 = polygonCoeff a tests false 2 0 :=
      handleCoeff_eq_polygon a tests false 3 0
    have h6 : P.read (handle .a45 ^ 2) 0 = polygonCoeff a tests false 2 0 :=
      handleCoeff_eq_polygon a tests false 6 0
    rw [← hpow, ← hpow]
    exact h3.trans h6.symm
  have hY0_sq : P.read (handle .b12) 0 ^ 2 = P.read commutator45 0 ^ 2 := by
    have h4 : P.read (handle .b12 ^ 2) 0 = polygonCoeff a tests false 3 0 :=
      handleCoeff_eq_polygon a tests false 4 0
    have h8 : P.read (commutator45 ^ 2) 0 = polygonCoeff a tests false 3 0 :=
      handleCoeff_eq_polygon a tests false 8 0
    rw [← hpow, ← hpow]
    exact h4.trans h8.symm
  exact
    { u2 := hu2
      u_x0 := (isUnit_pow_succ_iff (n := 1)).mp (hx0_sq ▸ hu_L.pow 2)
      u_y0 := (isUnit_pow_succ_iff (n := 1)).mp (hy0_sq ▸ hu_M.pow 2)
      u_X0 := (isUnit_pow_succ_iff (n := 1)).mp (hX0_sq ▸ hu_u.pow 2)
      u_Y0 := (isUnit_pow_succ_iff (n := 1)).mp (hY0_sq ▸ hu_W.pow 2)
      u_L := hu_L
      u_h03 := hu_h03
      u_piv03 := hu_piv03 }

private theorem polygonCoeff_one_ne_zero_one (a : ActiveData k)
    (tests : Set (MvPolynomial Coordinate k)) [IsDomain (OrderZeroRing a tests)]
    (htest : exteriorMinorTest a ∈ ordinary tests) (U : PivotDetUnits a tests)
    (hx1_ne : (presentation a tests false).read (handle .a03) 1 ≠ 0) :
    polygonCoeff a tests false 1 1 ≠ 0 := by
  have _ : IsDomain (Ring a tests false) := ring_false_isDomain a tests htest
  let P := presentation a tests false
  have hpow (f : MvPolynomial Coordinate k) (n : ℕ) : P.read (f ^ n) 0 = P.read f 0 ^ n := by
    simp [ArcPresentation.read, ArcPresentation.coeff_zero_eq_rename]
  have hx0_sq : P.read (handle .a03) 0 ^ 2 = P.read (longitude03 a) 0 ^ 2 := by
    have h0 : P.read (handle .a03 ^ 2) 0 = polygonCoeff a tests false 0 0 :=
      handleCoeff_eq_polygon a tests false 0 0
    have h2 : P.read (longitude03 a ^ 2) 0 = polygonCoeff a tests false 0 0 :=
      handleCoeff_eq_polygon a tests false 2 0
    rw [← hpow, ← hpow]
    exact h0.trans h2.symm
  have hP0_1 : polygonCoeff a tests false 0 1 =
      2 * P.read (handle .a03) 0 * P.read (handle .a03) 1 := by
    have h : P.read (handle .a03 ^ 2) 1 = polygonCoeff a tests false 0 1 :=
      handleCoeff_eq_polygon a tests false 0 1
    rw [← h, read_square_coeff1]
  have hP1_1 : polygonCoeff a tests false 1 1 =
      2 * P.read (handle .b03) 0 * P.read (handle .b03) 1 := by
    have h : P.read (handle .b03 ^ 2) 1 = polygonCoeff a tests false 1 1 :=
      handleCoeff_eq_polygon a tests false 1 1
    rw [← h, read_square_coeff1]
  intro hP1_zero
  have hP1_2_zero : polygonCoeff a tests false 1 2 = 0 := by
    have hd := congrArg P.derivative hP1_zero
    rw [map_zero, polygonCoeff, ArcPresentation.derivative_read] at hd
    have h2m : polygonCoeff a tests false 1 2 * (2 : P.Ring) = 0 := by
      simpa [polygonCoeff, show (1 : P.Ring) + 1 = 2 by norm_num] using hd
    exact (U.u2.mul_left_eq_zero).mp h2m
  have hy1_zero : P.read (handle .b03) 1 = 0 := by
    rw [hP1_1] at hP1_zero
    exact ((U.u2.mul U.u_y0).mul_right_eq_zero).mp hP1_zero
  have hy2_zero : P.read (handle .b03) 2 = 0 := by
    have h12 : polygonCoeff a tests false 1 2 = P.read (handle .b03 ^ 2) 2 :=
      (handleCoeff_eq_polygon a tests false 1 2).symm
    rw [read_square_coeff2, hP1_2_zero, hy1_zero] at h12
    have h0 : 2 * P.read (handle .b03) 0 * P.read (handle .b03) 2 = 0 := by
      simpa using h12.symm
    exact ((U.u2.mul U.u_y0).mul_right_eq_zero).mp h0
  obtain ⟨ε, hε_sq, hε_unit, hL0_eq⟩ :
      ∃ ε : P.Ring, ε ^ 2 = 1 ∧ IsUnit ε ∧
        P.read (longitude03 a) 0 = ε * P.read (handle .a03) 0 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx0_sq.symm with h | h
    · exact ⟨1, one_pow 2, isUnit_one, by rw [one_mul, h]⟩
    · exact ⟨-1, neg_one_sq, isUnit_one.neg, by rw [neg_one_mul, h]⟩
  have hL1_eq_eq : 2 * P.read (longitude03 a) 0 * P.read (longitude03 a) 1 =
      2 * P.read (handle .a03) 0 * P.read (handle .a03) 1 := by
    have h2 : P.read (longitude03 a ^ 2) 1 = polygonCoeff a tests false 0 1 :=
      handleCoeff_eq_polygon a tests false 2 1
    rw [read_square_coeff1, hP0_1] at h2
    exact h2
  have hL1_eq : P.read (longitude03 a) 1 = ε * P.read (handle .a03) 1 := by
    rw [hL0_eq] at hL1_eq_eq
    have hdiff : (2 * P.read (handle .a03) 0) *
        (ε * P.read (longitude03 a) 1 - P.read (handle .a03) 1) = 0 := by
      linear_combination hL1_eq_eq
    have h0 := ((U.u2.mul U.u_x0).mul_right_eq_zero).mp hdiff
    calc P.read (longitude03 a) 1
        = ε ^ 2 * P.read (longitude03 a) 1 := by rw [hε_sq, one_mul]
      _ = ε * (ε * P.read (longitude03 a) 1) := by ring
      _ = ε * P.read (handle .a03) 1 := by rw [sub_eq_zero.mp h0]
  have hL1_form : P.read (longitude03 a) 1 =
      algebraMap k P.Ring a.h03 *
        (2 * P.read (handle .a03) 0 - algebraMap k P.Ring a.c03 * P.read (handle .b03) 0) *
        P.read (handle .a03) 1 := by
    rw [longitude03, read_longitude_coeff1, hy1_zero, mul_zero, add_zero, mul_assoc]
  have hcoeff_eq : algebraMap k P.Ring a.h03 *
      (2 * P.read (handle .a03) 0 - algebraMap k P.Ring a.c03 * P.read (handle .b03) 0) = ε := by
    have hdiff : (algebraMap k P.Ring a.h03 *
        (2 * P.read (handle .a03) 0 - algebraMap k P.Ring a.c03 * P.read (handle .b03) 0) - ε) *
        P.read (handle .a03) 1 = 0 := by
      linear_combination hL1_form.symm.trans hL1_eq
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hx1_ne)
  have hL2_form : P.read (longitude03 a) 2 =
      ε * P.read (handle .a03) 2 + algebraMap k P.Ring a.h03 * P.read (handle .a03) 1 ^ 2 := by
    rw [longitude03, read_longitude_coeff2, hy1_zero, hy2_zero]
    linear_combination (P.read (handle .a03) 2) * hcoeff_eq
  have h02 : 2 * P.read (longitude03 a) 0 * P.read (longitude03 a) 2 +
        P.read (longitude03 a) 1 ^ 2 =
      2 * P.read (handle .a03) 0 * P.read (handle .a03) 2 + P.read (handle .a03) 1 ^ 2 := by
    have h0 : P.read (handle .a03 ^ 2) 2 = polygonCoeff a tests false 0 2 :=
      handleCoeff_eq_polygon a tests false 0 2
    have h2 : P.read (longitude03 a ^ 2) 2 = polygonCoeff a tests false 0 2 :=
      handleCoeff_eq_polygon a tests false 2 2
    rw [read_square_coeff2] at h0 h2
    exact h2.trans h0.symm
  rw [hL0_eq, hL1_eq, hL2_form] at h02
  have hkill : (2 * ε * P.read (handle .a03) 0 * algebraMap k P.Ring a.h03) *
      P.read (handle .a03) 1 ^ 2 = 0 := by
    linear_combination h02 - (2 * P.read (handle .a03) 0 * P.read (handle .a03) 2 +
      P.read (handle .a03) 1 ^ 2) * hε_sq
  have hsq0 := ((((U.u2.mul hε_unit).mul U.u_x0).mul U.u_h03).mul_right_eq_zero).mp hkill
  exact hx1_ne (eq_zero_of_pow_eq_zero hsq0)

private theorem polygonCoeff_one_ne_zero_three (a : ActiveData k)
    (tests : Set (MvPolynomial Coordinate k))
    (htest : exteriorMinorTest a ∈ ordinary tests) (U : PivotDetUnits a tests)
    (hP1_ne : polygonCoeff a tests false 1 1 ≠ 0) :
    polygonCoeff a tests false 3 1 ≠ 0 := by
  let _ := ringFalseAlgebra a tests
  let P := presentation a tests false
  let e := ringFalseEquiv a tests htest
  have hmul (f g : MvPolynomial Coordinate k) : P.read (f * g) 0 = P.read f 0 * P.read g 0 := by
    simp [ArcPresentation.read, ArcPresentation.coeff_zero_eq_rename]
  have hC (c : k) : P.read (C c) 0 = algebraMap k P.Ring c := by
    simp [ArcPresentation.read, ArcPresentation.coeff_zero_eq_rename, MvPolynomial.algebraMap_eq]
  have h2 : P.read (2 : MvPolynomial Coordinate k) 0 = 2 := by
    rw [← map_ofNat C 2, hC, map_ofNat]
  have hx1_eq : e (P.read (handle .a03) 1) = X (0, 1) :=
    ringFalseEquiv_read_free a tests htest 0 1
  have hX1_eq : e (P.read (handle .a12) 1) = X (1, 1) :=
    ringFalseEquiv_read_free a tests htest 1 1
  have hread0_C (f : MvPolynomial Coordinate k) :
      e (P.read f 0) = C (ambientToOrderZero a tests (ambientZeroMap tests f)) := by
    rw [← ambientZeroToArc_map a tests f, ← orderZeroToArc_mk]
    exact ringFalseToFreeAll_orderZeroToArc a tests htest _
  have hP0_1 : polygonCoeff a tests false 0 1 =
      2 * P.read (handle .a03) 0 * P.read (handle .a03) 1 := by
    have h : P.read (handle .a03 ^ 2) 1 = polygonCoeff a tests false 0 1 :=
      handleCoeff_eq_polygon a tests false 0 1
    rw [← h, read_square_coeff1]
  have hP1_1 : polygonCoeff a tests false 1 1 =
      2 * P.read (handle .b03) 0 * P.read (handle .b03) 1 := by
    have h : P.read (handle .b03 ^ 2) 1 = polygonCoeff a tests false 1 1 :=
      handleCoeff_eq_polygon a tests false 1 1
    rw [← h, read_square_coeff1]
  have hP3_1 : polygonCoeff a tests false 3 1 =
      2 * P.read (handle .b12) 0 * P.read (handle .b12) 1 := by
    have h : P.read (handle .b12 ^ 2) 1 = polygonCoeff a tests false 3 1 :=
      handleCoeff_eq_polygon a tests false 4 1
    rw [← h, read_square_coeff1]
  intro hP3_zero
  have hY1_zero : P.read (handle .b12) 1 = 0 := by
    rw [hP3_1] at hP3_zero
    exact ((U.u2.mul U.u_Y0).mul_right_eq_zero).mp hP3_zero
  have hP1_X1 : polygonCoeff a tests false 1 1 =
      (2 * P.read (longitude12 a) 0 * algebraMap k P.Ring a.h12 *
        (2 * P.read (handle .a12) 0 - algebraMap k P.Ring a.c12 * P.read (handle .b12) 0)) *
      P.read (handle .a12) 1 := by
    have h5 : polygonCoeff a tests false 1 1 = P.read (longitude12 a ^ 2) 1 :=
      (handleCoeff_eq_polygon a tests false 5 1).symm
    rw [h5, read_square_coeff1, longitude12, read_longitude_coeff1, hY1_zero]
    ring
  have hP1_x1 : (P.read (longitude03 a) 0 * algebraMap k P.Ring a.h03 *
        (2 * P.read (handle .b03) 0 - algebraMap k P.Ring a.c03 * P.read (handle .a03) 0)) *
        polygonCoeff a tests false 1 1 =
      (2 * P.read (handle .b03) 0 *
        (P.read (handle .a03) 0 - P.read (longitude03 a) 0 * algebraMap k P.Ring a.h03 *
          (2 * P.read (handle .a03) 0 - algebraMap k P.Ring a.c03 * P.read (handle .b03) 0))) *
      P.read (handle .a03) 1 := by
    have h2' : P.read (longitude03 a ^ 2) 1 = polygonCoeff a tests false 0 1 :=
      handleCoeff_eq_polygon a tests false 2 1
    rw [read_square_coeff1, hP0_1, longitude03, read_longitude_coeff1] at h2'
    linear_combination P.read (handle .b03) 0 * h2' +
      P.read (longitude03 a) 0 * algebraMap k P.Ring a.h03 *
        (2 * P.read (handle .b03) 0 - algebraMap k P.Ring a.c03 * P.read (handle .a03) 0) * hP1_1
  let cA : OrderZeroRing a tests := ambientToOrderZero a tests (ambientZeroMap tests
    (longitude03 a * C a.h03 * (2 * handle .b03 - C a.c03 * handle .a03) *
      (2 * longitude12 a * C a.h12 * (2 * handle .a12 - C a.c12 * handle .b12))))
  let cB : OrderZeroRing a tests := ambientToOrderZero a tests (ambientZeroMap tests
    (2 * handle .b03 *
      (handle .a03 - longitude03 a * C a.h03 * (2 * handle .a03 - C a.c03 * handle .b03))))
  have hcA : e (P.read (longitude03 a) 0 * algebraMap k P.Ring a.h03 *
        (2 * P.read (handle .b03) 0 - algebraMap k P.Ring a.c03 * P.read (handle .a03) 0) *
        (2 * P.read (longitude12 a) 0 * algebraMap k P.Ring a.h12 *
          (2 * P.read (handle .a12) 0 - algebraMap k P.Ring a.c12 * P.read (handle .b12) 0))) =
      C cA := by
    rw [← hread0_C]
    congr 1
    simp only [hmul, P.read_sub, hC, h2]
  have hcB : e (2 * P.read (handle .b03) 0 *
        (P.read (handle .a03) 0 - P.read (longitude03 a) 0 * algebraMap k P.Ring a.h03 *
          (2 * P.read (handle .a03) 0 - algebraMap k P.Ring a.c03 * P.read (handle .b03) 0))) =
      C cB := by
    rw [← hread0_C]
    congr 1
    simp only [hmul, P.read_sub, hC, h2]
  have hrel : (C cA * X (1, 1) : MvPolynomial (Fin 4 × ℕ+) (OrderZeroRing a tests)) =
      C cB * X (0, 1) := by
    have h0 : (P.read (longitude03 a) 0 * algebraMap k P.Ring a.h03 *
          (2 * P.read (handle .b03) 0 - algebraMap k P.Ring a.c03 * P.read (handle .a03) 0) *
          (2 * P.read (longitude12 a) 0 * algebraMap k P.Ring a.h12 *
            (2 * P.read (handle .a12) 0 - algebraMap k P.Ring a.c12 * P.read (handle .b12) 0))) *
          P.read (handle .a12) 1 =
        (2 * P.read (handle .b03) 0 *
          (P.read (handle .a03) 0 - P.read (longitude03 a) 0 * algebraMap k P.Ring a.h03 *
            (2 * P.read (handle .a03) 0 - algebraMap k P.Ring a.c03 * P.read (handle .b03) 0))) *
          P.read (handle .a03) 1 := by
      rw [hP1_X1] at hP1_x1
      linear_combination hP1_x1
    have he0 := congrArg e h0
    conv_lhs at he0 => rw [map_mul, hcA, hX1_eq]
    conv_rhs at he0 => rw [map_mul, hcB, hx1_eq]
    exact he0
  have hcB_zero : cB = 0 := by
    let ev0 : MvPolynomial (Fin 4 × ℕ+) (OrderZeroRing a tests) →ₐ[OrderZeroRing a tests]
        OrderZeroRing a tests :=
      aeval fun p => if p = (0, 1) then 1 else 0
    have hev : ev0 (C cA * X (1, 1)) = ev0 (C cB * X (0, 1)) := congrArg (fun p => ev0 p) hrel
    simp [ev0] at hev
    exact hev.symm
  have hrhs_zero : (2 * P.read (handle .b03) 0 *
        (P.read (handle .a03) 0 - P.read (longitude03 a) 0 * algebraMap k P.Ring a.h03 *
          (2 * P.read (handle .a03) 0 - algebraMap k P.Ring a.c03 * P.read (handle .b03) 0))) *
        P.read (handle .a03) 1 = 0 := by
    apply e.injective
    rw [map_mul, hcB, hcB_zero, map_zero, zero_mul, map_zero]
  rw [hrhs_zero] at hP1_x1
  exact hP1_ne ((((U.u_L.mul U.u_h03).mul U.u_piv03).mul_right_eq_zero).mp hP1_x1)

/-- Every one of the four first-jet polygon coefficients `polygonCoeff a tests false j 1` is
nonzero whenever `A₀` is an integral domain and `exteriorMinorTest a ∈ ordinary tests`
(X l.6095–6101, 6169–6177). -/
theorem polygonCoeff_one_ne_zero (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    [IsDomain (OrderZeroRing a tests)] (htest : exteriorMinorTest a ∈ ordinary tests)
    (j : Fin 4) : polygonCoeff a tests false j 1 ≠ 0 := by
  let _ := ringFalseAlgebra a tests
  let P := presentation a tests false
  let e := ringFalseEquiv a tests htest
  let U := pivotDetUnits a tests htest
  have hx1_ne : P.read (handle .a03) 1 ≠ 0 := fun h0 => by
    have h : e (P.read (handle .a03) 1) = X (0, 1) :=
      ringFalseEquiv_read_free a tests htest 0 1
    rw [h0, map_zero] at h
    exact MvPolynomial.X_ne_zero (0, 1) h.symm
  have hX1_ne : P.read (handle .a12) 1 ≠ 0 := fun h0 => by
    have h : e (P.read (handle .a12) 1) = X (1, 1) :=
      ringFalseEquiv_read_free a tests htest 1 1
    rw [h0, map_zero] at h
    exact MvPolynomial.X_ne_zero (1, 1) h.symm
  have hP1_ne := polygonCoeff_one_ne_zero_one a tests htest U hx1_ne
  fin_cases j
  · change polygonCoeff a tests false 0 1 ≠ 0
    have hP0 : polygonCoeff a tests false 0 1 = P.read (handle .a03 ^ 2) 1 :=
      (handleCoeff_eq_polygon a tests false 0 1).symm
    rw [hP0, read_square_coeff1]
    exact fun h => hx1_ne (((U.u2.mul U.u_x0).mul_right_eq_zero).mp h)
  · exact hP1_ne
  · change polygonCoeff a tests false 2 1 ≠ 0
    have hP2 : polygonCoeff a tests false 2 1 = P.read (handle .a12 ^ 2) 1 :=
      (handleCoeff_eq_polygon a tests false 3 1).symm
    rw [hP2, read_square_coeff1]
    exact fun h => hX1_ne (((U.u2.mul U.u_X0).mul_right_eq_zero).mp h)
  · exact polygonCoeff_one_ne_zero_three a tests htest U hP1_ne

/-- Whenever `A₀` is an integral domain and `exteriorMinorTest a ∈ ordinary tests`,
the first-jet localized ring `MatchedArcs.Ring a tests true` (`final = true`) is an integral
domain (Lemma 10.1 / `PolygonData.afDomain`, X l.6090–6098, 6169–6177). -/
theorem ring_true_isDomain (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    [IsDomain (OrderZeroRing a tests)] (htest : exteriorMinorTest a ∈ ordinary tests) :
    IsDomain (Ring a tests true) := by
  let _ := ringTrueAlgebra a tests
  have _ : IsDomain (Ring a tests false) := ring_false_isDomain a tests htest
  have _ : IsLocalization.Away (firstJetProduct a tests) (Ring a tests true) :=
    ringTrue_isLocalization a tests
  have hpi : firstJetProduct a tests ≠ 0 := by
    rw [firstJetProduct, Finset.prod_ne_zero_iff]
    exact fun j _ => polygonCoeff_one_ne_zero a tests htest j
  have hle : Submonoid.powers (firstJetProduct a tests) ≤ nonZeroDivisors (Ring a tests false) := by
    rintro x ⟨n, rfl⟩
    rw [mem_nonZeroDivisors_iff_ne_zero]
    exact pow_ne_zero n hpi
  exact IsLocalization.isDomain_of_le_nonZeroDivisors (Ring a tests true) hle

/-- Specialization of `ring_false_isDomain` to `jacobianTests a tests`. -/
theorem ring_false_isDomain_jacobianTests (a : ActiveData k)
    (tests : Set (MvPolynomial Coordinate k))
    [IsDomain (OrderZeroRing a (jacobianTests a tests))] :
    IsDomain (Ring a (jacobianTests a tests) false) :=
  ring_false_isDomain a (jacobianTests a tests) (Or.inl (Set.mem_insert _ _))

/-- Specialization of `ring_true_isDomain` to `jacobianTests a tests`. -/
theorem ring_true_isDomain_jacobianTests (a : ActiveData k)
    (tests : Set (MvPolynomial Coordinate k))
    [IsDomain (OrderZeroRing a (jacobianTests a tests))] :
    IsDomain (Ring a (jacobianTests a tests) true) :=
  ring_true_isDomain a (jacobianTests a tests) (Or.inl (Set.mem_insert _ _))

end ExoticS4.Handles.MatchedArcs
