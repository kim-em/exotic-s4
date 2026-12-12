/-
Chinese Remainder Theorem splitting of total residues, Frobenius pairings, dual bases,
Casimir/handle elements, and Frobenius comultiplication for nodal polynomials
`P(X) = ∏ i, (X - C (c i)) ^ (m i)` over an arbitrary commutative ring.
-/
module

public import Mathlib
public import ExoticS4.Lib.Algebra.Toolkit
public import ExoticS4.Lib.Algebra.ResiduePairing

/-!
# Total residue splitting and CRT Frobenius decomposition for nodal polynomials

This file develops the pure commutative-algebra Chinese Remainder Theorem (CRT) splitting of
total residues and Frobenius algebra structures for nodal / multi-center polynomials
`P(X) = ∏ i : ι, (X - C (c i)) ^ (m i)` over any commutative ring `R`, assuming pairwise
separation `IsUnit (c i - c j)` for `i ≠ j` (Paper F, Lemma 4.3; Paper X, §5.1).

No field, domain, characteristic-zero, or separability hypothesis is needed; every identity holds
integrally over an arbitrary commutative ring `R`.

## Main definitions

* `centerFactor`, `nodalPoly`, `complementPoly`: the local factor `(X - C c) ^ m`, the nodal
  polynomial `∏ i, (X - C (c i)) ^ (m i)`, and the complementary product `q_i = ∏_{j ≠ i} P_j`.
* `crtEquiv`, `crtEquivAdjoinRoot`: the `R`-algebra CRT equivalence decomposing
  `R[X] ⧸ (nodalPoly c m)` into `∀ i, R[X] ⧸ ((X - C (c i)) ^ (m i))`.
* `centerIdempotent`, `centerIdempotentPoly`, `crtInterpPoly`: orthogonal center idempotents,
  their canonical low-degree polynomial lifts, and explicit Hermite/CRT interpolation.
* `dAdicTrunc`, `shiftAdjoinRootEquiv`, `shiftedPowerBasis`: `(X - a)`-adic Taylor truncation,
  translation equivalence `AdjoinRoot (X ^ n) ≃ₐ[R] AdjoinRoot ((X - C a) ^ n)`, and shifted
  power basis `{(X - a)^k}_{k < n}`.
* `localResidue`, `weightedLocalResidue`, `localResiduePairing`, `weightedLocalPairing`:
  local and `q_i⁻¹`-weighted residue functionals and their symmetric perfect Frobenius pairings.
* `weightedLocalDualBasis`, `crtBasis`, `crtDualBasis`, `weightedLocalCasimir`, `globalCasimir`,
  `weightedLocalComul`, `globalComul`, `weightedLocalHandleElem`, `globalHandleElem`: explicit
  dual bases, Casimir elements, Frobenius comultiplications, and handle elements.

## Main results

* `modByMonic_nodalPoly_eq_sum`: explicit partial-fraction remainder decomposition modulo
  `nodalPoly c m`.
* `totalResidue_eq_sum_localResidue`, `lastCoeff_nodalPoly_eq_sum_weightedLocalResidue`:
  the global total residue splits as the sum of the `q_i⁻¹`-weighted local residues.
* `totalResidue_simple_eq_sum_eval`, `eulerJacobi_vanishing`, `eulerJacobi_top`: classical
  Lagrange and Euler–Jacobi formulas in the simple-root case `m_i = 1`.
* `weightedLocalResidue_double_at_center`, `totalResidue_double_eq_sum_deriv`: explicit
  quotient-rule derivative residue formula in the double-root / nodal case `m_i = 2`.
* `residuePairing_crt_orthogonal`: the global residue pairing splits orthogonally under CRT into
  the sum of the weighted local perfect Frobenius pairings.
* `frobenius_comult_crt_splitting`, `globalCasimir_eq_sum_localCasimir`,
  `globalHandleElem_eq_derivative`: compatibility of the Frobenius comultiplication, Casimir
  element, and handle element `[P']` with CRT.
-/

@[expose] public noncomputable section

namespace ExoticS4.TotalResidueSplitting

open Polynomial
open scoped TensorProduct

variable {R : Type*} [CommRing R]

/-! ### Section 1: Nodal polynomials and pairwise coprimality -/

/-- The local monic factor `(X - C c) ^ m` centered at `c` with multiplicity `m`. -/
abbrev centerFactor (c : R) (m : ℕ) : R[X] :=
  (X - C c) ^ m

/-- The nodal (multi-center) polynomial `∏ i, (X - C (c i)) ^ (m i)`. -/
def nodalPoly {ι : Type*} [Fintype ι] (c : ι → R) (m : ι → ℕ) : R[X] :=
  ∏ i : ι, (X - C (c i)) ^ (m i)

/-- The complementary factor `q_i(X) = ∏_{j ≠ i} (X - C (c j)) ^ (m j)`. -/
def complementPoly {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (m : ι → ℕ) (i : ι) : R[X] :=
  ∏ j ∈ Finset.univ.erase i, (X - C (c j)) ^ (m j)

theorem monic_centerFactor (c : R) (m : ℕ) : (centerFactor c m).Monic :=
  (monic_X_sub_C c).pow m

theorem monic_nodalPoly {ι : Type*} [Fintype ι] (c : ι → R) (m : ι → ℕ) :
    (nodalPoly c m).Monic :=
  monic_prod_of_monic Finset.univ _ fun i _ => monic_centerFactor (c i) (m i)

theorem monic_complementPoly {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (m : ι → ℕ) (i : ι) : (complementPoly c m i).Monic :=
  monic_prod_of_monic _ _ fun j _ => monic_centerFactor (c j) (m j)

theorem nodalPoly_eq_centerFactor_mul_complementPoly {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (m : ι → ℕ) (i : ι) :
    nodalPoly c m = (X - C (c i)) ^ (m i) * complementPoly c m i := by
  unfold nodalPoly complementPoly
  exact (Finset.mul_prod_erase Finset.univ (fun j => (X - C (c j)) ^ (m j))
    (Finset.mem_univ i)).symm

theorem centerFactor_dvd_complementPoly_of_ne {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (m : ι → ℕ) {i j : ι} (hij : j ≠ i) :
    (X - C (c j)) ^ (m j) ∣ complementPoly c m i :=
  Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩)

theorem centerFactor_dvd_nodalPoly {ι : Type*} [Fintype ι] (c : ι → R) (m : ι → ℕ) (i : ι) :
    (X - C (c i)) ^ (m i) ∣ nodalPoly c m :=
  Finset.dvd_prod_of_mem _ (Finset.mem_univ i)

theorem nodalPoly_const_pow {ι : Type*} [Fintype ι] (c : ι → R) (a : ℕ) :
    nodalPoly c (fun _ => a) = (nodalPoly c (fun _ => 1)) ^ a := by
  unfold nodalPoly
  simp [Finset.prod_pow]

theorem natDegree_centerFactor [Nontrivial R] (c : R) (m : ℕ) :
    (centerFactor c m).natDegree = m := by
  unfold centerFactor
  rw [(monic_X_sub_C c).natDegree_pow, natDegree_X_sub_C, mul_one]

theorem natDegree_nodalPoly [Nontrivial R] {ι : Type*} [Fintype ι] (c : ι → R) (m : ι → ℕ) :
    (nodalPoly c m).natDegree = ∑ i : ι, m i := by
  unfold nodalPoly
  rw [natDegree_prod_of_monic _ _ (fun i _ => monic_centerFactor (c i) (m i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact natDegree_centerFactor (c i) (m i)

theorem natDegree_complementPoly [Nontrivial R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (m : ι → ℕ) (i : ι) :
    (complementPoly c m i).natDegree = ∑ j ∈ Finset.univ.erase i, m j := by
  unfold complementPoly
  rw [natDegree_prod_of_monic _ _ (fun j _ => monic_centerFactor (c j) (m j))]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact natDegree_centerFactor (c j) (m j)

theorem eval_complementPoly {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (m : ι → ℕ) (i : ι) :
    (complementPoly c m i).eval (c i) =
      ∏ j ∈ Finset.univ.erase i, (c i - c j) ^ (m j) := by
  unfold complementPoly
  simp [eval_prod]

theorem isUnit_eval_complementPoly {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (m : ι → ℕ) (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j)) (i : ι) :
    IsUnit ((complementPoly c m i).eval (c i)) := by
  rw [eval_complementPoly]
  exact Finset.prod_induction _ (fun x => IsUnit x) (fun _ _ ha hb => ha.mul hb) isUnit_one
    fun j hj => (hc (Finset.mem_erase.mp hj).1.symm).pow (m j)

/-- If `c₁ - c₂` is a unit in `R`, then `X - C c₁` and `X - C c₂` are coprime in `R[X]`. -/
theorem isCoprime_linear_of_isUnit_sub {c₁ c₂ : R} (h : IsUnit (c₁ - c₂)) :
    IsCoprime (X - C c₁) (X - C c₂) := by
  obtain ⟨u, hu⟩ := h
  refine ⟨C (-(↑u⁻¹ : R)), C (↑u⁻¹ : R), ?_⟩
  have h1 : (-(↑u⁻¹ : R)) * (-c₁) + (↑u⁻¹ : R) * (-c₂) = 1 := by
    calc (-(↑u⁻¹ : R)) * (-c₁) + (↑u⁻¹ : R) * (-c₂)
        = (↑u⁻¹ : R) * (c₁ - c₂) := by ring
      _ = (↑u⁻¹ : R) * (u : R) := by rw [hu]
      _ = 1 := u.inv_mul
  calc C (-(↑u⁻¹ : R)) * (X - C c₁) + C (↑u⁻¹ : R) * (X - C c₂)
      = C (-(↑u⁻¹ : R) * (-c₁) + (↑u⁻¹ : R) * (-c₂)) := by
        simp only [map_add, map_mul, map_neg]
        ring
    _ = 1 := by rw [h1, map_one]

/-- Powers of linear factors with unit difference are coprime in `R[X]`. -/
theorem isCoprime_linear_pow_of_isUnit_sub {c₁ c₂ : R} (h : IsUnit (c₁ - c₂)) (m₁ m₂ : ℕ) :
    IsCoprime ((X - C c₁) ^ m₁) ((X - C c₂) ^ m₂) :=
  (isCoprime_linear_of_isUnit_sub h).pow

/-- Each local factor `(X - C (c i)) ^ (m i)` is coprime to the complementary product `q_i`. -/
theorem isCoprime_centerFactor_complementPoly {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (m : ι → ℕ) (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j)) (i : ι) :
    IsCoprime ((X - C (c i)) ^ (m i)) (complementPoly c m i) := by
  unfold complementPoly
  exact IsCoprime.prod_right fun j hj =>
    isCoprime_linear_pow_of_isUnit_sub (hc (Finset.mem_erase.mp hj).1.symm) (m i) (m j)

/-- Pairwise coprimality of the principal ideals generated by `(X - C (c i)) ^ (m i)`. -/
theorem isCoprime_span_centerFactor {ι : Type*} (c : ι → R) (m : ι → ℕ)
    (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j)) {i j : ι} (hij : i ≠ j) :
    IsCoprime (Ideal.span ({(X - C (c i)) ^ (m i)} : Set R[X]))
      (Ideal.span ({(X - C (c j)) ^ (m j)} : Set R[X])) :=
  (Ideal.isCoprime_span_singleton_iff _ _).mpr
    (isCoprime_linear_pow_of_isUnit_sub (hc hij) (m i) (m j))

/-- The principal ideal `(nodalPoly c m)` equals the infimum of the local principal ideals. -/
theorem span_nodalPoly_eq_iInf {ι : Type*} [Fintype ι] (c : ι → R) (m : ι → ℕ)
    (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j)) :
    Ideal.span ({nodalPoly c m} : Set R[X]) =
      ⨅ i : ι, Ideal.span ({(X - C (c i)) ^ (m i)} : Set R[X]) := by
  unfold nodalPoly
  exact (Ideal.iInf_span_singleton fun i j hij =>
    isCoprime_linear_pow_of_isUnit_sub (hc hij) (m i) (m j)).symm

/-- The complementary product `q_i` projects to a unit in `AdjoinRoot ((X - C (c i)) ^ (m i))`. -/
theorem isUnit_mk_complementPoly {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (m : ι → ℕ) (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j)) (i : ι) :
    IsUnit (AdjoinRoot.mk ((X - C (c i)) ^ (m i)) (complementPoly c m i)) := by
  obtain ⟨a, b, hab⟩ := isCoprime_centerFactor_complementPoly c m hc i
  refine isUnit_iff_exists_inv.mpr ⟨AdjoinRoot.mk ((X - C (c i)) ^ (m i)) b, ?_⟩
  rw [← map_mul, mul_comm (complementPoly c m i) b]
  have h1 : b * complementPoly c m i = 1 - a * (X - C (c i)) ^ (m i) :=
    eq_sub_of_add_eq' hab
  rw [h1, map_sub, map_one, map_mul, AdjoinRoot.mk_self, mul_zero, sub_zero]

/-- The class of `q_i` as a unit in `AdjoinRoot ((X - C (c i)) ^ (m i))`. -/
def complementUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (m : ι → ℕ) (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j)) (i : ι) :
    (AdjoinRoot ((X - C (c i)) ^ (m i)))ˣ :=
  (isUnit_mk_complementPoly c m hc i).unit

/-- The inverse of `[q_i]` in `AdjoinRoot ((X - C (c i)) ^ (m i))`. -/
def complementUnitInv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (m : ι → ℕ) (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j)) (i : ι) :
    AdjoinRoot ((X - C (c i)) ^ (m i)) :=
  ↑(complementUnit c m hc i)⁻¹

@[simp]
theorem coe_complementUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (m : ι → ℕ) (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j)) (i : ι) :
    (complementUnit c m hc i : AdjoinRoot ((X - C (c i)) ^ (m i))) =
      AdjoinRoot.mk ((X - C (c i)) ^ (m i)) (complementPoly c m i) :=
  (isUnit_mk_complementPoly c m hc i).unit_spec

@[simp]
theorem mk_complementPoly_mul_complementUnitInv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (m : ι → ℕ) (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j)) (i : ι) :
    AdjoinRoot.mk ((X - C (c i)) ^ (m i)) (complementPoly c m i) *
      complementUnitInv c m hc i = 1 := by
  rw [← coe_complementUnit c m hc i, complementUnitInv]
  exact Units.mul_inv _

@[simp]
theorem complementUnitInv_mul_mk_complementPoly {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (m : ι → ℕ) (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j)) (i : ι) :
    complementUnitInv c m hc i *
      AdjoinRoot.mk ((X - C (c i)) ^ (m i)) (complementPoly c m i) = 1 := by
  rw [mul_comm, mk_complementPoly_mul_complementUnitInv]

/-! ### Section 2: Chinese Remainder Theorem equivalence and center idempotents -/

theorem pairwise_isCoprime_span_centerFactor {ι : Type*} (c : ι → R) (m : ι → ℕ)
    (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j)) :
    Pairwise (Function.onFun IsCoprime
      fun i : ι => Ideal.span ({(X - C (c i)) ^ (m i)} : Set R[X])) :=
  fun _ _ hij => isCoprime_span_centerFactor c m hc hij

/-- The Chinese Remainder Theorem `R`-algebra equivalence
`R[X] ⧸ (nodalPoly c m) ≃ₐ[R] ∀ i, R[X] ⧸ ((X - C (c i)) ^ (m i))`. -/
def crtEquiv {ι : Type*} [Fintype ι] (c : ι → R) (m : ι → ℕ)
    (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j)) :
    (R[X] ⧸ Ideal.span ({nodalPoly c m} : Set R[X])) ≃ₐ[R]
      ∀ i : ι, R[X] ⧸ Ideal.span ({(X - C (c i)) ^ (m i)} : Set R[X]) :=
  AlgEquiv.ofCommutes
    ((Ideal.quotEquivOfEq (span_nodalPoly_eq_iInf c m hc)).trans
      (Ideal.quotientInfRingEquivPiQuotient
        (fun i : ι => Ideal.span ({(X - C (c i)) ^ (m i)} : Set R[X]))
        (pairwise_isCoprime_span_centerFactor c m hc)))
    (fun r => by
      funext i
      change Ideal.quotientInfRingEquivPiQuotient
        (fun j : ι => Ideal.span ({(X - C (c j)) ^ (m j)} : Set R[X]))
        (pairwise_isCoprime_span_centerFactor c m hc)
        (Ideal.quotEquivOfEq (span_nodalPoly_eq_iInf c m hc) (Ideal.Quotient.mk _ (C r))) i =
        Ideal.Quotient.mk _ (C r)
      rw [Ideal.quotEquivOfEq_mk]
      exact Ideal.quotientInfRingEquivPiQuotient_mk_apply
        (hf := pairwise_isCoprime_span_centerFactor c m hc) (C r) i)

@[simp]
theorem crtEquiv_mk {ι : Type*} [Fintype ι] (c : ι → R) (m : ι → ℕ)
    (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j)) (p : R[X]) (i : ι) :
    crtEquiv c m hc (Ideal.Quotient.mk _ p) i = Ideal.Quotient.mk _ p := by
  change Ideal.quotientInfRingEquivPiQuotient
    (fun j : ι => Ideal.span ({(X - C (c j)) ^ (m j)} : Set R[X]))
    (pairwise_isCoprime_span_centerFactor c m hc)
    (Ideal.quotEquivOfEq (span_nodalPoly_eq_iInf c m hc) (Ideal.Quotient.mk _ p)) i =
    Ideal.Quotient.mk _ p
  rw [Ideal.quotEquivOfEq_mk]
  exact Ideal.quotientInfRingEquivPiQuotient_mk_apply
    (hf := pairwise_isCoprime_span_centerFactor c m hc) p i

/-- The CRT `R`-algebra equivalence stated directly on `AdjoinRoot`. -/
def crtEquivAdjoinRoot {ι : Type*} [Fintype ι] (c : ι → R) (m : ι → ℕ)
    (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j)) :
    AdjoinRoot (nodalPoly c m) ≃ₐ[R] ∀ i : ι, AdjoinRoot ((X - C (c i)) ^ (m i)) :=
  crtEquiv c m hc

@[simp]
theorem crtEquivAdjoinRoot_mk {ι : Type*} [Fintype ι] (c : ι → R) (m : ι → ℕ)
    (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j)) (p : R[X]) (i : ι) :
    crtEquivAdjoinRoot c m hc (AdjoinRoot.mk (nodalPoly c m) p) i =
      AdjoinRoot.mk ((X - C (c i)) ^ (m i)) p :=
  crtEquiv_mk c m hc p i

/-- The `i`-th CRT projection
`AdjoinRoot (nodalPoly c m) →ₐ[R] AdjoinRoot ((X - C (c i)) ^ (m i))`. -/
def crtProj {ι : Type*} [Fintype ι] (c : ι → R) (m : ι → ℕ)
    (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j)) (i : ι) :
    AdjoinRoot (nodalPoly c m) →ₐ[R] AdjoinRoot ((X - C (c i)) ^ (m i)) :=
  (Pi.evalAlgHom R (fun j => AdjoinRoot ((X - C (c j)) ^ (m j))) i).comp
    (crtEquivAdjoinRoot c m hc).toAlgHom

theorem crtProj_apply {ι : Type*} [Fintype ι] (c : ι → R) (m : ι → ℕ)
    (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j)) (i : ι) (x : AdjoinRoot (nodalPoly c m)) :
    crtProj c m hc i x = crtEquivAdjoinRoot c m hc x i :=
  rfl

@[simp]
theorem crtProj_mk {ι : Type*} [Fintype ι] (c : ι → R) (m : ι → ℕ)
    (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j)) (i : ι) (p : R[X]) :
    crtProj c m hc i (AdjoinRoot.mk (nodalPoly c m) p) =
      AdjoinRoot.mk ((X - C (c i)) ^ (m i)) p :=
  crtEquivAdjoinRoot_mk c m hc p i

/-- Two elements of `AdjoinRoot (nodalPoly c m)` are equal iff all their CRT projections agree. -/
theorem eq_iff_forall_crtProj_eq {ι : Type*} [Fintype ι] (c : ι → R) (m : ι → ℕ)
    (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j)) {x y : AdjoinRoot (nodalPoly c m)} :
    x = y ↔ ∀ i : ι, crtProj c m hc i x = crtProj c m hc i y := by
  constructor
  · rintro rfl _; rfl
  · intro h
    apply (crtEquivAdjoinRoot c m hc).injective
    funext i
    exact h i

/-- The `i`-th CRT inclusion `AdjoinRoot ((X - C (c i)) ^ (m i)) →ₗ[R] AdjoinRoot (nodalPoly c m)`
sending `a` to the unique element projecting to `a` at `i` and `0` at `j ≠ i`. -/
def crtIncl {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι → R) (m : ι → ℕ)
    (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j)) (i : ι) :
    AdjoinRoot ((X - C (c i)) ^ (m i)) →ₗ[R] AdjoinRoot (nodalPoly c m) :=
  (crtEquivAdjoinRoot c m hc).symm.toLinearMap.comp
    (LinearMap.single R (fun j => AdjoinRoot ((X - C (c j)) ^ (m j))) i)

@[simp]
theorem crtProj_crtIncl {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι → R) (m : ι → ℕ)
    (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j)) (i j : ι)
    (a : AdjoinRoot ((X - C (c i)) ^ (m i))) :
    crtProj c m hc j (crtIncl c m hc i a) =
      Pi.single (M := fun k => AdjoinRoot ((X - C (c k)) ^ (m k))) i a j := by
  change crtEquivAdjoinRoot c m hc ((crtEquivAdjoinRoot c m hc).symm (Pi.single i a)) j = _
  rw [AlgEquiv.apply_symm_apply]

theorem crtProj_crtIncl_same {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι → R) (m : ι → ℕ)
    (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j)) (i : ι)
    (a : AdjoinRoot ((X - C (c i)) ^ (m i))) :
    crtProj c m hc i (crtIncl c m hc i a) = a := by
  rw [crtProj_crtIncl, Pi.single_eq_same]

theorem crtProj_crtIncl_ne {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι → R) (m : ι → ℕ)
    (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j)) {i j : ι} (hji : j ≠ i)
    (a : AdjoinRoot ((X - C (c i)) ^ (m i))) :
    crtProj c m hc j (crtIncl c m hc i a) = 0 := by
  rw [crtProj_crtIncl, Pi.single_eq_of_ne hji]

theorem crtIncl_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι → R) (m : ι → ℕ)
    (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j)) (i : ι)
    (a b : AdjoinRoot ((X - C (c i)) ^ (m i))) :
    crtIncl c m hc i (a * b) = crtIncl c m hc i a * crtIncl c m hc i b := by
  rw [eq_iff_forall_crtProj_eq c m hc]
  intro j
  rw [map_mul (crtProj c m hc j)]
  by_cases hji : j = i
  · subst hji; simp
  · simp [hji]

theorem crtIncl_mul_ne {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι → R) (m : ι → ℕ)
    (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j)) {i j : ι} (hij : i ≠ j)
    (a : AdjoinRoot ((X - C (c i)) ^ (m i))) (b : AdjoinRoot ((X - C (c j)) ^ (m j))) :
    crtIncl c m hc i a * crtIncl c m hc j b = 0 := by
  rw [eq_iff_forall_crtProj_eq c m hc]
  intro k
  rw [map_mul, map_zero]
  by_cases hki : k = i
  · subst hki; rw [crtProj_crtIncl_ne c m hc hij, mul_zero]
  · rw [crtProj_crtIncl_ne c m hc hki, zero_mul]

theorem crtIncl_mul_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι → R) (m : ι → ℕ)
    (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j)) (i : ι)
    (a : AdjoinRoot ((X - C (c i)) ^ (m i))) (x : AdjoinRoot (nodalPoly c m)) :
    crtIncl c m hc i a * x = crtIncl c m hc i (a * crtProj c m hc i x) := by
  rw [eq_iff_forall_crtProj_eq c m hc]
  intro j
  rw [map_mul]
  by_cases hji : j = i
  · subst hji; simp
  · simp [hji]

theorem sum_crtIncl_crtProj {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι → R) (m : ι → ℕ)
    (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j)) (x : AdjoinRoot (nodalPoly c m)) :
    ∑ i : ι, crtIncl c m hc i (crtProj c m hc i x) = x := by
  rw [eq_iff_forall_crtProj_eq c m hc]
  intro j
  rw [map_sum, Finset.sum_eq_single j]
  · exact crtProj_crtIncl_same c m hc j _
  · intro i _ hij; exact crtProj_crtIncl_ne c m hc hij.symm _
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- The orthogonal CRT idempotent supported at center `i`. -/
def centerIdempotent {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι → R) (m : ι → ℕ)
    (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j)) (i : ι) : AdjoinRoot (nodalPoly c m) :=
  crtIncl c m hc i 1

@[simp]
theorem crtProj_centerIdempotent_same {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (m : ι → ℕ) (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j)) (i : ι) :
    crtProj c m hc i (centerIdempotent c m hc i) = 1 :=
  crtProj_crtIncl_same c m hc i 1

@[simp]
theorem crtProj_centerIdempotent_ne {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (m : ι → ℕ) (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j)) {i j : ι} (hji : j ≠ i) :
    crtProj c m hc j (centerIdempotent c m hc i) = 0 :=
  crtProj_crtIncl_ne c m hc hji 1

theorem centerIdempotent_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (m : ι → ℕ) (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j)) (i : ι) :
    centerIdempotent c m hc i * centerIdempotent c m hc i = centerIdempotent c m hc i := by
  unfold centerIdempotent
  rw [← crtIncl_mul, mul_one]

theorem isIdempotentElem_centerIdempotent {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (m : ι → ℕ) (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j)) (i : ι) :
    IsIdempotentElem (centerIdempotent c m hc i) :=
  centerIdempotent_sq c m hc i

theorem centerIdempotent_mul_ne {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (m : ι → ℕ) (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j)) {i j : ι} (hij : i ≠ j) :
    centerIdempotent c m hc i * centerIdempotent c m hc j = 0 :=
  crtIncl_mul_ne c m hc hij 1 1

theorem sum_centerIdempotent {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (m : ι → ℕ) (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j)) :
    ∑ i : ι, centerIdempotent c m hc i = 1 := by
  simpa [centerIdempotent] using sum_crtIncl_crtProj c m hc 1

theorem centerIdempotent_mul_eq_crtIncl {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (m : ι → ℕ) (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j)) (i : ι)
    (x : AdjoinRoot (nodalPoly c m)) :
    centerIdempotent c m hc i * x = crtIncl c m hc i (crtProj c m hc i x) := by
  unfold centerIdempotent
  rw [crtIncl_mul_eq, one_mul]

/-- Uniqueness characterization of `centerIdempotent i` by its congruences modulo
`(X - C (c j)) ^ (m j)`. -/
theorem eq_centerIdempotent_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (m : ι → ℕ) (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j))
    (i : ι) (e : AdjoinRoot (nodalPoly c m)) :
    e = centerIdempotent c m hc i ↔
      crtProj c m hc i e = 1 ∧ ∀ j, j ≠ i → crtProj c m hc j e = 0 := by
  rw [eq_iff_forall_crtProj_eq c m hc]
  constructor
  · intro h
    refine ⟨by rw [h i, crtProj_centerIdempotent_same], fun j hji => ?_⟩
    rw [h j, crtProj_centerIdempotent_ne c m hc hji]
  · rintro ⟨hi, hj⟩ k
    by_cases hki : k = i
    · subst hki; rw [hi, crtProj_centerIdempotent_same]
    · rw [hj k hki, crtProj_centerIdempotent_ne c m hc hki]

/-! #### Explicit polynomial idempotent lifts and partial-fraction remainder decomposition -/

/-- The canonical polynomial representative of `[q_i]⁻¹` modulo `(X - C (c i)) ^ (m i)`,
having degree strictly less than `m i` (and equal to `0` when `m i = 0`). -/
def complementInvPoly {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (m : ι → ℕ) (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j)) (i : ι) : R[X] :=
  AdjoinRoot.modByMonicHom (monic_centerFactor (c i) (m i)) (complementUnitInv c m hc i)

@[simp]
theorem mk_complementInvPoly {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (m : ι → ℕ) (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j)) (i : ι) :
    AdjoinRoot.mk ((X - C (c i)) ^ (m i)) (complementInvPoly c m hc i) =
      complementUnitInv c m hc i := by
  obtain ⟨p, hp⟩ := AdjoinRoot.mk_surjective (complementUnitInv c m hc i)
  unfold complementInvPoly
  rw [← hp, AdjoinRoot.modByMonicHom_mk, AdjoinRoot.mk_modByMonic]

theorem degree_complementInvPoly_lt [Nontrivial R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (m : ι → ℕ) (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j)) (i : ι) :
    (complementInvPoly c m hc i).degree < ((X - C (c i)) ^ (m i)).degree := by
  obtain ⟨p, hp⟩ := AdjoinRoot.mk_surjective (complementUnitInv c m hc i)
  unfold complementInvPoly
  rw [← hp, AdjoinRoot.modByMonicHom_mk]
  exact degree_modByMonic_lt p (monic_centerFactor (c i) (m i))

/-- Canonical low-degree polynomial lift of the `i`-th center idempotent:
`e_i(X) = q_i(X) * w_i(X)` where `w_i ≡ q_i⁻¹ mod (X - C (c i)) ^ (m i)`. -/
def centerIdempotentPoly {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (m : ι → ℕ) (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j)) (i : ι) : R[X] :=
  complementPoly c m i * complementInvPoly c m hc i

theorem degree_centerIdempotentPoly_lt [Nontrivial R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (m : ι → ℕ) (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j)) (i : ι) :
    (centerIdempotentPoly c m hc i).degree < (nodalPoly c m).degree := by
  unfold centerIdempotentPoly
  have hq : (complementPoly c m i).Monic := monic_complementPoly c m i
  rw [nodalPoly_eq_centerFactor_mul_complementPoly c m i, mul_comm (complementPoly c m i),
    hq.degree_mul, hq.degree_mul]
  exact WithBot.add_lt_add_right (degree_ne_bot.mpr hq.ne_zero)
    (degree_complementInvPoly_lt c m hc i)

@[simp]
theorem mk_centerIdempotentPoly_same {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (m : ι → ℕ) (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j)) (i : ι) :
    AdjoinRoot.mk ((X - C (c i)) ^ (m i)) (centerIdempotentPoly c m hc i) = 1 := by
  unfold centerIdempotentPoly
  rw [map_mul, mk_complementInvPoly, mk_complementPoly_mul_complementUnitInv]

@[simp]
theorem mk_centerIdempotentPoly_ne {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (m : ι → ℕ) (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j)) {i j : ι} (hji : j ≠ i) :
    AdjoinRoot.mk ((X - C (c j)) ^ (m j)) (centerIdempotentPoly c m hc i) = 0 := by
  unfold centerIdempotentPoly
  rw [map_mul]
  obtain ⟨r, hr⟩ := centerFactor_dvd_complementPoly_of_ne c m hji
  rw [hr, map_mul, AdjoinRoot.mk_self, zero_mul, zero_mul]

@[simp]
theorem mk_centerIdempotentPoly {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (m : ι → ℕ) (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j)) (i : ι) :
    AdjoinRoot.mk (nodalPoly c m) (centerIdempotentPoly c m hc i) =
      centerIdempotent c m hc i := by
  rw [eq_centerIdempotent_iff]
  exact ⟨by rw [crtProj_mk]; exact mk_centerIdempotentPoly_same c m hc i,
    fun j hji => by rw [crtProj_mk]; exact mk_centerIdempotentPoly_ne c m hc hji⟩

/-- Explicit Hermite/CRT interpolation polynomial: given target polynomials `f : ι → R[X]`,
produces the unique polynomial of degree `< deg (nodalPoly c m)` congruent to `f i` modulo
`(X - C (c i)) ^ (m i)` for every `i`. -/
def crtInterpPoly {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (m : ι → ℕ) (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j))
    (f : ι → R[X]) : R[X] :=
  ∑ i : ι, complementPoly c m i *
    ((complementInvPoly c m hc i * f i) %ₘ (X - C (c i)) ^ (m i))

theorem degree_crtInterpPoly_lt [Nontrivial R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (m : ι → ℕ) (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j))
    (f : ι → R[X]) :
    (crtInterpPoly c m hc f).degree < (nodalPoly c m).degree := by
  unfold crtInterpPoly
  refine (degree_sum_le _ _).trans_lt ?_
  rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _ |>.trans_eq
    (degree_eq_natDegree (monic_nodalPoly c m).ne_zero).symm)]
  intro i _
  have hq : (complementPoly c m i).Monic := monic_complementPoly c m i
  rw [nodalPoly_eq_centerFactor_mul_complementPoly c m i, mul_comm (complementPoly c m i),
    hq.degree_mul, hq.degree_mul]
  exact WithBot.add_lt_add_right (degree_ne_bot.mpr hq.ne_zero)
    (degree_modByMonic_lt _ (monic_centerFactor (c i) (m i)))

theorem mk_crtInterpPoly_center {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (m : ι → ℕ) (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j))
    (f : ι → R[X]) (j : ι) :
    AdjoinRoot.mk ((X - C (c j)) ^ (m j)) (crtInterpPoly c m hc f) =
      AdjoinRoot.mk ((X - C (c j)) ^ (m j)) (f j) := by
  unfold crtInterpPoly
  rw [map_sum, Finset.sum_eq_single j]
  · rw [map_mul, AdjoinRoot.mk_modByMonic, map_mul, mk_complementInvPoly, ← mul_assoc,
      mk_complementPoly_mul_complementUnitInv, one_mul]
  · intro i _ hij
    rw [map_mul]
    obtain ⟨r, hr⟩ := centerFactor_dvd_complementPoly_of_ne c m hij.symm
    rw [hr, map_mul, AdjoinRoot.mk_self, zero_mul, zero_mul]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- **Explicit partial-fraction / Bézout remainder decomposition** modulo `nodalPoly c m`:
the remainder `F %ₘ nodalPoly c m` equals `∑ i, q_i * ((w_i * F) %ₘ (X - C (c i)) ^ (m i))`. -/
theorem modByMonic_nodalPoly_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (m : ι → ℕ) (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j)) (F : R[X]) :
    F %ₘ nodalPoly c m = crtInterpPoly c m hc (fun _ => F) := by
  nontriviality R
  have hmk : AdjoinRoot.mk (nodalPoly c m) (crtInterpPoly c m hc (fun _ => F)) =
      AdjoinRoot.mk (nodalPoly c m) F := by
    rw [eq_iff_forall_crtProj_eq c m hc]
    intro j
    rw [crtProj_mk, crtProj_mk]
    exact mk_crtInterpPoly_center c m hc (fun _ => F) j
  have hdvd : nodalPoly c m ∣ F - crtInterpPoly c m hc (fun _ => F) := by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
    change AdjoinRoot.mk (nodalPoly c m) (F - crtInterpPoly c m hc (fun _ => F)) = 0
    rw [map_sub, hmk, sub_self]
  obtain ⟨Q, hQ⟩ := hdvd
  have hsum : crtInterpPoly c m hc (fun _ => F) + nodalPoly c m * Q = F := by
    linear_combination -hQ
  exact (div_modByMonic_unique Q _ (monic_nodalPoly c m)
    ⟨hsum, degree_crtInterpPoly_lt c m hc (fun _ => F)⟩).2

/-- When `deg (nodalPoly c m) > 0`, the canonical idempotent polynomial lifts sum to `1`
literally in `R[X]`. -/
theorem sum_centerIdempotentPoly_eq_one [Nontrivial R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (m : ι → ℕ) (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j))
    (hpos : 0 < ∑ i : ι, m i) :
    ∑ i : ι, centerIdempotentPoly c m hc i = 1 := by
  have h1 : (1 : R[X]) %ₘ nodalPoly c m = 1 := by
    rw [modByMonic_eq_self_iff (monic_nodalPoly c m)]
    rw [degree_one, degree_eq_natDegree (monic_nodalPoly c m).ne_zero, natDegree_nodalPoly]
    exact_mod_cast hpos
  rw [← h1, modByMonic_nodalPoly_eq_sum c m hc 1]
  unfold crtInterpPoly centerIdempotentPoly
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_one, (modByMonic_eq_self_iff (monic_centerFactor (c i) (m i))).mpr
    (degree_complementInvPoly_lt c m hc i)]

/-! ### Section 3: `(X - a)`-adic Taylor expansion and local residues -/

/-- The `(X - C a)`-adic Taylor truncation of `f` of order `n`:
`∑_{k < n} C ((taylor a f).coeff k) * (X - C a) ^ k`. -/
def dAdicTrunc (a : R) (n : ℕ) (f : R[X]) : R[X] :=
  ∑ k ∈ Finset.range n, C ((taylor a f).coeff k) * (X - C a) ^ k

theorem degree_dAdicTrunc_lt [Nontrivial R] (a : R) (n : ℕ) (f : R[X]) :
    (dAdicTrunc a n f).degree < ((X - C a) ^ n).degree := by
  unfold dAdicTrunc
  refine (degree_sum_le _ _).trans_lt ?_
  have hbot : (⊥ : WithBot ℕ) < ((X - C a) ^ n).degree := by
    rw [degree_eq_natDegree (monic_centerFactor a n).ne_zero]
    exact WithBot.bot_lt_coe _
  rw [Finset.sup_lt_iff hbot]
  intro k hk
  have hkn : k < n := Finset.mem_range.mp hk
  have hCmul : (C ((taylor a f).coeff k) * (X - C a) ^ k).degree ≤ ((X - C a) ^ k).degree := by
    rw [← smul_eq_C_mul]
    exact degree_smul_le _ _
  calc (C ((taylor a f).coeff k) * (X - C a) ^ k).degree
      ≤ ((X - C a) ^ k).degree := hCmul
    _ = (k : WithBot ℕ) := by
        rw [degree_eq_natDegree (monic_centerFactor a k).ne_zero, natDegree_centerFactor]
    _ < (n : WithBot ℕ) := by exact_mod_cast hkn
    _ = ((X - C a) ^ n).degree := by
        rw [degree_eq_natDegree (monic_centerFactor a n).ne_zero, natDegree_centerFactor]

/-- Every polynomial `f` agrees modulo `(X - C a) ^ n` with its `(X - C a)`-adic Taylor
truncation `dAdicTrunc a n f`. -/
theorem centerFactor_dvd_sub_dAdicTrunc (a : R) (n : ℕ) (f : R[X]) :
    (X - C a) ^ n ∣ f - dAdicTrunc a n f := by
  have ht := sum_taylor_eq f a
  rw [Polynomial.sum_def] at ht
  let N := max n ((taylor a f).natDegree + 1)
  have hsub : (taylor a f).support ⊆ Finset.range N := fun k hk => by
    rw [Finset.mem_range]
    have hle := le_natDegree_of_mem_supp k hk
    omega
  have hf : f = ∑ k ∈ Finset.range N, C ((taylor a f).coeff k) * (X - C a) ^ k := by
    conv_lhs => rw [← ht]
    refine Finset.sum_subset (f := fun k => C ((taylor a f).coeff k) * (X - C a) ^ k) hsub ?_
    intro k _ hknot
    rw [notMem_support_iff.mp hknot, map_zero, zero_mul]
  have hsplit : Finset.range N = Finset.range n ∪ Finset.Ico n N := by
    ext k
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range n) (Finset.Ico n N) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    rw [Finset.mem_range] at hk1
    rw [Finset.mem_Ico] at hk2
    omega
  have hdiff : f - dAdicTrunc a n f =
      ∑ k ∈ Finset.Ico n N, C ((taylor a f).coeff k) * (X - C a) ^ k := by
    unfold dAdicTrunc
    conv_lhs => arg 1; rw [hf, hsplit, Finset.sum_union hdisj]
    exact add_sub_cancel_left _ _
  rw [hdiff]
  refine Finset.dvd_sum fun k hk => ?_
  have hnk : n ≤ k := (Finset.mem_Ico.mp hk).1
  exact dvd_mul_of_dvd_right (pow_dvd_pow _ hnk) _

/-- The remainder of `f` modulo `(X - C a) ^ n` is literally its `(X - C a)`-adic Taylor
truncation `dAdicTrunc a n f`. -/
theorem modByMonic_centerFactor_eq_dAdicTrunc (a : R) (n : ℕ) (f : R[X]) :
    f %ₘ (X - C a) ^ n = dAdicTrunc a n f := by
  nontriviality R
  obtain ⟨Q, hQ⟩ := centerFactor_dvd_sub_dAdicTrunc a n f
  have hsum : dAdicTrunc a n f + (X - C a) ^ n * Q = f := by linear_combination -hQ
  exact (div_modByMonic_unique Q _ (monic_centerFactor a n)
    ⟨hsum, degree_dAdicTrunc_lt a n f⟩).2

/-- The `(n - 1)`-st coefficient of `dAdicTrunc a n f` equals the `(n - 1)`-st Taylor coefficient
of `f` at `a`. -/
theorem coeff_dAdicTrunc_sub_one (a : R) {n : ℕ} (hn : 0 < n) (f : R[X]) :
    (dAdicTrunc a n f).coeff (n - 1) = (taylor a f).coeff (n - 1) := by
  nontriviality R
  unfold dAdicTrunc
  rw [← lcoeff_apply, map_sum]
  simp only [lcoeff_apply]
  rw [Finset.sum_eq_single (n - 1)]
  · rw [coeff_C_mul]
    have htop : ((X - C a) ^ (n - 1)).coeff (n - 1) = 1 := by
      simpa [natDegree_centerFactor] using (monic_centerFactor a (n - 1)).coeff_natDegree
    rw [htop, mul_one]
  · intro k hk hne
    have hkn : k < n := Finset.mem_range.mp hk
    have hzero : ((X - C a) ^ k).coeff (n - 1) = 0 :=
      coeff_eq_zero_of_natDegree_lt (by rw [natDegree_centerFactor]; omega)
    rw [coeff_C_mul, hzero, mul_zero]
  · intro hmem
    exact absurd (Finset.mem_range.mpr (by omega)) hmem

/-- Uniqueness of `(X - C a)`-adic expansion modulo `(X - C a) ^ n`: if
`f ≡ ∑_{k < n} g_k (X - C a)^k mod (X - C a)^n`, then `g_k = (taylor a f).coeff k` and
`g_k = (hasseDeriv k f).eval a` for every `k < n`. -/
theorem dAdicExpansion_unique (a : R) (n : ℕ) (f : R[X]) (g : ℕ → R)
    (h : (X - C a) ^ n ∣ f - ∑ k ∈ Finset.range n, C (g k) * (X - C a) ^ k)
    {k : ℕ} (hk : k < n) :
    g k = (taylor a f).coeff k ∧ g k = (hasseDeriv k f).eval a := by
  nontriviality R
  set p := ∑ j ∈ Finset.range n, C (g j) * (X - C a) ^ j
  have hdeg : p.degree < ((X - C a) ^ n).degree := by
    refine (degree_sum_le _ _).trans_lt ?_
    have hbot : (⊥ : WithBot ℕ) < ((X - C a) ^ n).degree := by
      rw [degree_eq_natDegree (monic_centerFactor a n).ne_zero]
      exact WithBot.bot_lt_coe _
    rw [Finset.sup_lt_iff hbot]
    intro j hj
    have hjn : j < n := Finset.mem_range.mp hj
    have hCmul : (C (g j) * (X - C a) ^ j).degree ≤ ((X - C a) ^ j).degree := by
      rw [← smul_eq_C_mul]
      exact degree_smul_le _ _
    calc (C (g j) * (X - C a) ^ j).degree
        ≤ ((X - C a) ^ j).degree := hCmul
      _ = (j : WithBot ℕ) := by
          rw [degree_eq_natDegree (monic_centerFactor a j).ne_zero, natDegree_centerFactor]
      _ < (n : WithBot ℕ) := by exact_mod_cast hjn
      _ = ((X - C a) ^ n).degree := by
          rw [degree_eq_natDegree (monic_centerFactor a n).ne_zero, natDegree_centerFactor]
  obtain ⟨Q, hQ⟩ := h
  have hp_eq : p = dAdicTrunc a n f := by
    have hsum : p + (X - C a) ^ n * Q = f := by linear_combination -hQ
    have hmod := (div_modByMonic_unique Q p (monic_centerFactor a n) ⟨hsum, hdeg⟩).2
    rw [← hmod, modByMonic_centerFactor_eq_dAdicTrunc]
  have htaylor_p : taylor a p = ∑ j ∈ Finset.range n, C (g j) * X ^ j := by
    simp only [p, map_sum, taylor_mul, taylor_C, taylor_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hlin : taylor a (X - C a) = X := by simp [taylor_apply]
    rw [hlin]
  have htaylor_d : taylor a (dAdicTrunc a n f) =
      ∑ j ∈ Finset.range n, C ((taylor a f).coeff j) * X ^ j := by
    simp only [dAdicTrunc, map_sum, taylor_mul, taylor_C, taylor_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hlin : taylor a (X - C a) = X := by simp [taylor_apply]
    rw [hlin]
  have heq : (taylor a p).coeff k = (taylor a (dAdicTrunc a n f)).coeff k :=
    congrArg (fun q => q.coeff k) (congrArg (taylor a) hp_eq)
  rw [htaylor_p, htaylor_d, ← lcoeff_apply, ← lcoeff_apply, map_sum, map_sum] at heq
  simp only [lcoeff_apply, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_range, hk, ↓reduceIte] at heq
  exact ⟨heq, heq.trans (taylor_coeff a f k)⟩

private theorem eval₂_ofId_mk (g q p : R[X]) :
    eval₂ (Algebra.ofId R (AdjoinRoot g)) (AdjoinRoot.mk g q) p =
      AdjoinRoot.mk g (p.comp q) := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ => rw [eval₂_add, add_comp, map_add, h₁, h₂]
  | monomial k r =>
      rw [eval₂_monomial, monomial_comp, map_mul, map_pow]
      rfl

/-- Forward translation homomorphism `AdjoinRoot (X ^ n) →ₐ[R] AdjoinRoot ((X - C a) ^ n)`
sending `X ↦ X - C a`. -/
def shiftForward (a : R) (n : ℕ) :
    AdjoinRoot (X ^ n : R[X]) →ₐ[R] AdjoinRoot ((X - C a) ^ n) :=
  AdjoinRoot.liftAlgHom (p := (X ^ n : R[X])) (Algebra.ofId R (AdjoinRoot ((X - C a) ^ n)))
    (AdjoinRoot.mk ((X - C a) ^ n) (X - C a)) (by
      rw [eval₂_ofId_mk, X_pow_comp, AdjoinRoot.mk_self])

/-- Backward translation homomorphism `AdjoinRoot ((X - C a) ^ n) →ₐ[R] AdjoinRoot (X ^ n)`
sending `X ↦ X + C a`. -/
def shiftBackward (a : R) (n : ℕ) :
    AdjoinRoot ((X - C a) ^ n) →ₐ[R] AdjoinRoot (X ^ n : R[X]) :=
  AdjoinRoot.liftAlgHom (p := ((X - C a) ^ n : R[X]))
    (Algebra.ofId R (AdjoinRoot (X ^ n : R[X])))
    (AdjoinRoot.mk (X ^ n : R[X]) (X + C a)) (by
      rw [eval₂_ofId_mk, pow_comp, sub_comp, X_comp, C_comp, add_sub_cancel_right,
        AdjoinRoot.mk_self])

/-- The translation `R`-algebra equivalence `AdjoinRoot (X ^ n) ≃ₐ[R] AdjoinRoot ((X - C a) ^ n)`
sending `X ↦ X - C a` and `X ↦ X + C a` in the reverse direction. -/
def shiftAdjoinRootEquiv (a : R) (n : ℕ) :
    AdjoinRoot (X ^ n : R[X]) ≃ₐ[R] AdjoinRoot ((X - C a) ^ n) :=
  AlgEquiv.ofAlgHom (shiftForward a n) (shiftBackward a n)
    (by
      apply AdjoinRoot.algHom_ext
      rw [AlgHom.comp_apply, AlgHom.id_apply, ← AdjoinRoot.mk_X]
      unfold shiftBackward shiftForward
      rw [AdjoinRoot.liftAlgHom_mk, eval₂_ofId_mk, X_comp, AdjoinRoot.liftAlgHom_mk, eval₂_ofId_mk,
        add_comp, X_comp, C_comp, sub_add_cancel])
    (by
      apply AdjoinRoot.algHom_ext
      rw [AlgHom.comp_apply, AlgHom.id_apply, ← AdjoinRoot.mk_X]
      unfold shiftForward shiftBackward
      rw [AdjoinRoot.liftAlgHom_mk, eval₂_ofId_mk, X_comp, AdjoinRoot.liftAlgHom_mk, eval₂_ofId_mk,
        sub_comp, X_comp, C_comp, add_sub_cancel_right])

@[simp]
theorem shiftAdjoinRootEquiv_mk (a : R) (n : ℕ) (p : R[X]) :
    shiftAdjoinRootEquiv a n (AdjoinRoot.mk (X ^ n : R[X]) p) =
      AdjoinRoot.mk ((X - C a) ^ n) (taylor (-a) p) := by
  change shiftForward a n (AdjoinRoot.mk (X ^ n : R[X]) p) = _
  unfold shiftForward
  rw [AdjoinRoot.liftAlgHom_mk, eval₂_ofId_mk, taylor_apply, map_neg, sub_eq_add_neg]

@[simp]
theorem shiftAdjoinRootEquiv_symm_mk (a : R) (n : ℕ) (p : R[X]) :
    (shiftAdjoinRootEquiv a n).symm (AdjoinRoot.mk ((X - C a) ^ n) p) =
      AdjoinRoot.mk (X ^ n : R[X]) (taylor a p) := by
  change shiftBackward a n (AdjoinRoot.mk ((X - C a) ^ n) p) = _
  unfold shiftBackward
  rw [AdjoinRoot.liftAlgHom_mk, eval₂_ofId_mk, taylor_apply]

/-- The nilpotent local coordinate `t = [X - C a]` in `AdjoinRoot ((X - C a) ^ n)`. -/
def shiftedGenerator (a : R) (n : ℕ) : AdjoinRoot ((X - C a) ^ n) :=
  AdjoinRoot.mk ((X - C a) ^ n) (X - C a)

@[simp]
theorem shiftAdjoinRootEquiv_root (a : R) (n : ℕ) :
    shiftAdjoinRootEquiv a n (AdjoinRoot.root (X ^ n : R[X])) = shiftedGenerator a n := by
  rw [← AdjoinRoot.mk_X, shiftAdjoinRootEquiv_mk]
  simp [shiftedGenerator, taylor_apply, sub_eq_add_neg]

@[simp]
theorem shiftAdjoinRootEquiv_root_pow (a : R) (n k : ℕ) :
    shiftAdjoinRootEquiv a n (AdjoinRoot.root (X ^ n : R[X]) ^ k) = shiftedGenerator a n ^ k := by
  rw [map_pow, shiftAdjoinRootEquiv_root]

theorem shiftedGenerator_pow_eq_zero (a : R) (n : ℕ) :
    shiftedGenerator a n ^ n = 0 := by
  unfold shiftedGenerator
  rw [← map_pow, AdjoinRoot.mk_self]

theorem shiftedGenerator_pow_eq_zero_of_le (a : R) {n k : ℕ} (hk : n ≤ k) :
    shiftedGenerator a n ^ k = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [pow_add, shiftedGenerator_pow_eq_zero, zero_mul]

/-- The `(X - C a)`-adic power basis `{1, t, …, t^(n-1)}` of `AdjoinRoot ((X - C a) ^ n)`,
valid over any commutative ring `R` (including the trivial ring). -/
def shiftedPowerBasis (a : R) (n : ℕ) :
    Module.Basis (Fin n) R (AdjoinRoot ((X - C a) ^ n)) :=
  open scoped Classical in
  if hR : Nontrivial R then
    ((AdjoinRoot.powerBasisAux' (monic_X_pow n : (X ^ n : R[X]).Monic)).map
      (shiftAdjoinRootEquiv a n).toLinearEquiv).reindex
      (finCongr (@natDegree_X_pow R _ hR n))
  else
    haveI : Subsingleton R := not_nontrivial_iff_subsingleton.mp hR
    haveI : Subsingleton (AdjoinRoot ((X - C a) ^ n)) := Module.subsingleton R _
    Module.Basis.ofRepr
      { toFun := fun _ => 0
        invFun := fun _ => 0
        map_add' := fun _ _ => Subsingleton.elim _ _
        map_smul' := fun _ _ => Subsingleton.elim _ _
        left_inv := fun _ => Subsingleton.elim _ _
        right_inv := fun _ => Subsingleton.elim _ _ }

@[simp]
theorem shiftedPowerBasis_apply (a : R) (n : ℕ) (k : Fin n) :
    shiftedPowerBasis a n k = shiftedGenerator a n ^ (k : ℕ) := by
  classical
  unfold shiftedPowerBasis
  split_ifs with hR
  · have : Nontrivial R := hR
    simp only [Module.Basis.reindex_apply, Module.Basis.map_apply, AlgEquiv.toLinearEquiv_apply]
    have hpow : AdjoinRoot.powerBasisAux' (monic_X_pow n : (X ^ n : R[X]).Monic)
        ((finCongr (natDegree_X_pow n)).symm k) =
        AdjoinRoot.root (X ^ n : R[X]) ^ (k : ℕ) := by
      have h := (AdjoinRoot.powerBasis' (monic_X_pow n : (X ^ n : R[X]).Monic)).basis_eq_pow
        ((finCongr (natDegree_X_pow n)).symm k)
      exact h
    rw [hpow, shiftAdjoinRootEquiv_root_pow]
  · have : Subsingleton R := not_nontrivial_iff_subsingleton.mp hR
    have : Subsingleton (AdjoinRoot ((X - C a) ^ n)) := Module.subsingleton R _
    exact Subsingleton.elim _ _

/-! #### Local residue functionals and local Frobenius pairings -/

/-- The local residue linear functional on `AdjoinRoot ((X - C a) ^ n)`: the coefficient of
`(X - C a) ^ (n - 1)` in the unique `(X - C a)`-adic representative, coinciding with
`AdjoinRoot.lastCoeff`. -/
def localResidue (a : R) (n : ℕ) : AdjoinRoot ((X - C a) ^ n) →ₗ[R] R :=
  AdjoinRoot.lastCoeff (monic_centerFactor a n)

@[simp]
theorem localResidue_mk (a : R) (n : ℕ) (f : R[X]) :
    localResidue a n (AdjoinRoot.mk ((X - C a) ^ n) f) =
      (f %ₘ (X - C a) ^ n).coeff (((X - C a) ^ n).natDegree - 1) :=
  AdjoinRoot.lastCoeff_mk (monic_centerFactor a n) f

theorem localResidue_mk_eq_taylor_coeff (a : R) {n : ℕ} (hn : 0 < n) (f : R[X]) :
    localResidue a n (AdjoinRoot.mk ((X - C a) ^ n) f) = (taylor a f).coeff (n - 1) := by
  nontriviality R
  rw [localResidue_mk, natDegree_centerFactor, modByMonic_centerFactor_eq_dAdicTrunc,
    coeff_dAdicTrunc_sub_one a hn f]

theorem localResidue_mk_eq_hasseDeriv_eval (a : R) {n : ℕ} (hn : 0 < n) (f : R[X]) :
    localResidue a n (AdjoinRoot.mk ((X - C a) ^ n) f) = (hasseDeriv (n - 1) f).eval a := by
  rw [localResidue_mk_eq_taylor_coeff a hn f, taylor_coeff]

theorem localResidue_one_mk (a : R) (f : R[X]) :
    localResidue a 1 (AdjoinRoot.mk ((X - C a) ^ 1) f) = f.eval a := by
  rw [localResidue_mk_eq_taylor_coeff a Nat.one_pos f, Nat.sub_self, taylor_coeff_zero]

theorem localResidue_two_mk (a : R) (f : R[X]) :
    localResidue a 2 (AdjoinRoot.mk ((X - C a) ^ 2) f) = f.derivative.eval a := by
  rw [localResidue_mk_eq_taylor_coeff a (by decide : 0 < 2) f]
  exact taylor_coeff_one a f

theorem localResidue_comp_shift (a : R) (n : ℕ) (x : AdjoinRoot (X ^ n : R[X])) :
    localResidue a n (shiftAdjoinRootEquiv a n x) =
      AdjoinRoot.lastCoeff (monic_X_pow n) x := by
  nontriviality R
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hsub : Subsingleton (AdjoinRoot (X ^ 0 : R[X])) := by
      refine subsingleton_of_forall_eq 0 fun z => ?_
      obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective z
      have h1 : p = p * X ^ 0 := by simp
      rw [h1, map_mul, AdjoinRoot.mk_self, mul_zero]
    rw [Subsingleton.elim x 0, map_zero, map_zero, map_zero]
  · obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
    rw [shiftAdjoinRootEquiv_mk, localResidue_mk_eq_taylor_coeff a hn, taylor_taylor,
      add_neg_cancel, taylor_zero, AdjoinRoot.lastCoeff_X_pow_mk hn]

@[simp]
theorem localResidue_shiftedGenerator_pow (a : R) (n k : ℕ) :
    localResidue a n (shiftedGenerator a n ^ k) = if k + 1 = n then 1 else 0 := by
  rw [← shiftAdjoinRootEquiv_root_pow, localResidue_comp_shift,
    AdjoinRoot.lastCoeff_X_pow_root_pow]

/-- The local residue bilinear pairing `(x, y) ↦ localResidue a n (x * y)`. -/
def localResiduePairing (a : R) (n : ℕ) :
    LinearMap.BilinForm R (AdjoinRoot ((X - C a) ^ n)) :=
  (LinearMap.mul R (AdjoinRoot ((X - C a) ^ n : R[X]))).compr₂ (localResidue a n)

theorem localResiduePairing_apply (a : R) (n : ℕ) (x y : AdjoinRoot ((X - C a) ^ n)) :
    localResiduePairing a n x y = localResidue a n (x * y) := by
  simp [localResiduePairing]

theorem localResiduePairing_isSymm (a : R) (n : ℕ) : (localResiduePairing a n).IsSymm :=
  ⟨fun x y => by simp only [localResiduePairing_apply, mul_comm x y]⟩

theorem localResiduePairing_isPerfPair (a : R) (n : ℕ) : (localResiduePairing a n).IsPerfPair :=
  AdjoinRoot.isPerfPair_lastCoeff (monic_centerFactor a n)

theorem localResiduePairing_nondegenerate (a : R) (n : ℕ) :
    (localResiduePairing a n).Nondegenerate :=
  (localResiduePairing_isPerfPair a n).nondegenerate

theorem isSymmetricFrobeniusFunctional_localResidue (a : R) (n : ℕ) :
    (localResidue a n).IsSymmetricFrobeniusFunctional :=
  AdjoinRoot.isSymmetricFrobeniusFunctional_lastCoeff (monic_centerFactor a n)

/-- The unweighted local residue functional at center `i`. -/
abbrev localResidueAtCenter {ι : Type*} (c : ι → R) (m : ι → ℕ) (i : ι) :
    AdjoinRoot ((X - C (c i)) ^ (m i)) →ₗ[R] R :=
  localResidue (c i) (m i)

/-- The `q_i⁻¹`-weighted local residue functional at center `i`:
`x ↦ localResidue (c i) (m i) ([q_i]⁻¹ * x)`. -/
def weightedLocalResidue {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (m : ι → ℕ) (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j)) (i : ι) :
    AdjoinRoot ((X - C (c i)) ^ (m i)) →ₗ[R] R :=
  (localResidue (c i) (m i)).comp (LinearMap.mulLeft R (complementUnitInv c m hc i))

@[simp]
theorem weightedLocalResidue_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (m : ι → ℕ) (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j)) (i : ι)
    (x : AdjoinRoot ((X - C (c i)) ^ (m i))) :
    weightedLocalResidue c m hc i x =
      localResidue (c i) (m i) (complementUnitInv c m hc i * x) :=
  rfl

theorem weightedLocalResidue_mk {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (m : ι → ℕ) (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j)) (i : ι) (F : R[X]) :
    weightedLocalResidue c m hc i (AdjoinRoot.mk ((X - C (c i)) ^ (m i)) F) =
      localResidue (c i) (m i)
        (AdjoinRoot.mk ((X - C (c i)) ^ (m i)) (complementInvPoly c m hc i * F)) := by
  rw [weightedLocalResidue_apply, (AdjoinRoot.mk _).map_mul, mk_complementInvPoly]

/-- The `q_i⁻¹`-weighted local Frobenius pairing `(x, y) ↦ weightedLocalResidue i (x * y)`. -/
def weightedLocalPairing {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (m : ι → ℕ) (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j)) (i : ι) :
    LinearMap.BilinForm R (AdjoinRoot ((X - C (c i)) ^ (m i))) :=
  (LinearMap.mul R (AdjoinRoot ((X - C (c i)) ^ (m i) : R[X]))).compr₂
    (weightedLocalResidue c m hc i)

@[simp]
theorem weightedLocalPairing_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (m : ι → ℕ) (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j)) (i : ι)
    (x y : AdjoinRoot ((X - C (c i)) ^ (m i))) :
    weightedLocalPairing c m hc i x y = weightedLocalResidue c m hc i (x * y) := by
  simp [weightedLocalPairing]

theorem weightedLocalPairing_isSymm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (m : ι → ℕ) (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j)) (i : ι) :
    (weightedLocalPairing c m hc i).IsSymm :=
  ⟨fun x y => by simp only [weightedLocalPairing_apply, mul_comm x y]⟩

theorem weightedLocalPairing_isPerfPair {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (m : ι → ℕ) (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j)) (i : ι) :
    (weightedLocalPairing c m hc i).IsPerfPair := by
  have hmul_bij : Function.Bijective
      (LinearMap.mulLeft R (complementUnitInv c m hc i)) := by
    refine Function.bijective_iff_has_inverse.mpr
      ⟨LinearMap.mulLeft R (AdjoinRoot.mk ((X - C (c i)) ^ (m i)) (complementPoly c m i)),
        fun x => ?_, fun x => ?_⟩
    · simp [← mul_assoc]
    · simp [← mul_assoc]
  have hcomp : (weightedLocalPairing c m hc i : _ → _) =
      (localResiduePairing (c i) (m i) : _ → _) ∘
        (LinearMap.mulLeft R (complementUnitInv c m hc i)) := by
    funext x
    ext y
    simp only [Function.comp_apply, LinearMap.mulLeft_apply, weightedLocalPairing_apply,
      weightedLocalResidue_apply, localResiduePairing_apply, mul_assoc]
  have hbij : Function.Bijective (weightedLocalPairing c m hc i) := by
    rw [hcomp]
    exact (localResiduePairing_isPerfPair (c i) (m i)).bijective_left.comp hmul_bij
  have hflip : LinearMap.flip (weightedLocalPairing c m hc i) = weightedLocalPairing c m hc i := by
    ext x y
    exact (weightedLocalPairing_isSymm c m hc i).eq y x
  exact ⟨hbij, by rw [hflip]; exact hbij⟩

theorem weightedLocalPairing_nondegenerate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (m : ι → ℕ) (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j)) (i : ι) :
    (weightedLocalPairing c m hc i).Nondegenerate :=
  (weightedLocalPairing_isPerfPair c m hc i).nondegenerate

theorem isSymmetricFrobeniusFunctional_weightedLocalResidue {ι : Type*} [Fintype ι]
    [DecidableEq ι] (c : ι → R) (m : ι → ℕ) (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j)) (i : ι) :
    (weightedLocalResidue c m hc i).IsSymmetricFrobeniusFunctional :=
  ⟨LinearMap.isFrobeniusFunctional_iff.mpr
      ⟨fun a ha => (weightedLocalPairing_nondegenerate c m hc i).1 a ha,
        fun b hb => (weightedLocalPairing_nondegenerate c m hc i).2 b hb⟩,
    fun a b => by rw [mul_comm]⟩

/-! ### Section 4: Main CRT splitting theorems (Paper F Lem. 4.3, Paper X §5.1) -/

/-- **Main total-residue CRT splitting theorem** (on `AdjoinRoot (nodalPoly c m)`):
the global top-coefficient residue `AdjoinRoot.lastCoeff (monic_nodalPoly c m)` splits
exactly as the sum over all centers `i : ι` of the `q_i⁻¹`-weighted local residues. -/
theorem lastCoeff_nodalPoly_eq_sum_weightedLocalResidue {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (m : ι → ℕ) (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j))
    (x : AdjoinRoot (nodalPoly c m)) :
    AdjoinRoot.lastCoeff (monic_nodalPoly c m) x =
      ∑ i : ι, weightedLocalResidue c m hc i (crtProj c m hc i x) := by
  nontriviality R
  obtain ⟨F, rfl⟩ := AdjoinRoot.mk_surjective x
  rw [AdjoinRoot.lastCoeff_mk, modByMonic_nodalPoly_eq_sum c m hc F]
  unfold crtInterpPoly
  rw [← lcoeff_apply, map_sum]
  simp only [lcoeff_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [crtProj_mk, weightedLocalResidue_mk, localResidue_mk]
  set r := (complementInvPoly c m hc i * F) %ₘ (X - C (c i)) ^ (m i)
  rcases Nat.eq_zero_or_pos (m i) with hmi0 | hmipos
  · have hP1 : (X - C (c i)) ^ (m i) = 1 := by rw [hmi0, pow_zero]
    have hr0 : r = 0 := by simp [r, hP1]
    simp [hr0]
  · have hN : (nodalPoly c m).natDegree = ∑ j : ι, m j := natDegree_nodalPoly c m
    have hq : (complementPoly c m i).natDegree = ∑ j ∈ Finset.univ.erase i, m j :=
      natDegree_complementPoly c m i
    have hsplit : m i + ∑ j ∈ Finset.univ.erase i, m j = ∑ j : ι, m j :=
      Finset.add_sum_erase Finset.univ m (Finset.mem_univ i)
    have hpi : ((X - C (c i)) ^ (m i)).natDegree = m i := natDegree_centerFactor (c i) (m i)
    have hPne : (X - C (c i)) ^ (m i) ≠ 1 := fun h => by
      have h0 : ((X - C (c i)) ^ (m i)).natDegree = 0 := by rw [h, natDegree_one]
      omega
    have hr_le : r.natDegree ≤ m i - 1 := by
      have hlt : r.natDegree < ((X - C (c i)) ^ (m i)).natDegree :=
        natDegree_modByMonic_lt (complementInvPoly c m hc i * F)
          (monic_centerFactor (c i) (m i)) hPne
      omega
    have hidx : (nodalPoly c m).natDegree - 1 =
        (complementPoly c m i).natDegree + (m i - 1) := by omega
    rw [hidx, coeff_mul_add_eq_of_natDegree_le le_rfl hr_le,
      (monic_complementPoly c m i).coeff_natDegree, one_mul, hpi]

/-- **Main total-residue CRT splitting theorem** (compatible with `ExoticS4.totalResidue`):
for every polynomial `F : R[X]`, `totalResidue (nodalPoly c m) 1 F` splits as the sum over `i`
of the weighted local residues at each center `c i`. -/
theorem totalResidue_eq_sum_localResidue {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (m : ι → ℕ) (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j)) (F : R[X]) :
    ExoticS4.totalResidue (nodalPoly c m) 1 F =
      ∑ i : ι, weightedLocalResidue c m hc i (AdjoinRoot.mk ((X - C (c i)) ^ (m i)) F) := by
  have h1 : ExoticS4.totalResidue (nodalPoly c m) 1 F =
      AdjoinRoot.lastCoeff (monic_nodalPoly c m) (AdjoinRoot.mk (nodalPoly c m) F) := by
    simp [ExoticS4.totalResidue, AdjoinRoot.lastCoeff_mk]
  rw [h1, lastCoeff_nodalPoly_eq_sum_weightedLocalResidue c m hc]
  simp only [crtProj_mk]

/-- Uniform-multiplicity version matching `ExoticS4.totalResidue D a F` for
`D = ∏ i, (X - C (c i))`. -/
theorem totalResidue_pow_eq_sum_localResidue {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j)) (a : ℕ) (F : R[X]) :
    ExoticS4.totalResidue (nodalPoly c (fun _ => 1)) a F =
      ∑ i : ι, weightedLocalResidue c (fun _ => a) hc i
        (AdjoinRoot.mk ((X - C (c i)) ^ a) F) := by
  have hpow : (nodalPoly c (fun _ => 1)) ^ a = nodalPoly c (fun _ => a) :=
    (nodalPoly_const_pow c a).symm
  have hdeg : a * (nodalPoly c (fun _ => 1)).natDegree = (nodalPoly c (fun _ => a)).natDegree := by
    rw [← (monic_nodalPoly c (fun _ => 1)).natDegree_pow a, hpow]
  have htot : ExoticS4.totalResidue (nodalPoly c (fun _ => 1)) a F =
      ExoticS4.totalResidue (nodalPoly c (fun _ => a)) 1 F := by
    unfold ExoticS4.totalResidue
    rw [hpow, pow_one, one_mul, hdeg]
  rw [htot, totalResidue_eq_sum_localResidue]

/-! #### Special case `m_i = 1`: Lagrange and Euler–Jacobi formulas -/

theorem derivative_simpleNodalPoly_eval {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (i : ι) :
    (nodalPoly c (fun _ => 1)).derivative.eval (c i) =
      (complementPoly c (fun _ => 1) i).eval (c i) := by
  rw [nodalPoly_eq_centerFactor_mul_complementPoly c (fun _ => 1) i, pow_one,
    derivative_mul, eval_add, eval_mul, eval_mul, derivative_sub, derivative_X, derivative_C,
    sub_zero, eval_one, one_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero]

theorem isUnit_derivative_simpleNodalPoly_eval {ι : Type*} [Fintype ι]
    (c : ι → R) (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j)) (i : ι) :
    IsUnit ((nodalPoly c (fun _ => 1)).derivative.eval (c i)) := by
  classical
  rw [derivative_simpleNodalPoly_eval]
  exact isUnit_eval_complementPoly c (fun _ => 1) hc i

theorem weightedLocalResidue_simple_mk {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j)) (i : ι) (F : R[X]) :
    weightedLocalResidue c (fun _ => 1) hc i (AdjoinRoot.mk ((X - C (c i)) ^ 1) F) =
      (↑(isUnit_derivative_simpleNodalPoly_eval c hc i).unit⁻¹ : R) * F.eval (c i) := by
  set u := (isUnit_derivative_simpleNodalPoly_eval c hc i).unit
  have hu : (u : R) = (complementPoly c (fun _ => 1) i).eval (c i) := by
    rw [← derivative_simpleNodalPoly_eval c i]
    exact (isUnit_derivative_simpleNodalPoly_eval c hc i).unit_spec
  have hinv : complementUnitInv c (fun _ => 1) hc i =
      AdjoinRoot.mk ((X - C (c i)) ^ 1) (C (↑u⁻¹ : R)) := by
    have hmul : AdjoinRoot.mk ((X - C (c i)) ^ 1) (complementPoly c (fun _ => 1) i) *
        AdjoinRoot.mk ((X - C (c i)) ^ 1) (C (↑u⁻¹ : R)) = 1 := by
      have hqmod : AdjoinRoot.mk ((X - C (c i)) ^ 1) (complementPoly c (fun _ => 1) i) =
          AdjoinRoot.mk ((X - C (c i)) ^ 1) (C (u : R)) := by
        rw [← AdjoinRoot.mk_modByMonic, modByMonic_centerFactor_eq_dAdicTrunc]
        simp [dAdicTrunc, taylor_coeff_zero, hu]
      rw [hqmod, ← map_mul, ← map_mul, Units.mul_inv, map_one, map_one]
    calc complementUnitInv c (fun _ => 1) hc i
        = complementUnitInv c (fun _ => 1) hc i * 1 := (mul_one _).symm
      _ = complementUnitInv c (fun _ => 1) hc i *
            (AdjoinRoot.mk ((X - C (c i)) ^ 1) (complementPoly c (fun _ => 1) i) *
              AdjoinRoot.mk ((X - C (c i)) ^ 1) (C (↑u⁻¹ : R))) := by rw [hmul]
      _ = AdjoinRoot.mk ((X - C (c i)) ^ 1) (C (↑u⁻¹ : R)) := by
            rw [← mul_assoc, complementUnitInv_mul_mk_complementPoly, one_mul]
  rw [weightedLocalResidue_apply, hinv, ← map_mul, localResidue_one_mk, eval_mul, eval_C]

/-- **Lagrange / Euler–Jacobi residue formula** for simple roots `P(X) = ∏ i, (X - c_i)`:
`totalResidue P 1 F = ∑ i, P'(c_i)⁻¹ * F(c_i)`. -/
theorem totalResidue_simple_eq_sum_eval {ι : Type*} [Fintype ι]
    (c : ι → R) (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j)) (F : R[X]) :
    ExoticS4.totalResidue (nodalPoly c (fun _ => 1)) 1 F =
      ∑ i : ι, (↑(isUnit_derivative_simpleNodalPoly_eval c hc i).unit⁻¹ : R) * F.eval (c i) := by
  classical
  rw [totalResidue_eq_sum_localResidue c (fun _ => 1) hc F]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact weightedLocalResidue_simple_mk c hc i F

/-- **Euler–Jacobi vanishing theorem**: if `F.degree < Fintype.card ι - 1`, then
`∑ i, P'(c_i)⁻¹ * F(c_i) = 0`. -/
theorem eulerJacobi_vanishing {ι : Type*} [Fintype ι]
    (c : ι → R) (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j)) (F : R[X])
    (hdeg : F.degree < ((Fintype.card ι - 1 : ℕ) : WithBot ℕ)) :
    ∑ i : ι, (↑(isUnit_derivative_simpleNodalPoly_eval c hc i).unit⁻¹ : R) * F.eval (c i) = 0 := by
  nontriviality R
  rw [← totalResidue_simple_eq_sum_eval c hc F]
  unfold ExoticS4.totalResidue
  rw [pow_one, one_mul]
  have hPdeg : (nodalPoly c (fun _ => 1)).natDegree = Fintype.card ι := by
    rw [natDegree_nodalPoly]
    simp
  have hFlt : F.degree < (nodalPoly c (fun _ => 1)).degree := by
    rw [degree_eq_natDegree (monic_nodalPoly c (fun _ => 1)).ne_zero, hPdeg]
    exact hdeg.trans_le (by exact_mod_cast Nat.sub_le _ 1)
  rw [(modByMonic_eq_self_iff (monic_nodalPoly c (fun _ => 1))).mpr hFlt, hPdeg]
  exact coeff_eq_zero_of_degree_lt hdeg

/-- **Euler–Jacobi top power identity**: for nonempty `ι`,
`∑ i, P'(c_i)⁻¹ * c_i ^ (|ι| - 1) = 1`. -/
theorem eulerJacobi_top {ι : Type*} [Fintype ι] [Nonempty ι]
    (c : ι → R) (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j)) :
    ∑ i : ι, (↑(isUnit_derivative_simpleNodalPoly_eval c hc i).unit⁻¹ : R) *
      (c i) ^ (Fintype.card ι - 1) = 1 := by
  nontriviality R
  have heval : ∀ i : ι, (X ^ (Fintype.card ι - 1) : R[X]).eval (c i) =
      (c i) ^ (Fintype.card ι - 1) := fun i => by simp
  simp_rw [← heval]
  rw [← totalResidue_simple_eq_sum_eval c hc (X ^ (Fintype.card ι - 1))]
  unfold ExoticS4.totalResidue
  rw [pow_one, one_mul]
  have hPdeg : (nodalPoly c (fun _ => 1)).natDegree = Fintype.card ι := by
    rw [natDegree_nodalPoly]; simp
  have hpos : 0 < Fintype.card ι := Fintype.card_pos
  have hlt : (X ^ (Fintype.card ι - 1) : R[X]).degree < (nodalPoly c (fun _ => 1)).degree := by
    rw [degree_X_pow, degree_eq_natDegree (monic_nodalPoly c (fun _ => 1)).ne_zero, hPdeg]
    exact_mod_cast Nat.sub_lt hpos Nat.one_pos
  rw [(modByMonic_eq_self_iff (monic_nodalPoly c (fun _ => 1))).mpr hlt, hPdeg, coeff_X_pow_self]

/-! #### Special case `m_i = 2`: double-root / nodal derivative formula -/

/-- Explicit quotient-rule formula for the weighted local residue at a double root `m i = 2`
(valid regardless of the multiplicities `m j` at other centers `j ≠ i`):
`res_{c_i}(F / q_i) = (F'(c_i) * q_i(c_i) - F(c_i) * q_i'(c_i)) * q_i(c_i)⁻²`. -/
theorem weightedLocalResidue_double_at_center {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (m : ι → ℕ) (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j))
    (i : ι) (hmi : m i = 2) (F : R[X]) :
    weightedLocalResidue c m hc i (AdjoinRoot.mk ((X - C (c i)) ^ (m i)) F) =
      (F.derivative.eval (c i) * (complementPoly c m i).eval (c i) -
        F.eval (c i) * (complementPoly c m i).derivative.eval (c i)) *
        (↑(isUnit_eval_complementPoly c m hc i).unit⁻¹ : R) ^ 2 := by
  set q := complementPoly c m i
  set u := (isUnit_eval_complementPoly c m hc i).unit
  have hu : (u : R) = q.eval (c i) := (isUnit_eval_complementPoly c m hc i).unit_spec
  set w : R[X] := C (↑u⁻¹ : R) - C (q.derivative.eval (c i) * (↑u⁻¹ : R) ^ 2) * (X - C (c i))
  have hqw : AdjoinRoot.mk ((X - C (c i)) ^ 2) (q * w) = 1 := by
    have hq_trunc : AdjoinRoot.mk ((X - C (c i)) ^ 2) q =
        AdjoinRoot.mk ((X - C (c i)) ^ 2)
          (C (q.eval (c i)) + C (q.derivative.eval (c i)) * (X - C (c i))) := by
      rw [← AdjoinRoot.mk_modByMonic, modByMonic_centerFactor_eq_dAdicTrunc]
      simp [dAdicTrunc, Finset.sum_range_succ, taylor_coeff_zero, taylor_coeff_one]
    rw [map_mul, hq_trunc, ← map_mul]
    have hmul_poly : (C (q.eval (c i)) + C (q.derivative.eval (c i)) * (X - C (c i))) * w =
        1 - C (q.derivative.eval (c i) ^ 2 * (↑u⁻¹ : R) ^ 2) * (X - C (c i)) ^ 2 := by
      have hu1 : q.eval (c i) * (↑u⁻¹ : R) = 1 := by rw [← hu]; exact u.mul_inv
      have hu2 : q.eval (c i) * (q.derivative.eval (c i) * (↑u⁻¹ : R) ^ 2) =
          q.derivative.eval (c i) * (↑u⁻¹ : R) := by
        calc q.eval (c i) * (q.derivative.eval (c i) * (↑u⁻¹ : R) ^ 2)
            = (q.eval (c i) * (↑u⁻¹ : R)) * (q.derivative.eval (c i) * (↑u⁻¹ : R)) := by ring
          _ = q.derivative.eval (c i) * (↑u⁻¹ : R) := by rw [hu1, one_mul]
      dsimp only [w]
      have hC1 : C (q.eval (c i)) * C (↑u⁻¹ : R) = 1 := by rw [← map_mul, hu1, map_one]
      have hC2 : C (q.eval (c i)) * C (q.derivative.eval (c i) * (↑u⁻¹ : R) ^ 2) =
          C (q.derivative.eval (c i)) * C (↑u⁻¹ : R) := by
        rw [← map_mul, ← map_mul, hu2]
      have hC3 : C (q.derivative.eval (c i)) * C (q.derivative.eval (c i) * (↑u⁻¹ : R) ^ 2) =
          C (q.derivative.eval (c i) ^ 2 * (↑u⁻¹ : R) ^ 2) := by
        rw [← map_mul]; congr 1; ring
      linear_combination hC1 - hC2 * (X - C (c i)) - hC3 * (X - C (c i)) ^ 2
    rw [hmul_poly, map_sub, map_one, map_mul, AdjoinRoot.mk_self, mul_zero, sub_zero]
  have hinv_eq : ∀ (x : AdjoinRoot ((X - C (c i)) ^ 2)),
      AdjoinRoot.mk ((X - C (c i)) ^ 2) q * x = 1 →
      x = AdjoinRoot.mk ((X - C (c i)) ^ 2) w := by
    intro x hx
    calc x = x * 1 := (mul_one x).symm
      _ = x * (AdjoinRoot.mk ((X - C (c i)) ^ 2) q * AdjoinRoot.mk ((X - C (c i)) ^ 2) w) := by
          rw [← map_mul, hqw]
      _ = (AdjoinRoot.mk ((X - C (c i)) ^ 2) q * x) * AdjoinRoot.mk ((X - C (c i)) ^ 2) w := by
          ring
      _ = AdjoinRoot.mk ((X - C (c i)) ^ 2) w := by rw [hx, one_mul]
  have hval : localResidue (c i) 2 (AdjoinRoot.mk ((X - C (c i)) ^ 2) w *
      AdjoinRoot.mk ((X - C (c i)) ^ 2) F) =
      (F.derivative.eval (c i) * q.eval (c i) - F.eval (c i) * q.derivative.eval (c i)) *
        (↑u⁻¹ : R) ^ 2 := by
    rw [← map_mul, localResidue_two_mk, derivative_mul, eval_add, eval_mul, eval_mul]
    have hw_eval : w.eval (c i) = (↑u⁻¹ : R) := by
      simp [w]
    have hw_deriv : w.derivative.eval (c i) = -(q.derivative.eval (c i) * (↑u⁻¹ : R) ^ 2) := by
      simp [w, derivative_sub, derivative_mul, derivative_C, derivative_X]
    rw [hw_eval, hw_deriv]
    have hu1 : q.eval (c i) * (↑u⁻¹ : R) = 1 := by rw [← hu]; exact u.mul_inv
    calc -(q.derivative.eval (c i) * (↑u⁻¹ : R) ^ 2) * F.eval (c i) +
          (↑u⁻¹ : R) * F.derivative.eval (c i)
        = -(q.derivative.eval (c i) * (↑u⁻¹ : R) ^ 2) * F.eval (c i) +
            (q.eval (c i) * (↑u⁻¹ : R)) * ((↑u⁻¹ : R) * F.derivative.eval (c i)) := by
          rw [hu1, one_mul]
      _ = (F.derivative.eval (c i) * q.eval (c i) - F.eval (c i) * q.derivative.eval (c i)) *
            (↑u⁻¹ : R) ^ 2 := by ring
  have hmain : ∀ (n : ℕ) (hn : n = 2) (inv : AdjoinRoot ((X - C (c i)) ^ n)),
      AdjoinRoot.mk ((X - C (c i)) ^ n) q * inv = 1 →
      localResidue (c i) n (inv * AdjoinRoot.mk ((X - C (c i)) ^ n) F) =
        (F.derivative.eval (c i) * q.eval (c i) - F.eval (c i) * q.derivative.eval (c i)) *
          (↑u⁻¹ : R) ^ 2 := by
    rintro _ rfl inv hinv
    rw [hinv_eq inv hinv, hval]
  exact hmain (m i) hmi (complementUnitInv c m hc i)
    (mk_complementPoly_mul_complementUnitInv c m hc i)

/-- **Double-root / nodal total residue splitting** (Paper F Lem. 4.3, Paper X §5.1):
for `D(X) = ∏ i, (X - c_i)` and `P(X) = D(X)^2`, `totalResidue D 2 F` splits as the sum over `i`
of `(F'(c_i) q_i(c_i) - F(c_i) q_i'(c_i)) * q_i(c_i)⁻²` where `q_i = ∏_{j ≠ i} (X - c_j)^2`. -/
theorem totalResidue_double_eq_sum_deriv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j)) (F : R[X]) :
    ExoticS4.totalResidue (nodalPoly c (fun _ => 1)) 2 F =
      ∑ i : ι,
        (F.derivative.eval (c i) * (complementPoly c (fun _ => 2) i).eval (c i) -
          F.eval (c i) * (complementPoly c (fun _ => 2) i).derivative.eval (c i)) *
          (↑(isUnit_eval_complementPoly c (fun _ => 2) hc i).unit⁻¹ : R) ^ 2 := by
  rw [totalResidue_pow_eq_sum_localResidue c hc 2 F]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact weightedLocalResidue_double_at_center c (fun _ => 2) hc i rfl F

/-! #### Orthogonal splitting of the Frobenius residue pairing -/

/-- The global residue pairing on `AdjoinRoot (nodalPoly c m)`:
`(x, y) ↦ AdjoinRoot.lastCoeff (monic_nodalPoly c m) (x * y)`. -/
def nodalResiduePairing {ι : Type*} [Fintype ι] (c : ι → R) (m : ι → ℕ) :
    LinearMap.BilinForm R (AdjoinRoot (nodalPoly c m)) :=
  (LinearMap.mul R (AdjoinRoot (nodalPoly c m))).compr₂ (AdjoinRoot.lastCoeff (monic_nodalPoly c m))

@[simp]
theorem nodalResiduePairing_apply {ι : Type*} [Fintype ι] (c : ι → R) (m : ι → ℕ)
    (x y : AdjoinRoot (nodalPoly c m)) :
    nodalResiduePairing c m x y = AdjoinRoot.lastCoeff (monic_nodalPoly c m) (x * y) :=
  rfl

theorem nodalResiduePairing_mk {ι : Type*} [Fintype ι] (c : ι → R) (m : ι → ℕ) (F G : R[X]) :
    nodalResiduePairing c m (AdjoinRoot.mk (nodalPoly c m) F) (AdjoinRoot.mk (nodalPoly c m) G) =
      ExoticS4.totalResidue (nodalPoly c m) 1 (F * G) := by
  rw [nodalResiduePairing_apply, ← map_mul, AdjoinRoot.lastCoeff_mk]
  simp [ExoticS4.totalResidue]

theorem nodalResiduePairing_isSymm {ι : Type*} [Fintype ι] (c : ι → R) (m : ι → ℕ) :
    (nodalResiduePairing c m).IsSymm :=
  ⟨fun x y => by simp only [nodalResiduePairing_apply, mul_comm x y]⟩

theorem nodalResiduePairing_isPerfPair {ι : Type*} [Fintype ι] (c : ι → R) (m : ι → ℕ) :
    (nodalResiduePairing c m).IsPerfPair :=
  AdjoinRoot.isPerfPair_lastCoeff (monic_nodalPoly c m)

/-- **Orthogonal CRT splitting of the residue pairing**: under `crtEquivAdjoinRoot`, the global
residue pairing splits orthogonally as the sum of the weighted local Frobenius pairings. -/
theorem residuePairing_crt_orthogonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (m : ι → ℕ) (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j))
    (x y : AdjoinRoot (nodalPoly c m)) :
    nodalResiduePairing c m x y =
      ∑ i : ι, weightedLocalPairing c m hc i (crtProj c m hc i x) (crtProj c m hc i y) := by
  rw [nodalResiduePairing_apply, lastCoeff_nodalPoly_eq_sum_weightedLocalResidue c m hc]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, weightedLocalPairing_apply]

/-- Compatibility of `residuePairing_crt_orthogonal` with `ExoticS4.residuePairing` on
polynomial classes. -/
theorem residuePairing_crt_orthogonal_mk {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (m : ι → ℕ) (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j)) (F G : R[X]) :
    ExoticS4.residuePairing (nodalPoly c m) (monic_nodalPoly c m) 1
      (AdjoinRoot.mk ((nodalPoly c m) ^ 1) F) (AdjoinRoot.mk ((nodalPoly c m) ^ 1) G) =
      ∑ i : ι, weightedLocalPairing c m hc i
        (AdjoinRoot.mk ((X - C (c i)) ^ (m i)) F)
        (AdjoinRoot.mk ((X - C (c i)) ^ (m i)) G) := by
  rw [ExoticS4.residuePairing_mk, ← nodalResiduePairing_mk,
    residuePairing_crt_orthogonal c m hc]
  simp only [crtProj_mk]

/-- Elements supported at distinct centers are orthogonal for the global residue pairing. -/
theorem residuePairing_centerIdempotent_mul_ne {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (m : ι → ℕ) (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j))
    {i j : ι} (hij : i ≠ j) (x y : AdjoinRoot (nodalPoly c m)) :
    nodalResiduePairing c m (centerIdempotent c m hc i * x)
      (centerIdempotent c m hc j * y) = 0 := by
  rw [nodalResiduePairing_apply]
  have h0 : centerIdempotent c m hc i * x * (centerIdempotent c m hc j * y) = 0 := by
    calc centerIdempotent c m hc i * x * (centerIdempotent c m hc j * y)
        = (centerIdempotent c m hc i * centerIdempotent c m hc j) * (x * y) := by ring
      _ = 0 := by rw [centerIdempotent_mul_ne c m hc hij, zero_mul]
  rw [h0, map_zero]

theorem residuePairing_centerIdempotent_ne {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (m : ι → ℕ) (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j))
    {i j : ι} (hij : i ≠ j) :
    nodalResiduePairing c m (centerIdempotent c m hc i) (centerIdempotent c m hc j) = 0 := by
  simpa using residuePairing_centerIdempotent_mul_ne c m hc hij 1 1

/-- Pairing against a component localized by `centerIdempotent i` recovers the `i`-th weighted
local pairing. -/
theorem residuePairing_centerIdempotent_mul_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (m : ι → ℕ) (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j))
    (i : ι) (x y : AdjoinRoot (nodalPoly c m)) :
    nodalResiduePairing c m (centerIdempotent c m hc i * x) y =
      weightedLocalPairing c m hc i (crtProj c m hc i x) (crtProj c m hc i y) := by
  rw [residuePairing_crt_orthogonal c m hc, Finset.sum_eq_single i]
  · rw [map_mul, crtProj_centerIdempotent_same, one_mul]
  · intro j _ hji
    rw [map_mul, crtProj_centerIdempotent_ne c m hc hji, zero_mul, map_zero, LinearMap.zero_apply]
  · intro hi; exact absurd (Finset.mem_univ i) hi

theorem residuePairing_crtIncl_same {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (m : ι → ℕ) (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j))
    (i : ι) (a b : AdjoinRoot ((X - C (c i)) ^ (m i))) :
    nodalResiduePairing c m (crtIncl c m hc i a) (crtIncl c m hc i b) =
      weightedLocalPairing c m hc i a b := by
  rw [residuePairing_crt_orthogonal c m hc, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

theorem residuePairing_crtIncl_ne {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (m : ι → ℕ) (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j))
    {i j : ι} (hij : i ≠ j)
    (a : AdjoinRoot ((X - C (c i)) ^ (m i))) (b : AdjoinRoot ((X - C (c j)) ^ (m j))) :
    nodalResiduePairing c m (crtIncl c m hc i a) (crtIncl c m hc j b) = 0 := by
  rw [nodalResiduePairing_apply, crtIncl_mul_ne c m hc hij, map_zero]

/-! #### Dual bases, Casimir element, handle element, and Frobenius comultiplication -/

/-- Multiplication by the unit `[q_i]` as an `R`-linear equivalence on
`AdjoinRoot ((X - C (c i)) ^ (m i))`. -/
def mulComplementEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (m : ι → ℕ) (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j)) (i : ι) :
    AdjoinRoot ((X - C (c i)) ^ (m i)) ≃ₗ[R] AdjoinRoot ((X - C (c i)) ^ (m i)) :=
  LinearEquiv.ofLinearMap
    (LinearMap.mulLeft R (AdjoinRoot.mk ((X - C (c i)) ^ (m i)) (complementPoly c m i)))
    (LinearMap.mulLeft R (complementUnitInv c m hc i))
    (by ext x; simp [← mul_assoc])
    (by ext x; simp [← mul_assoc])

@[simp]
theorem mulComplementEquiv_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (m : ι → ℕ) (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j)) (i : ι)
    (x : AdjoinRoot ((X - C (c i)) ^ (m i))) :
    mulComplementEquiv c m hc i x =
      AdjoinRoot.mk ((X - C (c i)) ^ (m i)) (complementPoly c m i) * x :=
  rfl

/-- The dual basis to `shiftedPowerBasis (c i) (m i)` under `weightedLocalPairing c m hc i`:
its `k`-th vector is `[q_i] * t_i ^ (m i - 1 - k)`. -/
def weightedLocalDualBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (m : ι → ℕ) (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j)) (i : ι) :
    Module.Basis (Fin (m i)) R (AdjoinRoot ((X - C (c i)) ^ (m i))) :=
  ((shiftedPowerBasis (c i) (m i)).reindex (Fin.revPerm : Equiv.Perm (Fin (m i)))).map
    (mulComplementEquiv c m hc i)

@[simp]
theorem weightedLocalDualBasis_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (m : ι → ℕ) (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j)) (i : ι) (k : Fin (m i)) :
    weightedLocalDualBasis c m hc i k =
      AdjoinRoot.mk ((X - C (c i)) ^ (m i)) (complementPoly c m i) *
        shiftedGenerator (c i) (m i) ^ (k.rev : ℕ) := by
  simp [weightedLocalDualBasis]

/-- Kronecker-delta duality between `shiftedPowerBasis` and `weightedLocalDualBasis` under
`weightedLocalPairing`. -/
theorem weightedLocalPairing_basis_dualBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (m : ι → ℕ) (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j)) (i : ι)
    (k l : Fin (m i)) :
    weightedLocalPairing c m hc i (shiftedPowerBasis (c i) (m i) k)
      (weightedLocalDualBasis c m hc i l) = if k = l then 1 else 0 := by
  rw [weightedLocalPairing_apply, weightedLocalResidue_apply, shiftedPowerBasis_apply,
    weightedLocalDualBasis_apply]
  have hmul : complementUnitInv c m hc i *
      (shiftedGenerator (c i) (m i) ^ (k : ℕ) *
        (AdjoinRoot.mk ((X - C (c i)) ^ (m i)) (complementPoly c m i) *
          shiftedGenerator (c i) (m i) ^ (l.rev : ℕ))) =
      shiftedGenerator (c i) (m i) ^ ((k : ℕ) + (l.rev : ℕ)) := by
    calc complementUnitInv c m hc i *
          (shiftedGenerator (c i) (m i) ^ (k : ℕ) *
            (AdjoinRoot.mk ((X - C (c i)) ^ (m i)) (complementPoly c m i) *
              shiftedGenerator (c i) (m i) ^ (l.rev : ℕ)))
        = (complementUnitInv c m hc i *
            AdjoinRoot.mk ((X - C (c i)) ^ (m i)) (complementPoly c m i)) *
            (shiftedGenerator (c i) (m i) ^ (k : ℕ) *
              shiftedGenerator (c i) (m i) ^ (l.rev : ℕ)) := by ring
      _ = shiftedGenerator (c i) (m i) ^ ((k : ℕ) + (l.rev : ℕ)) := by
          rw [complementUnitInv_mul_mk_complementPoly, one_mul, pow_add]
  rw [hmul, localResidue_shiftedGenerator_pow]
  have hiff : (k : ℕ) + (l.rev : ℕ) + 1 = m i ↔ k = l := by
    rw [Fin.val_rev, Fin.ext_iff]
    omega
  exact if_congr hiff rfl rfl

/-- Every element of the local factor `AdjoinRoot ((X - C (c i)) ^ (m i))` expands in the
shifted power basis via pairing against `weightedLocalDualBasis`. -/
theorem eq_sum_weightedLocalPairing_dualBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (m : ι → ℕ) (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j)) (i : ι)
    (x : AdjoinRoot ((X - C (c i)) ^ (m i))) :
    x = ∑ k : Fin (m i),
      weightedLocalPairing c m hc i x (weightedLocalDualBasis c m hc i k) •
        shiftedPowerBasis (c i) (m i) k := by
  have hx := ((shiftedPowerBasis (c i) (m i)).sum_repr x).symm
  conv_lhs => rw [hx]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  conv_rhs => rw [hx]
  rw [map_sum, LinearMap.sum_apply, Finset.sum_eq_single k]
  · simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, weightedLocalPairing_basis_dualBasis,
      ↓reduceIte, mul_one]
  · intro l _ hlk
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, weightedLocalPairing_basis_dualBasis,
      hlk, ↓reduceIte, mul_zero]
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- Global CRT basis of `AdjoinRoot (nodalPoly c m)` indexed by `Σ i : ι, Fin (m i)`,
formed by the images of the local shifted power bases under `crtIncl`. -/
def crtBasis {ι : Type*} [Fintype ι]
    (c : ι → R) (m : ι → ℕ) (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j)) :
    Module.Basis (Σ i : ι, Fin (m i)) R (AdjoinRoot (nodalPoly c m)) :=
  (Pi.basis (fun i : ι => shiftedPowerBasis (c i) (m i))).map
    (crtEquivAdjoinRoot c m hc).symm.toLinearEquiv

@[simp]
theorem crtBasis_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (m : ι → ℕ) (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j))
    (p : Σ i : ι, Fin (m i)) :
    crtBasis c m hc p = crtIncl c m hc p.1 (shiftedPowerBasis (c p.1) (m p.1) p.2) := by
  simp [crtBasis, crtIncl, Pi.basis_apply]

/-- Global CRT dual basis of `AdjoinRoot (nodalPoly c m)` under `nodalResiduePairing c m`. -/
def crtDualBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (m : ι → ℕ) (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j)) :
    Module.Basis (Σ i : ι, Fin (m i)) R (AdjoinRoot (nodalPoly c m)) :=
  (Pi.basis (fun i : ι => weightedLocalDualBasis c m hc i)).map
    (crtEquivAdjoinRoot c m hc).symm.toLinearEquiv

@[simp]
theorem crtDualBasis_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (m : ι → ℕ) (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j))
    (p : Σ i : ι, Fin (m i)) :
    crtDualBasis c m hc p = crtIncl c m hc p.1 (weightedLocalDualBasis c m hc p.1 p.2) := by
  simp [crtDualBasis, crtIncl, Pi.basis_apply]

/-- Kronecker-delta duality between `crtBasis` and `crtDualBasis` under `nodalResiduePairing`. -/
theorem nodalResiduePairing_crtBasis_crtDualBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (m : ι → ℕ) (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j))
    (p q : Σ i : ι, Fin (m i)) :
    nodalResiduePairing c m (crtBasis c m hc p) (crtDualBasis c m hc q) =
      if p = q then 1 else 0 := by
  rcases p with ⟨i, k⟩
  rcases q with ⟨j, l⟩
  rw [crtBasis_apply, crtDualBasis_apply]
  by_cases hij : i = j
  · subst hij
    rw [residuePairing_crtIncl_same, weightedLocalPairing_basis_dualBasis]
    simp
  · rw [residuePairing_crtIncl_ne c m hc hij]
    simp [hij]

/-- Dual-basis expansion in `AdjoinRoot (nodalPoly c m)` for `nodalResiduePairing`. -/
theorem eq_sum_nodalResiduePairing_crtDualBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (m : ι → ℕ) (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j))
    (x : AdjoinRoot (nodalPoly c m)) :
    x = ∑ p : Σ i : ι, Fin (m i),
      nodalResiduePairing c m x (crtDualBasis c m hc p) • crtBasis c m hc p := by
  have hx := ((crtBasis c m hc).sum_repr x).symm
  conv_lhs => rw [hx]
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  conv_rhs => rw [hx]
  rw [map_sum, LinearMap.sum_apply, Finset.sum_eq_single p]
  · simp only [map_smul, LinearMap.smul_apply, smul_eq_mul,
      nodalResiduePairing_crtBasis_crtDualBasis, ↓reduceIte, mul_one]
  · intro q _ hqp
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul,
      nodalResiduePairing_crtBasis_crtDualBasis, hqp, ↓reduceIte, mul_zero]
  · intro hp; exact absurd (Finset.mem_univ p) hp

/-- The weighted local Casimir (separability) element at center `i`:
`Ω_i = ∑ k, t_i ^ k ⊗ ([q_i] * t_i ^ (m_i - 1 - k))`. -/
def weightedLocalCasimir {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (m : ι → ℕ) (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j)) (i : ι) :
    AdjoinRoot ((X - C (c i)) ^ (m i)) ⊗[R] AdjoinRoot ((X - C (c i)) ^ (m i)) :=
  ∑ k : Fin (m i),
    shiftedPowerBasis (c i) (m i) k ⊗ₜ[R] weightedLocalDualBasis c m hc i k

/-- The global Casimir element of `AdjoinRoot (nodalPoly c m)`:
`Ω = ∑ p, crtBasis p ⊗ crtDualBasis p`. -/
def globalCasimir {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (m : ι → ℕ) (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j)) :
    AdjoinRoot (nodalPoly c m) ⊗[R] AdjoinRoot (nodalPoly c m) :=
  ∑ p : Σ i : ι, Fin (m i), crtBasis c m hc p ⊗ₜ[R] crtDualBasis c m hc p

/-- **CRT splitting of the Casimir element**: the global Casimir element is the sum of the
pushforwards of the weighted local Casimir elements along `crtIncl i ⊗ crtIncl i`. -/
theorem globalCasimir_eq_sum_localCasimir {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (m : ι → ℕ) (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j)) :
    globalCasimir c m hc =
      ∑ i : ι, TensorProduct.map (crtIncl c m hc i) (crtIncl c m hc i)
        (weightedLocalCasimir c m hc i) := by
  unfold globalCasimir weightedLocalCasimir
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp

/-- The weighted local Frobenius comultiplication at center `i`:
`Δ_i(a) = ∑ k, t_i ^ k ⊗ ([q_i] * t_i ^ (m_i - 1 - k) * a)`. -/
def weightedLocalComul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (m : ι → ℕ) (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j)) (i : ι) :
    AdjoinRoot ((X - C (c i)) ^ (m i)) →ₗ[R]
      AdjoinRoot ((X - C (c i)) ^ (m i)) ⊗[R] AdjoinRoot ((X - C (c i)) ^ (m i)) where
  toFun a := ∑ k : Fin (m i),
    shiftedPowerBasis (c i) (m i) k ⊗ₜ[R] (weightedLocalDualBasis c m hc i k * a)
  map_add' a b := by simp [mul_add, TensorProduct.tmul_add, Finset.sum_add_distrib]
  map_smul' r a := by simp [TensorProduct.tmul_smul, Finset.smul_sum]

/-- The global Frobenius comultiplication on `AdjoinRoot (nodalPoly c m)`:
`Δ(a) = ∑ p, crtBasis p ⊗ (crtDualBasis p * a)`. -/
def globalComul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (m : ι → ℕ) (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j)) :
    AdjoinRoot (nodalPoly c m) →ₗ[R]
      AdjoinRoot (nodalPoly c m) ⊗[R] AdjoinRoot (nodalPoly c m) where
  toFun a := ∑ p : Σ i : ι, Fin (m i),
    crtBasis c m hc p ⊗ₜ[R] (crtDualBasis c m hc p * a)
  map_add' a b := by simp [mul_add, TensorProduct.tmul_add, Finset.sum_add_distrib]
  map_smul' r a := by simp [TensorProduct.tmul_smul, Finset.smul_sum]

theorem globalComul_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (m : ι → ℕ) (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j)) :
    globalComul c m hc 1 = globalCasimir c m hc := by
  simp [globalComul, globalCasimir]

theorem weightedLocalComul_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (m : ι → ℕ) (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j)) (i : ι) :
    weightedLocalComul c m hc i 1 = weightedLocalCasimir c m hc i := by
  simp [weightedLocalComul, weightedLocalCasimir]

/-- Right-pairing characterization of `globalComul`: pairing the right tensor factor with any
`y : AdjoinRoot (nodalPoly c m)` via `nodalResiduePairing` recovers `y * a`. -/
theorem globalComul_pair_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (m : ι → ℕ) (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j))
    (a y : AdjoinRoot (nodalPoly c m)) :
    (TensorProduct.rid R (AdjoinRoot (nodalPoly c m)))
      ((LinearMap.lTensor (AdjoinRoot (nodalPoly c m)) (nodalResiduePairing c m y))
        (globalComul c m hc a)) = y * a := by
  simp only [globalComul, LinearMap.coe_mk, AddHom.coe_mk, map_sum, LinearMap.lTensor_tmul,
    TensorProduct.rid_tmul]
  symm
  rw [eq_sum_nodalResiduePairing_crtDualBasis c m hc (y * a)]
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  simp only [nodalResiduePairing_apply]
  congr 1
  ring

/-- Right counit law for `globalComul` with respect to `AdjoinRoot.lastCoeff (monic_nodalPoly)`. -/
theorem globalComul_counit_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (m : ι → ℕ) (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j))
    (a : AdjoinRoot (nodalPoly c m)) :
    (TensorProduct.rid R (AdjoinRoot (nodalPoly c m)))
      ((LinearMap.lTensor (AdjoinRoot (nodalPoly c m))
          (AdjoinRoot.lastCoeff (monic_nodalPoly c m)))
        (globalComul c m hc a)) = a := by
  have h1 : nodalResiduePairing c m 1 = AdjoinRoot.lastCoeff (monic_nodalPoly c m) := by
    ext x; simp [nodalResiduePairing_apply]
  simpa [h1] using globalComul_pair_right c m hc a 1

/-- Basis-independent uniqueness of the Frobenius comultiplication: any tensor `T ∈ A ⊗ A`
whose right contraction against `nodalResiduePairing c m y` equals `y * a` for all `y` must
equal `globalComul c m hc a`. -/
theorem globalComul_unique {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (m : ι → ℕ) (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j))
    (a : AdjoinRoot (nodalPoly c m))
    (T : AdjoinRoot (nodalPoly c m) ⊗[R] AdjoinRoot (nodalPoly c m))
    (hT : ∀ y, (TensorProduct.rid R (AdjoinRoot (nodalPoly c m)))
      ((LinearMap.lTensor (AdjoinRoot (nodalPoly c m)) (nodalResiduePairing c m y)) T) = y * a) :
    T = globalComul c m hc a := by
  let A := AdjoinRoot (nodalPoly c m)
  let B := crtBasis c m hc
  let D : A ⊗[R] A := T - globalComul c m hc a
  suffices hD : D = 0 from sub_eq_zero.mp hD
  have hD_pair : ∀ y : A,
      (TensorProduct.rid R A) ((LinearMap.lTensor A (nodalResiduePairing c m y)) D) = 0 := by
    intro y
    rw [map_sub, map_sub, hT y, globalComul_pair_right c m hc a y, sub_self]
  let w : (Σ i : ι, Fin (m i)) → A :=
    fun p => (TensorProduct.lid R A) ((LinearMap.rTensor A (B.coord p)) D)
  have hD_repr : D = ∑ p : Σ i : ι, Fin (m i), B p ⊗ₜ[R] w p := by
    change D = ∑ p, B p ⊗ₜ[R] (TensorProduct.lid R A) ((LinearMap.rTensor A (B.coord p)) D)
    induction D using TensorProduct.inductionOn with
    | tmul x y =>
        simp only [LinearMap.rTensor_tmul, Module.Basis.coord_apply, TensorProduct.lid_tmul,
          ← TensorProduct.smul_tmul, ← TensorProduct.sum_tmul, B.sum_repr]
    | add x y hx hy =>
        simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib]
        rw [← hx, ← hy]
  have hw0 : ∀ p, w p = 0 := by
    intro p
    refine (nodalResiduePairing_isPerfPair c m).nondegenerate.2 (w p) fun y => ?_
    have hy := hD_pair y
    rw [hD_repr, map_sum, map_sum] at hy
    have hcoeff : ∀ q,
        (TensorProduct.rid R A)
          ((LinearMap.lTensor A (nodalResiduePairing c m y)) (B q ⊗ₜ[R] w q)) =
          nodalResiduePairing c m y (w q) • B q := by
      intro q; simp
    simp_rw [hcoeff] at hy
    exact Fintype.linearIndependent_iff.mp B.linearIndependent
      (fun q => nodalResiduePairing c m y (w q)) hy p
  rw [hD_repr]
  exact Finset.sum_eq_zero fun p _ => by rw [hw0 p, TensorProduct.tmul_zero]

/-- **Frobenius bimodule law** (left): `Δ(a * b) = (mulLeft a ⊗ id)(Δ(b))`. -/
theorem globalComul_mul_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (m : ι → ℕ) (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j))
    (a b : AdjoinRoot (nodalPoly c m)) :
    globalComul c m hc (a * b) =
      LinearMap.rTensor (AdjoinRoot (nodalPoly c m)) (LinearMap.mulLeft R a)
        (globalComul c m hc b) := by
  symm
  refine globalComul_unique c m hc (a * b) _ fun y => ?_
  simp only [globalComul, LinearMap.coe_mk, AddHom.coe_mk, map_sum, LinearMap.rTensor_tmul,
    LinearMap.lTensor_tmul, LinearMap.mulLeft_apply, TensorProduct.rid_tmul]
  have h1 : ∑ p : Σ i : ι, Fin (m i),
      nodalResiduePairing c m y (crtDualBasis c m hc p * b) • (a * crtBasis c m hc p) =
      a * ∑ p : Σ i : ι, Fin (m i),
        nodalResiduePairing c m y (crtDualBasis c m hc p * b) • crtBasis c m hc p := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [mul_smul_comm]
  rw [h1]
  have h2 : ∑ p : Σ i : ι, Fin (m i),
      nodalResiduePairing c m y (crtDualBasis c m hc p * b) • crtBasis c m hc p = y * b := by
    simpa [globalComul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul] using
      globalComul_pair_right c m hc b y
  rw [h2]
  ring

/-- **Frobenius bimodule law** (right): `Δ(a * b) = (id ⊗ mulRight b)(Δ(a))`. -/
theorem globalComul_mul_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (m : ι → ℕ) (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j))
    (a b : AdjoinRoot (nodalPoly c m)) :
    globalComul c m hc (a * b) =
      LinearMap.lTensor (AdjoinRoot (nodalPoly c m)) (LinearMap.mulRight R b)
        (globalComul c m hc a) := by
  simp only [globalComul, LinearMap.coe_mk, AddHom.coe_mk, map_sum, LinearMap.lTensor_tmul,
    LinearMap.mulRight_apply, mul_assoc]

/-- **Cocommutativity** of `globalComul`. -/
theorem globalComul_cocomm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (m : ι → ℕ) (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j))
    (a : AdjoinRoot (nodalPoly c m)) :
    TensorProduct.comm R (AdjoinRoot (nodalPoly c m)) (AdjoinRoot (nodalPoly c m))
      (globalComul c m hc a) = globalComul c m hc a := by
  refine globalComul_unique c m hc a _ fun y => ?_
  simp only [globalComul, LinearMap.coe_mk, AddHom.coe_mk, map_sum, TensorProduct.comm_tmul,
    LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
  have hmul : ∑ p : Σ i : ι, Fin (m i),
      nodalResiduePairing c m y (crtBasis c m hc p) • (crtDualBasis c m hc p * a) =
      (∑ p : Σ i : ι, Fin (m i),
        nodalResiduePairing c m y (crtBasis c m hc p) • crtDualBasis c m hc p) * a := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [smul_mul_assoc]
  rw [hmul]
  suffices hy : ∑ p : Σ i : ι, Fin (m i),
      nodalResiduePairing c m y (crtBasis c m hc p) • crtDualBasis c m hc p = y by
    rw [hy]
  apply sub_eq_zero.mp
  refine (nodalResiduePairing_isPerfPair c m).nondegenerate.1 _ fun z => ?_
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero, map_sum, LinearMap.sum_apply]
  have hz := eq_sum_nodalResiduePairing_crtDualBasis c m hc z
  conv_rhs => rw [hz]
  rw [map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [LinearMap.smul_apply, map_smul, smul_eq_mul]
  rw [(nodalResiduePairing_isSymm c m).eq (crtDualBasis c m hc p) z, mul_comm]

/-- Left counit law for `globalComul`. -/
theorem globalComul_counit_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (m : ι → ℕ) (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j))
    (a : AdjoinRoot (nodalPoly c m)) :
    (TensorProduct.lid R (AdjoinRoot (nodalPoly c m)))
      ((LinearMap.rTensor (AdjoinRoot (nodalPoly c m))
          (AdjoinRoot.lastCoeff (monic_nodalPoly c m)))
        (globalComul c m hc a)) = a := by
  have h := globalComul_counit_right c m hc a
  rw [← globalComul_cocomm c m hc a] at h
  convert h using 1
  generalize globalComul c m hc a = T
  induction T using TensorProduct.inductionOn with
  | tmul x y => simp
  | add x y hx hy => simp [hx, hy]

/-- **Coassociativity** of `globalComul`. -/
theorem globalComul_coassoc {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (m : ι → ℕ) (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j))
    (a : AdjoinRoot (nodalPoly c m)) :
    (TensorProduct.assoc R (AdjoinRoot (nodalPoly c m))
        (AdjoinRoot (nodalPoly c m)) (AdjoinRoot (nodalPoly c m)))
      ((LinearMap.rTensor (AdjoinRoot (nodalPoly c m)) (globalComul c m hc))
        (globalComul c m hc a)) =
      (LinearMap.lTensor (AdjoinRoot (nodalPoly c m)) (globalComul c m hc))
        (globalComul c m hc a) := by
  let A := AdjoinRoot (nodalPoly c m)
  have hlhs :
      (TensorProduct.assoc R A A A)
        ((LinearMap.rTensor A (globalComul c m hc)) (globalComul c m hc a)) =
        ∑ q : Σ i : ι, Fin (m i), ∑ p : Σ i : ι, Fin (m i),
          crtBasis c m hc p ⊗ₜ[R]
            ((crtDualBasis c m hc p * crtBasis c m hc q) ⊗ₜ[R] (crtDualBasis c m hc q * a)) := by
    conv_lhs => rw [show globalComul c m hc a =
      ∑ q, crtBasis c m hc q ⊗ₜ[R] (crtDualBasis c m hc q * a) from rfl]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [LinearMap.rTensor_tmul]
    change (TensorProduct.assoc R A A A)
      ((∑ p, crtBasis c m hc p ⊗ₜ[R] (crtDualBasis c m hc p * crtBasis c m hc q)) ⊗ₜ[R]
        (crtDualBasis c m hc q * a)) = _
    rw [TensorProduct.sum_tmul, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [TensorProduct.assoc_tmul]
  rw [hlhs, Finset.sum_comm]
  conv_rhs => rw [show globalComul c m hc a =
    ∑ p, crtBasis c m hc p ⊗ₜ[R] (crtDualBasis c m hc p * a) from rfl]
  rw [map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [LinearMap.lTensor_tmul, ← TensorProduct.tmul_sum, globalComul_mul_left]
  congr 1
  change ∑ q, (crtDualBasis c m hc p * crtBasis c m hc q) ⊗ₜ[R] (crtDualBasis c m hc q * a) =
    LinearMap.rTensor A (LinearMap.mulLeft R (crtDualBasis c m hc p))
      (∑ q, crtBasis c m hc q ⊗ₜ[R] (crtDualBasis c m hc q * a))
  rw [map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [LinearMap.rTensor_tmul, LinearMap.mulLeft_apply]

/-- **CRT splitting of the Frobenius comultiplication**: for every `a`, `globalComul a` splits as
the sum over all centers `i` of `(crtIncl i ⊗ crtIncl i)(weightedLocalComul i (crtProj i a))`. -/
theorem frobenius_comult_crt_splitting {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (m : ι → ℕ) (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j))
    (a : AdjoinRoot (nodalPoly c m)) :
    globalComul c m hc a =
      ∑ i : ι, TensorProduct.map (crtIncl c m hc i) (crtIncl c m hc i)
        (weightedLocalComul c m hc i (crtProj c m hc i a)) := by
  simp only [globalComul, weightedLocalComul, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [TensorProduct.map_tmul, crtBasis_apply, crtDualBasis_apply, crtIncl_mul_eq]

/-- Projecting `globalComul a` onto `(i, i)` recovers `weightedLocalComul i (crtProj i a)`. -/
theorem frobenius_comult_crt_proj_same {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (m : ι → ℕ) (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j))
    (i : ι) (a : AdjoinRoot (nodalPoly c m)) :
    TensorProduct.map (crtProj c m hc i).toLinearMap (crtProj c m hc i).toLinearMap
      (globalComul c m hc a) =
      weightedLocalComul c m hc i (crtProj c m hc i a) := by
  rw [frobenius_comult_crt_splitting c m hc a, map_sum, Finset.sum_eq_single i]
  · rw [← LinearMap.comp_apply, ← TensorProduct.map_comp]
    have hcomp : (crtProj c m hc i).toLinearMap.comp (crtIncl c m hc i) = LinearMap.id := by
      ext x; simp
    rw [hcomp, TensorProduct.map_id, LinearMap.id_apply]
  · intro j _ hji
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp]
    have hcomp : (crtProj c m hc i).toLinearMap.comp (crtIncl c m hc j) = 0 := by
      ext x; simp [hji.symm]
    rw [hcomp, TensorProduct.map_zero_left, LinearMap.zero_apply]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Projecting `globalComul a` onto off-diagonal components `(i, j)` (`i ≠ j`) gives `0`. -/
theorem frobenius_comult_crt_proj_ne {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (m : ι → ℕ) (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j))
    {i j : ι} (hij : i ≠ j) (a : AdjoinRoot (nodalPoly c m)) :
    TensorProduct.map (crtProj c m hc i).toLinearMap (crtProj c m hc j).toLinearMap
      (globalComul c m hc a) = 0 := by
  rw [frobenius_comult_crt_splitting c m hc a, map_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [← LinearMap.comp_apply, ← TensorProduct.map_comp]
  by_cases hki : i = k
  · subst hki
    have hcomp : (crtProj c m hc j).toLinearMap.comp (crtIncl c m hc i) = 0 := by
      ext x; simp [hij.symm]
    rw [hcomp, TensorProduct.map_zero_right, LinearMap.zero_apply]
  · have hcomp : (crtProj c m hc i).toLinearMap.comp (crtIncl c m hc k) = 0 := by
      ext x; simp [hki]
    rw [hcomp, TensorProduct.map_zero_left, LinearMap.zero_apply]

/-! #### Handle elements and identification with `[P']` -/

/-- The weighted local handle element `μ(Ω_i)` at center `i`. -/
def weightedLocalHandleElem {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (m : ι → ℕ) (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j)) (i : ι) :
    AdjoinRoot ((X - C (c i)) ^ (m i)) :=
  LinearMap.mul' R (AdjoinRoot ((X - C (c i)) ^ (m i))) (weightedLocalCasimir c m hc i)

/-- The global handle element `μ(Ω) = μ(Δ(1))` of `AdjoinRoot (nodalPoly c m)`. -/
def globalHandleElem {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (m : ι → ℕ) (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j)) :
    AdjoinRoot (nodalPoly c m) :=
  LinearMap.mul' R (AdjoinRoot (nodalPoly c m)) (globalCasimir c m hc)

/-- The weighted local handle element at center `i` equals `[P'] mod (X - C (c i)) ^ (m i)`. -/
theorem weightedLocalHandleElem_eq_derivative {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (m : ι → ℕ) (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j)) (i : ι) :
    weightedLocalHandleElem c m hc i =
      AdjoinRoot.mk ((X - C (c i)) ^ (m i)) (nodalPoly c m).derivative := by
  rcases Nat.eq_zero_or_pos (m i) with hmi0 | hmipos
  · have hsub : Subsingleton (AdjoinRoot ((X - C (c i)) ^ (m i))) := by
      refine subsingleton_of_forall_eq 0 fun z => ?_
      obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective z
      have h1 : p = p * (X - C (c i)) ^ (m i) := by rw [hmi0, pow_zero, mul_one]
      rw [h1, map_mul, AdjoinRoot.mk_self, mul_zero]
    exact Subsingleton.elim _ _
  · unfold weightedLocalHandleElem weightedLocalCasimir
    rw [map_sum]
    have hterm : ∀ k : Fin (m i),
        LinearMap.mul' R (AdjoinRoot ((X - C (c i)) ^ (m i)))
          (shiftedPowerBasis (c i) (m i) k ⊗ₜ[R] weightedLocalDualBasis c m hc i k) =
          AdjoinRoot.mk ((X - C (c i)) ^ (m i)) (complementPoly c m i) *
            shiftedGenerator (c i) (m i) ^ (m i - 1) := by
      intro k
      rw [LinearMap.mul'_apply, shiftedPowerBasis_apply, weightedLocalDualBasis_apply]
      have hsum : (k : ℕ) + (k.rev : ℕ) = m i - 1 := by rw [Fin.val_rev]; omega
      calc shiftedGenerator (c i) (m i) ^ (k : ℕ) *
            (AdjoinRoot.mk ((X - C (c i)) ^ (m i)) (complementPoly c m i) *
              shiftedGenerator (c i) (m i) ^ (k.rev : ℕ))
          = AdjoinRoot.mk ((X - C (c i)) ^ (m i)) (complementPoly c m i) *
              (shiftedGenerator (c i) (m i) ^ (k : ℕ) *
                shiftedGenerator (c i) (m i) ^ (k.rev : ℕ)) := by ring
        _ = AdjoinRoot.mk ((X - C (c i)) ^ (m i)) (complementPoly c m i) *
              shiftedGenerator (c i) (m i) ^ (m i - 1) := by rw [← pow_add, hsum]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [nodalPoly_eq_centerFactor_mul_complementPoly c m i, derivative_mul, derivative_pow,
      derivative_sub, derivative_X, derivative_C, sub_zero, mul_one, map_add,
      map_mul (AdjoinRoot.mk ((X - C (c i)) ^ (m i))) ((X - C (c i)) ^ (m i)),
      AdjoinRoot.mk_self, zero_mul, add_zero, map_mul, map_mul, map_pow, AdjoinRoot.mk_C,
      map_natCast]
    change (m i : ℕ) • (AdjoinRoot.mk ((X - C (c i)) ^ (m i)) (complementPoly c m i) *
        shiftedGenerator (c i) (m i) ^ (m i - 1)) =
      (m i : AdjoinRoot ((X - C (c i)) ^ (m i))) * shiftedGenerator (c i) (m i) ^ (m i - 1) *
        AdjoinRoot.mk ((X - C (c i)) ^ (m i)) (complementPoly c m i)
    rw [nsmul_eq_mul]
    ring

/-- **CRT splitting of the handle element**: `globalHandleElem` is the sum of the embedded
weighted local handle elements. -/
theorem globalHandleElem_eq_sum_localHandleElem {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (m : ι → ℕ) (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j)) :
    globalHandleElem c m hc =
      ∑ i : ι, crtIncl c m hc i (weightedLocalHandleElem c m hc i) := by
  unfold globalHandleElem weightedLocalHandleElem
  rw [globalCasimir_eq_sum_localCasimir, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold weightedLocalCasimir
  simp only [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.mul'_apply, crtIncl_mul]

@[simp]
theorem crtProj_globalHandleElem {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (m : ι → ℕ) (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j)) (i : ι) :
    crtProj c m hc i (globalHandleElem c m hc) = weightedLocalHandleElem c m hc i := by
  rw [globalHandleElem_eq_sum_localHandleElem, map_sum, Finset.sum_eq_single i]
  · exact crtProj_crtIncl_same c m hc i _
  · intro j _ hji; exact crtProj_crtIncl_ne c m hc hji.symm _
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- **Global handle element formula**: `globalHandleElem c m hc = AdjoinRoot.mk P P'`,
matching the derivative handle element of a monic polynomial quotient Frobenius algebra. -/
theorem globalHandleElem_eq_derivative {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (m : ι → ℕ) (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j)) :
    globalHandleElem c m hc = AdjoinRoot.mk (nodalPoly c m) (nodalPoly c m).derivative := by
  rw [eq_iff_forall_crtProj_eq c m hc]
  intro i
  rw [crtProj_globalHandleElem, crtProj_mk, weightedLocalHandleElem_eq_derivative]

end ExoticS4.TotalResidueSplitting
