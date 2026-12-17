/- Split closure of the disjoint matching inputs of a marked slide (F l.1347–1350). -/
module

public import ExoticS4.Lib.Gl2.Tangle.MatchingDecoder
public import ExoticS4.Lib.Gl2.Tangle.Planar
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.Algebra.Polynomial.Basis

/-! # Dotted states and disjoint matching Homs -/

@[expose] public noncomputable section

namespace ExoticS4.Gl2

open CategoryTheory Equiv TauCeti Polynomial TensorProduct

variable {E F R : Type} [Fintype E] [Fintype F] [CommRing R]
  [Invertible (2 : R)] (P : Pigments R)

namespace Pigments

open Classical in
/-- Every dotted state of the split closure factors on the two blocks of
circles, with the given pigment values (F l.1206–1209, 1348–1350). -/
theorem dotted_sumCongr (π : Perm E) (ρ : Perm F)
    (S : Finset (Quotient (Perm.SameCycle.setoid π)))
    (T : Finset (Quotient (Perm.SameCycle.setoid ρ))) (σ : E ⊕ F → Bool) :
    P.dotted (Perm.sumCongr π ρ)
        ((Perm.sameCycleQuotientSumCongrEquiv π ρ).symm.finsetCongr (S.disjSum T)) σ =
      P.dotted π S (σ ∘ Sum.inl) * P.dotted ρ T (σ ∘ Sum.inr) := by
  classical
  simp only [dotted, Pi.mul_apply, Finset.prod_apply, P.lam_sumCongr,
    Equiv.finsetCongr_apply, Finset.prod_map, Finset.prod_disjSum]
  by_cases hπ : π ∈ colourStabilizer (σ ∘ Sum.inl)
  · by_cases hρ : ρ ∈ colourStabilizer (σ ∘ Sum.inr)
    · have h := (mem_colourStabilizer_sum π ρ σ).2 ⟨hπ, hρ⟩
      have hl (q : Quotient (Perm.SameCycle.setoid π)) :
          P.dot ((Perm.sameCycleQuotientSumCongrEquiv π ρ).symm (Sum.inl q)).out σ =
            P.dot q.out (σ ∘ Sum.inl) := by
        have hc : Perm.SameCycle (Perm.sumCongr π ρ)
            ((Perm.sameCycleQuotientSumCongrEquiv π ρ).symm (Sum.inl q)).out
            (Sum.inl q.out) := by
          apply Quotient.exact (s := Perm.SameCycle.setoid (Perm.sumCongr π ρ))
          rw [Quotient.out_eq, ← Perm.sameCycleQuotientSumCongrEquiv_symm_inl_mk,
            Quotient.out_eq]
        exact congrArg (fun b : Bool => ⅟2 * (P.r b : R) ^ 2) (eq_of_sameCycle h hc)
      have hr (q : Quotient (Perm.SameCycle.setoid ρ)) :
          P.dot ((Perm.sameCycleQuotientSumCongrEquiv π ρ).symm (Sum.inr q)).out σ =
            P.dot q.out (σ ∘ Sum.inr) := by
        have hc : Perm.SameCycle (Perm.sumCongr π ρ)
            ((Perm.sameCycleQuotientSumCongrEquiv π ρ).symm (Sum.inr q)).out
            (Sum.inr q.out) := by
          apply Quotient.exact (s := Perm.SameCycle.setoid (Perm.sumCongr π ρ))
          rw [Quotient.out_eq, ← Perm.sameCycleQuotientSumCongrEquiv_symm_inr_mk,
            Quotient.out_eq]
        exact congrArg (fun b : Bool => ⅟2 * (P.r b : R) ^ 2) (eq_of_sameCycle h hc)
      simp only [Equiv.toEmbedding_apply, hl, hr]
      ring
    · simp [P.lam_apply_of_not_mem hρ]
  · simp [P.lam_apply_of_not_mem hπ]

/-- A split closure has independent choices of dotted circles on its two sides
(F l.1217–1219, 1348–1350). -/
def splitDotSets (π : Perm E) (ρ : Perm F) :
    Finset (Quotient (Perm.SameCycle.setoid (Perm.sumCongr π ρ))) ≃
      Finset (Quotient (Perm.SameCycle.setoid π)) × Finset (Quotient (Perm.SameCycle.setoid ρ)) :=
  (Perm.sameCycleQuotientSumCongrEquiv π ρ).finsetCongr.trans Finset.sumEquiv.toEquiv

/-- In the split closure basis the equivariant exponent is shared, while the
dot-set labels factor independently. The common power of T can be read on
either factor (F l.1196–1209, 1348–1350). -/
theorem homBasis_sumCongr {k : Type} [CommRing k] [Algebra k R]
    (hT : Transcendental k P.teeVal) (π : Perm E) (ρ : Perm F)
    (j l : ℕ) (S : Finset (Quotient (Perm.SameCycle.setoid π)))
    (T : Finset (Quotient (Perm.SameCycle.setoid ρ))) (σ : E ⊕ F → Bool) :
    (P.homBasis hT (Perm.sumCongr π ρ) (j + l, (splitDotSets π ρ).symm (S, T))).val σ =
      (P.homBasis hT π (j, S)).val (σ ∘ Sum.inl) *
        (P.homBasis hT ρ (l, T)).val (σ ∘ Sum.inr) := by
  have hs : (splitDotSets π ρ).symm (S, T) =
      (Perm.sameCycleQuotientSumCongrEquiv π ρ).symm.finsetCongr (S.disjSum T) := rfl
  simp only [homBasis_apply, Pi.mul_apply, Pi.pow_apply, tee_eq, pow_add, hs, P.dotted_sumCongr]
  ring

variable {k : Type} [CommRing k] [Algebra k R]

/-- Collect the monomial basis of the actual matching Hom into polynomial
coefficients indexed by dotted subsets (F l.1206–1209, 1341–1350). -/
def homPolynomialCoordinates (hT : Transcendental k P.teeVal) (π : Perm E) :
    P.homSub k π ≃ₗ[k] (Finset (Quotient (Perm.SameCycle.setoid π)) →₀ k[X]) :=
  (P.homBasis hT π).repr.trans
    ((Finsupp.lcongr (Equiv.prodComm _ _) (LinearEquiv.refl k k)).trans
      ((Finsupp.curryLinearEquiv k).trans
        (Finsupp.lcongr (Equiv.refl _) (basisMonomials k).repr.symm)))

/-- The shared parameter exponent is the power of the polynomial variable
in the corresponding dotted coordinate (F l.1196–1209). -/
theorem homPolynomialCoordinates_basis (hT : Transcendental k P.teeVal) (π : Perm E)
    (j : ℕ) (S : Finset (Quotient (Perm.SameCycle.setoid π))) :
    P.homPolynomialCoordinates hT π (P.homBasis hT π (j, S)) =
      Finsupp.single S (monomial j 1) := by
  unfold homPolynomialCoordinates
  simp only [LinearEquiv.trans_apply, Module.Basis.repr_self, Finsupp.lcongr_single,
    Equiv.prodComm_apply, Prod.swap_prod_mk, LinearEquiv.refl_apply, Finsupp.curryLinearEquiv_apply,
    Finsupp.curry_single, Equiv.refl_apply, Module.Basis.repr_symm_single, one_smul,
    coe_basisMonomials]

/-- In polynomial coordinates the split Hom is the tensor over the shared
parameter ring. The source uses pairs of dotted generators and the target
uses dotted generators of the disjoint closure (F l.1348–1350). -/
def splitPolynomialTensor (A : Type) [CommRing A] (π : Perm E) (ρ : Perm F) :
    ((Finset (Quotient (Perm.SameCycle.setoid π)) →₀ A[X]) ⊗[A[X]]
      (Finset (Quotient (Perm.SameCycle.setoid ρ)) →₀ A[X])) ≃ₗ[A[X]]
      (Finset (Quotient (Perm.SameCycle.setoid (Perm.sumCongr π ρ))) →₀ A[X]) :=
  (Module.Basis.tensorProduct Finsupp.basisSingleOne Finsupp.basisSingleOne).repr.trans
    (Finsupp.lcongr (splitDotSets π ρ).symm (LinearEquiv.refl _ _))

omit [Fintype E] [Fintype F] in
/-- The tensor comparison multiplies the two polynomial coefficients of a
pair of dotted basis vectors (F l.1348–1350). -/
theorem splitPolynomialTensor_single (A : Type) [CommRing A] (π : Perm E) (ρ : Perm F)
    (S : Finset (Quotient (Perm.SameCycle.setoid π)))
    (T : Finset (Quotient (Perm.SameCycle.setoid ρ))) (p q : A[X]) :
    splitPolynomialTensor A π ρ (Finsupp.single S p ⊗ₜ[A[X]] Finsupp.single T q) =
      Finsupp.single ((splitDotSets π ρ).symm (S, T)) (p * q) := by
  classical
  apply Finsupp.ext
  intro i
  obtain ⟨s, t, he⟩ : ∃ s t, splitDotSets π ρ i = (s, t) :=
    ⟨_, _, Prod.mk.eta.symm⟩
  have hi : i = (splitDotSets π ρ).symm (S, T) ↔ S = s ∧ T = t := by
    rw [eq_comm, Equiv.symm_apply_eq, he, Prod.mk.injEq]
  simp only [splitPolynomialTensor, LinearEquiv.trans_apply, Finsupp.lcongr_apply_apply,
    Equiv.symm_symm, LinearEquiv.refl_apply, he, Module.Basis.tensorProduct_repr_tmul_apply,
    Finsupp.basisSingleOne_repr, smul_eq_mul, Finsupp.single_apply, hi]
  by_cases hS : S = s
  · by_cases hT : T = t
    · simp [hS, hT, mul_comm]
    · simp [hS, hT, Ne.symm hT]
  · simp [hS, Ne.symm hS]

end Pigments

namespace Tangle.MatchingModel

variable {k : Type} [CommRing k] [Algebra k R]

omit [Invertible (2 : R)] in
/-- Disjoint union of actual foam matrices commutes with normalized diagonal
extraction (F l.1229–1231, 1348–1350). -/
theorem decode_tmul (M : Matrix (E → Bool) (E → Bool) R)
    (N : Matrix (F → Bool) (F → Bool) R) (σ : E ⊕ F → Bool) :
    decode (k := k) P (Web.tmul M N) σ =
      decode (k := k) P M (σ ∘ Sum.inl) * decode (k := k) P N (σ ∘ Sum.inr) := by
  have h : (1 : Perm (E ⊕ F)) = Perm.sumCongr (1 : Perm E) (1 : Perm F) :=
    Equiv.ext fun x => by cases x <;> rfl
  simp only [decode_apply, Pi.mul_apply, Matrix.diag_apply, Web.tmul_apply]
  rw [h, P.lam_sumCongr]
  ring

/-- The permutation of a disjoint union of two matching webs (F l.1348–1350). -/
def sumArc (a : Arc P k E) (b : Arc P k F) : Arc P k (E ⊕ F) :=
  ⟨Perm.sumCongr a.perm b.perm⟩

omit [Fintype E] [Fintype F] [Invertible (2 : R)] [CommRing k] [Algebra k R] in
/-- The relative permutation for the closure has no cycles crossing between
the two blocks of the split diagram (F l.1206–1209, 1348–1350). -/
theorem sumArc_relativePerm (a b : Arc P k E) (c d : Arc P k F) :
    (sumArc P b d).perm⁻¹ * (sumArc P a c).perm =
      Perm.sumCongr (b.perm⁻¹ * a.perm) (d.perm⁻¹ * c.perm) := by
  simp only [sumArc, Perm.sumCongr_inv, Perm.sumCongr_mul]

/-- The circle count, and hence the empty dot-set's grading offset, adds
across the two blocks of the split closure (F l.1229–1231, 1348–1350). -/
theorem circles_sumArc (a b : Arc P k E) (c d : Arc P k F) :
    Arc₀.circles (sumArc P a c) (sumArc P b d) = Arc₀.circles a b + Arc₀.circles c d := by
  classical
  rw [Arc₀.circles_eq_natCard, sumArc_relativePerm, ← orbitCount_def, Perm.orbitCount_sumCongr]
  rw [orbitCount_def, orbitCount_def, Arc₀.circles_eq_natCard, Arc₀.circles_eq_natCard]

/-- Applying the actual parameter foam corresponds to multiplication by
the polynomial variable (F l.1196–1197, 1341–1350). -/
theorem homPolynomialCoordinates_teeMul (hT : Transcendental k P.teeVal)
    (a b : Arc P k E) (f : a ⟶ b) :
    P.homPolynomialCoordinates hT _ (Arc₀.teeMul a b f) =
      (X : k[X]) • P.homPolynomialCoordinates hT _ f := by
  let coord := (P.homPolynomialCoordinates hT (b.perm⁻¹ * a.perm)).toLinearMap
  suffices h : coord.comp (Arc₀.teeMul a b) = (X : k[X]) • coord from
    LinearMap.congr_fun h f
  refine (Arc₀.homBasis hT a b).ext fun ⟨j, S⟩ => ?_
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, coord, LinearEquiv.coe_toLinearMap]
  rw [Arc₀.teeMul_homBasis hT a b (j, S)]
  simp only [P.homPolynomialCoordinates_basis, Finsupp.smul_single, smul_eq_mul, X_mul_monomial]

end Tangle.MatchingModel
end ExoticS4.Gl2
