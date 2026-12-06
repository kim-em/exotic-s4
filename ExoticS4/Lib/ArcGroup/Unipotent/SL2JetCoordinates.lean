module

public import ExoticS4.Lib.ArcGroup.Unipotent.FirstJet
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Basic
public import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Polynomial coordinates for the `SL₂` congruence kernels

For the finite-jet step in the characteristic-zero route to X Lemma 7.9
(lines 4830–4913), an `SL₂` jet reducing to the identity is determined by
the positive coefficients of its first three entries. Its upper-left entry
is one plus a nilpotent, so the determinant equation solves for the fourth
entry over every test algebra.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti WithConv Polynomial Module
open scoped Polynomial Matrix

namespace ExoticS4.ArcGroup.Unipotent

section Coefficients

variable (R : Type) [CommRing R] (N : ℕ)

/-- The coefficient algebra for jets through degree `N`. -/
abbrev TruncatedJetRing := AdjoinRoot (X ^ (N + 1) : R[X])

/-- Build a jet coefficient from its vector of coefficients in degrees `0,…,N`. -/
def truncatedJetSeries : (Fin (N + 1) → R) →ₗ[R] TruncatedJetRing R N where
  toFun f := ∑ i, f i • AdjoinRoot.root (X ^ (N + 1) : R[X]) ^ (i : ℕ)
  map_add' f g := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c f := by simp [smul_smul, Finset.smul_sum]

/-- Every truncated series has a unique coefficient vector, also over the zero ring. -/
theorem truncatedJetSeries_bijective : Function.Bijective (truncatedJetSeries R N) := by
  cases subsingleton_or_nontrivial R with
  | inl h =>
    let := h
    have : Subsingleton (TruncatedJetRing R N) := Algebra.subsingleton R _
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun x ↦ ⟨0, Subsingleton.elim _ x⟩⟩
  | inr h =>
    let := h
    let B := AdjoinRoot.powerBasis' ((monic_X (R := R)).pow (N + 1))
    let b := B.basis.reindex (finCongr (natDegree_X_pow (R := R) (N + 1)))
    have hb (i : Fin (N + 1)) : b i = AdjoinRoot.root (X ^ (N + 1) : R[X]) ^ (i : ℕ) := by
      rw [Basis.reindex_apply, B.basis_eq_pow]
      rfl
    have he : truncatedJetSeries R N = b.equivFun.symm.toLinearMap :=
      LinearMap.ext fun f ↦ by
        rw [LinearEquiv.coe_toLinearMap, Basis.equivFun_symm_apply]
        change (∑ i : Fin (N + 1), f i • _) = _
        simp only [hb]
    rw [he]
    exact b.equivFun.symm.bijective

/-- The coefficient vector of a truncated series. -/
def truncatedJetCoeffs : TruncatedJetRing R N ≃ₗ[R] (Fin (N + 1) → R) :=
  (LinearEquiv.ofBijective (truncatedJetSeries R N) (truncatedJetSeries_bijective R N)).symm

/-- The constant term of a coefficient vector is its coefficient in degree zero. -/
theorem truncatedConstantCoeff_series (f : Fin (N + 1) → R) :
    truncatedConstantCoeff R N (truncatedJetSeries R N f) = f 0 := by
  change truncatedConstantCoeff R N (∑ i, f i • AdjoinRoot.root (X ^ (N + 1) : R[X]) ^
    (i : ℕ)) = _
  rw [map_sum, Fin.sum_univ_succ]
  simp [truncatedConstantCoeff]

/-- The constant term can be read off from the coefficient equivalence. -/
theorem truncatedJetCoeffs_zero (x : TruncatedJetRing R N) :
    truncatedJetCoeffs R N x 0 = truncatedConstantCoeff R N x := by
  rw [← truncatedConstantCoeff_series R N (truncatedJetCoeffs R N x)]
  exact congrArg (truncatedConstantCoeff R N)
    ((truncatedJetCoeffs R N).symm_apply_apply x)

private theorem truncatedJetRoot_pow_eq_zero :
    AdjoinRoot.root (X ^ (N + 1) : R[X]) ^ (N + 1) = 0 := by
  rw [← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_self]

/-- A jet reducing to zero has nilpotent coefficient-ring value. -/
theorem isNilpotent_of_truncatedConstantCoeff_eq_zero
    (x : TruncatedJetRing R N) (hx : truncatedConstantCoeff R N x = 0) : IsNilpotent x := by
  have hroot : IsNilpotent (AdjoinRoot.root (X ^ (N + 1) : R[X])) :=
    ⟨N + 1, truncatedJetRoot_pow_eq_zero R N⟩
  have he : x = truncatedJetSeries R N (truncatedJetCoeffs R N x) :=
    ((truncatedJetCoeffs R N).symm_apply_apply x).symm
  rw [he]
  change IsNilpotent (∑ i : Fin (N + 1), truncatedJetCoeffs R N x i •
    AdjoinRoot.root (X ^ (N + 1) : R[X]) ^ (i : ℕ))
  rw [Fin.sum_univ_succ, truncatedJetCoeffs_zero, hx, zero_smul, zero_add]
  exact isNilpotent_sum fun i _ ↦ (hroot.pow_of_pos (Nat.succ_ne_zero i.val)).smul _

/-- The truncation lowering the largest retained coefficient by one. -/
def truncatedJetDropLast : TruncatedJetRing R (N + 1) →ₐ[R] TruncatedJetRing R N :=
  AdjoinRoot.algHomOfDvd R (X ^ ((N + 1) + 1)) (X ^ (N + 1))
    (pow_dvd_pow X (N + 1).le_succ)

/-- On coordinate vectors truncation drops only the last coefficient. -/
theorem truncatedJetDropLast_series (f : Fin ((N + 1) + 1) → R) :
    truncatedJetDropLast R N (truncatedJetSeries R (N + 1) f) =
      truncatedJetSeries R N (f ∘ Fin.castSucc) := by
  change truncatedJetDropLast R N (∑ i, f i •
    AdjoinRoot.root (X ^ ((N + 1) + 1) : R[X]) ^ (i : ℕ)) = _
  rw [map_sum, Fin.sum_univ_castSucc]
  simp [truncatedJetDropLast, truncatedJetSeries, truncatedJetRoot_pow_eq_zero R N]

/-- Compatibility of the coefficient equivalence with truncation. -/
theorem truncatedJetCoeffs_dropLast (x : TruncatedJetRing R (N + 1)) :
    truncatedJetCoeffs R N (truncatedJetDropLast R N x) =
      truncatedJetCoeffs R (N + 1) x ∘ Fin.castSucc := by
  apply (truncatedJetCoeffs R N).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  change _ = truncatedJetSeries R N _
  rw [← truncatedJetDropLast_series, show truncatedJetSeries R (N + 1)
    (truncatedJetCoeffs R (N + 1) x) =
    x from (truncatedJetCoeffs R (N + 1)).symm_apply_apply x]

variable {k S : Type} [CommRing k] [CommRing S] [Algebra k R] [Algebra k S]

/-- A map of test algebras acts coefficient by coefficient on a jet series. -/
theorem truncatedJetSeries_naturality (f : R →ₐ[k] S) (v : Fin (N + 1) → R) :
    AdjoinRoot.mapAlgHom f (X ^ (N + 1)) (X ^ (N + 1)) (by simp)
      (truncatedJetSeries R N v) = truncatedJetSeries S N (f ∘ v) := by
  simp [truncatedJetSeries, Algebra.smul_def, AdjoinRoot.mapAlgHom]

/-- Naturality of the coefficient map, with no nontriviality condition on the base change. -/
theorem truncatedJetCoeffs_naturality (f : R →ₐ[k] S) (x : TruncatedJetRing R N) :
    truncatedJetCoeffs S N (AdjoinRoot.mapAlgHom f (X ^ (N + 1)) (X ^ (N + 1)) (by simp) x) =
      f ∘ truncatedJetCoeffs R N x := by
  apply (truncatedJetCoeffs S N).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  change _ = truncatedJetSeries S N _
  rw [← truncatedJetSeries_naturality, show truncatedJetSeries R N (truncatedJetCoeffs R N x) =
    x from (truncatedJetCoeffs R N).symm_apply_apply x]

end Coefficients

section Matrices

variable (k R : Type) [CommRing k] [CommRing R] [Algebra k R] (N : ℕ)

/-- The true coordinate Hopf algebra of the finite congruence kernel of `SL₂`. -/
abbrev SL2JetKernel :=
  jetKernelHopfAlgebra k (SpecialLinear.coordinateHopfAlgebra k 2) N

/-- Determinant-one matrices over the truncated jet ring that reduce to the identity. -/
abbrev SL2JetMatrix :=
  (Matrix.SpecialLinearGroup.map (truncatedConstantCoeff R N).toRingHom :
    Matrix.SpecialLinearGroup (Fin 2) (TruncatedJetRing R N) →*
      Matrix.SpecialLinearGroup (Fin 2) R).ker

/-- Matrix of a point of the full jet group. -/
def sl2JetAmbientMatrixEquiv :
    WithConv (HopfAlgebra.jetHopfAlgebra k (SpecialLinear.coordinateHopfAlgebra k 2)
      (N + 1) →ₐ[k] R) ≃*
      Matrix.SpecialLinearGroup (Fin 2) (TruncatedJetRing R N) :=
  (HopfAlgebra.jetPointsMulEquiv k _ R (N + 1)).trans
    (SpecialLinear.pointsMulEquiv (R := k) (A := TruncatedJetRing R N) 2)

/-- The ambient jet point equivalence intertwines constant term reduction. -/
theorem sl2JetAmbientMatrixEquiv_constantCoeff
    (f : WithConv (HopfAlgebra.jetHopfAlgebra k (SpecialLinear.coordinateHopfAlgebra k 2)
      (N + 1) →ₐ[k] R)) :
    Matrix.SpecialLinearGroup.map (truncatedConstantCoeff R N).toRingHom
      (sl2JetAmbientMatrixEquiv k R N f) =
    (SpecialLinear.pointsMulEquiv (R := k) (A := R) 2)
      (firstJetPointsEquiv k _ R (jetReductionPoints k _ R N f)) := by
  rw [firstJetPointsEquiv_reduction, SpecialLinear.pointsMulEquiv_mapValue]
  rfl

/-- Points of the scheme-theoretic congruence kernel are exactly the corresponding matrices. -/
def sl2JetMatrixEquiv : (SL2JetKernel k N →ₐ[k] R) ≃ SL2JetMatrix R N :=
  (WithConv.equiv _).symm.trans <| (jetKernelPointsEquiv k _ R N).toEquiv.trans <|
    Equiv.subtypeEquiv (sl2JetAmbientMatrixEquiv k R N).toEquiv fun f ↦ by
      change jetReductionPoints k _ R N f = 1 ↔
        Matrix.SpecialLinearGroup.map (truncatedConstantCoeff R N).toRingHom
          (sl2JetAmbientMatrixEquiv k R N f) = 1
      rw [sl2JetAmbientMatrixEquiv_constantCoeff]
      exact ((firstJetPointsEquiv k (SpecialLinear.coordinateHopfAlgebra k 2) R).trans
        (SpecialLinear.pointsMulEquiv (R := k) (A := R) 2)).injective.eq_iff.symm.trans
          (by rw [map_one]; rfl)

/-- The matrix equivalence is induced by the congruence kernel's inclusion in the full jet. -/
theorem sl2JetMatrixEquiv_val (f : SL2JetKernel k N →ₐ[k] R) :
    (sl2JetMatrixEquiv k R N f).val =
      sl2JetAmbientMatrixEquiv k R N (jetKernelPointsInclusion k _ R N (toConv f)) := by
  change sl2JetAmbientMatrixEquiv k R N (jetKernelPointsEquiv k _ R N (toConv f)).val = _
  rw [jetKernelPointsEquiv_val]

/-- Matrix of the truncation of a congruence-kernel point. -/
theorem sl2JetMatrixEquiv_val_truncation (f : SL2JetKernel k (N + 1) →ₐ[k] R) :
    (sl2JetMatrixEquiv k R N (f.comp (jetKernelTruncation k _ N).toAlgHom)).val =
      Matrix.SpecialLinearGroup.map (truncatedJetDropLast R N).toRingHom
        (sl2JetMatrixEquiv k R (N + 1) f).val := by
  have he : toConv (f.comp (jetKernelTruncation k _ N).toAlgHom) =
      BialgHom.mapDomain (jetKernelTruncation k (SpecialLinear.coordinateHopfAlgebra k 2) N)
        (toConv f) := by
    rw [BialgHom.mapDomain_apply, ofConv_toConv]
  simp only [sl2JetMatrixEquiv_val, he, jetKernelTruncation_points, sl2JetAmbientMatrixEquiv,
    MulEquiv.trans_apply, HopfAlgebra.jetPointsMulEquiv_mapDomain_jetTruncation]
  exact SpecialLinear.pointsMulEquiv_mapValue k 2 _ _

variable {S : Type} [CommRing S] [Algebra k S]

/-- Base change of congruence-kernel points is coefficientwise base change of their matrices. -/
theorem sl2JetMatrixEquiv_val_naturality (φ : R →ₐ[k] S) (f : SL2JetKernel k N →ₐ[k] R) :
    (sl2JetMatrixEquiv k S N (φ.comp f)).val =
      Matrix.SpecialLinearGroup.map
        (AdjoinRoot.mapAlgHom φ (X ^ (N + 1)) (X ^ (N + 1)) (by simp)).toRingHom
        (sl2JetMatrixEquiv k R N f).val := by
  have he : toConv (φ.comp f) = AlgHom.mapValue φ (toConv f) := by
    rw [AlgHom.mapValue_apply, ofConv_toConv]
  simp only [sl2JetMatrixEquiv_val, he, jetKernelPointsInclusion_naturality,
    sl2JetAmbientMatrixEquiv, MulEquiv.trans_apply,
    HopfAlgebra.jetPointsMulEquiv_naturality]
  exact SpecialLinear.pointsMulEquiv_mapValue k 2 _ _

end Matrices

section MatrixCoordinates

variable (R : Type) [CommRing R] (N : ℕ)

/-- The coefficient of degree zero in every matrix entry is the identity entry. -/
theorem sl2JetMatrix_constantCoeff (g : SL2JetMatrix R N) (i j : Fin 2) :
    truncatedConstantCoeff R N (g.val.val i j) = (1 : Matrix (Fin 2) (Fin 2) R) i j :=
  congrArg (fun m : Matrix.SpecialLinearGroup (Fin 2) R ↦ m.val i j) g.property

/-- The three entries that determine a congruence matrix, with its identity offset removed. -/
def sl2JetIndependentEntries {B : Type*} [CommRing B]
    (g : Matrix (Fin 2) (Fin 2) B) (i : Fin 3) : B :=
  ![g 0 0 - 1, g 0 1, g 1 0] i

/-- The three independent entries commute with a coefficient-ring homomorphism. -/
theorem sl2JetIndependentEntries_map {B C : Type*} [CommRing B] [CommRing C]
    (φ : B →+* C) (g : Matrix (Fin 2) (Fin 2) B) (i : Fin 3) :
    sl2JetIndependentEntries (g.map φ) i = φ (sl2JetIndependentEntries g i) := by
  fin_cases i <;> simp [sl2JetIndependentEntries]

/-- The three independent positive-coefficient vectors of a congruence jet. -/
def sl2JetMatrixCoordinates (g : SL2JetMatrix R N) (i : Fin 3) (j : Fin N) : R :=
  truncatedJetCoeffs R N (sl2JetIndependentEntries g.val.val i) j.succ

private theorem truncatedJet_eq_of_coeff_eq {x y : TruncatedJetRing R N}
    (h₀ : truncatedConstantCoeff R N x = truncatedConstantCoeff R N y)
    (h : ∀ j : Fin N, truncatedJetCoeffs R N x j.succ = truncatedJetCoeffs R N y j.succ) :
    x = y := by
  apply (truncatedJetCoeffs R N).injective
  exact funext (Fin.cases (by simpa only [truncatedJetCoeffs_zero] using h₀) h)

private theorem sl2JetMatrix_upper_left_isUnit (g : SL2JetMatrix R N) :
    IsUnit (g.val.val 0 0) := by
  have hz : truncatedConstantCoeff R N (g.val.val 0 0 - 1) = 0 := by
    simp [sl2JetMatrix_constantCoeff]
  simpa only [add_sub_cancel] using
    (isNilpotent_of_truncatedConstantCoeff_eq_zero R N _ hz).isUnit_one_add

/-- The three positive-coefficient vectors determine a congruence jet. -/
theorem sl2JetMatrixCoordinates_injective : Function.Injective (sl2JetMatrixCoordinates R N) := by
  intro g h eq
  have hc (i : Fin 3) (j : Fin N) := congrFun (congrFun eq i) j
  have ha : g.val.val 0 0 = h.val.val 0 0 := by
    have hsub : g.val.val 0 0 - 1 = h.val.val 0 0 - 1 :=
      truncatedJet_eq_of_coeff_eq R N (by simp [sl2JetMatrix_constantCoeff]) (hc 0)
    calc g.val.val 0 0 = (g.val.val 0 0 - 1) + 1 := (sub_add_cancel _ _).symm
      _ = (h.val.val 0 0 - 1) + 1 := congrArg (· + 1) hsub
      _ = h.val.val 0 0 := sub_add_cancel _ _
  have hb : g.val.val 0 1 = h.val.val 0 1 :=
    truncatedJet_eq_of_coeff_eq R N (by rw [sl2JetMatrix_constantCoeff,
      sl2JetMatrix_constantCoeff]) (hc 1)
  have hcc : g.val.val 1 0 = h.val.val 1 0 :=
    truncatedJet_eq_of_coeff_eq R N (by rw [sl2JetMatrix_constantCoeff,
      sl2JetMatrix_constantCoeff]) (hc 2)
  have hg := g.val.property
  have hh := h.val.property
  rw [Matrix.det_fin_two, ha, hb, hcc] at hg
  rw [Matrix.det_fin_two] at hh
  have hd := (sl2JetMatrix_upper_left_isUnit R N h).mul_right_injective
    (show h.val.val 0 0 * g.val.val 1 1 = h.val.val 0 0 * h.val.val 1 1 by
      simpa only [sub_add_cancel] using congrArg (· + h.val.val 0 1 * h.val.val 1 0)
        (hg.trans hh.symm))
  apply Subtype.ext
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j
  · exact ha
  · exact hb
  · exact hcc
  · exact hd

/-- Every triple of coefficient vectors occurs in a congruence jet. -/
theorem sl2JetMatrixCoordinates_surjective : Function.Surjective (sl2JetMatrixCoordinates R N) := by
  intro v
  let s (i : Fin 3) := truncatedJetSeries R N (Fin.cons 0 (v i))
  have hs (i) : truncatedConstantCoeff R N (s i) = 0 :=
    truncatedConstantCoeff_series R N (Fin.cons 0 (v i))
  have ha := (isNilpotent_of_truncatedConstantCoeff_eq_zero R N (s 0) (hs 0)).isUnit_one_add
  obtain ⟨t, ht⟩ := ha.exists_right_inv
  have ht₀ : truncatedConstantCoeff R N t = 1 := by
    have h := congrArg (truncatedConstantCoeff R N) ht
    simpa only [map_mul, map_add, map_one, hs, add_zero, one_mul] using h
  let m : Matrix (Fin 2) (Fin 2) (TruncatedJetRing R N) :=
    !![1 + s 0, s 1; s 2, t * (1 + s 1 * s 2)]
  have hdet : m.det = 1 := by
    rw [Matrix.det_fin_two_of, ← mul_assoc, ht, one_mul, add_sub_cancel_right]
  let g : SL2JetMatrix R N := ⟨⟨m, hdet⟩, by
    apply Subtype.ext
    ext i j
    change truncatedConstantCoeff R N (m i j) = (1 : Matrix (Fin 2) (Fin 2) R) i j
    fin_cases i <;> fin_cases j <;> simp [m, hs, ht₀]⟩
  refine ⟨g, ?_⟩
  have hc (i) : truncatedJetCoeffs R N (s i) = Fin.cons 0 (v i) :=
    (truncatedJetCoeffs R N).apply_symm_apply _
  funext i j
  fin_cases i <;> simp [sl2JetMatrixCoordinates, sl2JetIndependentEntries, g, m, hc]

end MatrixCoordinates

section CoordinateRing

variable (k R : Type) [CommRing k] [CommRing R] [Algebra k R] (N : ℕ)

/-- Coefficient coordinates for a point of the finite `SL₂` congruence kernel. -/
def sl2JetPointCoordinates : (SL2JetKernel k N →ₐ[k] R) ≃ (Fin 3 × Fin N → R) :=
  (sl2JetMatrixEquiv k R N).trans <|
    (Equiv.ofBijective (sl2JetMatrixCoordinates R N)
      ⟨sl2JetMatrixCoordinates_injective R N, sl2JetMatrixCoordinates_surjective R N⟩).trans
        (Equiv.curry (Fin 3) (Fin N) R).symm

variable {S : Type} [CommRing S] [Algebra k S]

/-- Coefficient coordinates commute with arbitrary maps of test algebras. -/
theorem sl2JetPointCoordinates_naturality (φ : R →ₐ[k] S)
    (f : SL2JetKernel k N →ₐ[k] R) (i : Fin 3 × Fin N) :
    sl2JetPointCoordinates k S N (φ.comp f) i = φ (sl2JetPointCoordinates k R N f i) := by
  let ψ := AdjoinRoot.mapAlgHom φ (X ^ (N + 1)) (X ^ (N + 1)) (by simp)
  have he : sl2JetIndependentEntries (sl2JetMatrixEquiv k S N (φ.comp f)).val.val i.1 =
      ψ (sl2JetIndependentEntries (sl2JetMatrixEquiv k R N f).val.val i.1) := by
    rw [sl2JetMatrixEquiv_val_naturality]
    exact sl2JetIndependentEntries_map ψ.toRingHom _ _
  change truncatedJetCoeffs S N _ i.2.succ = φ (truncatedJetCoeffs R N _ i.2.succ)
  rw [he]
  exact congrFun (truncatedJetCoeffs_naturality R N φ _) i.2.succ

/-- Truncation preserves each of the retained coefficient coordinates. -/
theorem sl2JetPointCoordinates_truncation (f : SL2JetKernel k (N + 1) →ₐ[k] R)
    (i : Fin 3 × Fin N) :
    sl2JetPointCoordinates k R N (f.comp (jetKernelTruncation k _ N).toAlgHom) i =
      sl2JetPointCoordinates k R (N + 1) f (i.1, i.2.castSucc) := by
  have he : sl2JetIndependentEntries
      (sl2JetMatrixEquiv k R N (f.comp (jetKernelTruncation k _ N).toAlgHom)).val.val i.1 =
      truncatedJetDropLast R N (sl2JetIndependentEntries
        (sl2JetMatrixEquiv k R (N + 1) f).val.val i.1) := by
    rw [sl2JetMatrixEquiv_val_truncation]
    exact sl2JetIndependentEntries_map (truncatedJetDropLast R N).toRingHom _ _
  change truncatedJetCoeffs R N _ i.2.succ =
    truncatedJetCoeffs R (N + 1) _ i.2.castSucc.succ
  rw [he]
  exact congrFun (truncatedJetCoeffs_dropLast R N _) i.2.succ

/-- The coordinate algebra of the whole finite `SL₂` congruence kernel is polynomial
in three variables at each positive mode. This holds over any commutative base ring. -/
def sl2JetKernelPolynomialEquiv :
    SL2JetKernel k N ≃ₐ[k] MvPolynomial (Fin 3 × Fin N) k := by
  let A := SL2JetKernel k N
  let P := MvPolynomial (Fin 3 × Fin N) k
  let fromPoly : P →ₐ[k] A := MvPolynomial.aeval (sl2JetPointCoordinates k A N (AlgHom.id k A))
  let toPoly : A →ₐ[k] P := (sl2JetPointCoordinates k P N).symm MvPolynomial.X
  refine AlgEquiv.ofAlgHom toPoly fromPoly ?_ ?_
  · apply MvPolynomial.algHom_ext
    intro i
    change toPoly (MvPolynomial.aeval _ (MvPolynomial.X i)) = MvPolynomial.X i
    rw [MvPolynomial.aeval_X, ← sl2JetPointCoordinates_naturality k A N toPoly,
      AlgHom.comp_id]
    exact congrFun ((sl2JetPointCoordinates k P N).apply_symm_apply MvPolynomial.X) i
  · apply (sl2JetPointCoordinates k A N).injective
    funext i
    rw [sl2JetPointCoordinates_naturality k P N]
    have hi := congrFun ((sl2JetPointCoordinates k P N).apply_symm_apply MvPolynomial.X) i
    change sl2JetPointCoordinates k P N toPoly i = MvPolynomial.X i at hi
    rw [hi]
    exact MvPolynomial.aeval_X _ _

/-- A polynomial generator represents the corresponding coefficient of the universal jet. -/
theorem sl2JetKernelPolynomialEquiv_symm_X (i : Fin 3 × Fin N) :
    (sl2JetKernelPolynomialEquiv k N).symm (MvPolynomial.X i) =
      sl2JetPointCoordinates k (SL2JetKernel k N) N (AlgHom.id k _) i := by
  exact MvPolynomial.aeval_X _ _

/-- The actual coordinate truncation carries each generator to the same
coefficient at the next jet level. -/
theorem sl2JetTruncation_polynomialGenerator (i : Fin 3 × Fin N) :
    jetKernelTruncation k (SpecialLinear.coordinateHopfAlgebra k 2) N
      ((sl2JetKernelPolynomialEquiv k N).symm (MvPolynomial.X i)) =
    (sl2JetKernelPolynomialEquiv k (N + 1)).symm (MvPolynomial.X (i.1, i.2.castSucc)) := by
  rw [sl2JetKernelPolynomialEquiv_symm_X, sl2JetKernelPolynomialEquiv_symm_X]
  let φ := (jetKernelTruncation k (SpecialLinear.coordinateHopfAlgebra k 2) N).toAlgHom
  change φ _ = _
  rw [← sl2JetPointCoordinates_naturality k (SL2JetKernel k N) N φ, AlgHom.comp_id]
  simpa only [AlgHom.id_comp] using
    sl2JetPointCoordinates_truncation k (SL2JetKernel k (N + 1)) N (AlgHom.id k _) i

end CoordinateRing
end ExoticS4.ArcGroup.Unipotent
