module

public import ExoticS4.Paper.Handles.ProjectiveCuffKernels
import ExoticS4.Paper.Handles.CuffFirstCoefficient
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Unipotent
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Semisimple
import TauCeti.Algebra.AlgebraicGroup.Representation.JordanDecomposition.Naturality
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Diagonal.Basic

/-! # Extracting the first diagonal cuff coefficient by Jordan decomposition -/

public noncomputable section

open CategoryTheory Matrix Polynomial TauCeti TrivSqZeroExt WithConv
open scoped LaurentPolynomial MatrixGroups PowerSeries

namespace ExoticS4.Handles

variable {k : Type} [Field k]

local notation "R₂[" A "]" => AdjoinRoot (X ^ 2 : A[X])
local notation "t₂[" A "]" => AdjoinRoot.root (X ^ 2 : A[X])
local notation "S" => SpecialLinear.coordinateHopfAlgebra k 2
local notation "P" => ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k
local notation "JS" => HopfAlgebra.jetHopfAlgebra k S 2
local notation "JP" => HopfAlgebra.jetHopfAlgebra k P 2

private theorem firstRoot_sq (A : Type) [CommRing A] : t₂[A] ^ 2 = 0 := by
  change AdjoinRoot.mk (X ^ 2 : A[X]) X ^ 2 = 0
  rw [← map_pow, AdjoinRoot.mk_self]

private def firstUnit (A : Type) [CommRing A] : Multiplicative A →* (R₂[A])ˣ where
  toFun d := Units.mkOfMulEqOne
    (1 + t₂[A] * algebraMap A (R₂[A]) d.toAdd)
    (1 - t₂[A] * algebraMap A (R₂[A]) d.toAdd) (by
      calc
        _ = 1 - t₂[A] ^ 2 * (algebraMap A (R₂[A]) d.toAdd) ^ 2 := by ring
        _ = 1 := by rw [firstRoot_sq, zero_mul, sub_zero])
  map_one' := Units.ext (by simp)
  map_mul' d e := Units.ext (by
    change 1 + t₂[A] * algebraMap A (R₂[A]) (d.toAdd + e.toAdd) = _
    rw [map_add]
    change _ = (1 + t₂[A] * algebraMap A (R₂[A]) d.toAdd) *
      (1 + t₂[A] * algebraMap A (R₂[A]) e.toAdd)
    calc
      _ = (1 + t₂[A] * algebraMap A (R₂[A]) d.toAdd) *
          (1 + t₂[A] * algebraMap A (R₂[A]) e.toAdd) -
          t₂[A] ^ 2 * (algebraMap A (R₂[A]) d.toAdd * algebraMap A (R₂[A]) e.toAdd) := by ring
      _ = _ := by rw [firstRoot_sq, zero_mul, sub_zero])

private def diagonalMatrix (A : Type) [CommRing A] : Aˣ →* SL(2, A) where
  toFun := SpecialLinearGroup.diag2nUnit (zero_ne_one (α := Fin 2))
  map_one' := SpecialLinearGroup.diag2nUnit_one _
  map_mul' a b := by
    apply Subtype.ext
    simp [SpecialLinearGroup.diag2nUnit_coe, Matrix.diagonal_mul_diagonal, apply_ite₂, mul_comm]

private def diagonalJet (A : Type) [CommRing A] [Algebra k A] :
    (R₂[A])ˣ →* WithConv (JS →ₐ[k] A) :=
  (ArcGroup.Unipotent.sl2JetAmbientMatrixEquiv k A 1).symm.toMonoidHom.comp (diagonalMatrix _)

private theorem diagonalJet_naturality {A B : Type} [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (φ : A →ₐ[k] B) (u : (R₂[A])ˣ) :
    AlgHom.mapValue φ (diagonalJet A u) =
      diagonalJet B (Units.map (AdjoinRoot.mapAlgHom φ (X ^ 2) (X ^ 2) (by simp)).toRingHom u) := by
  let ψ := AdjoinRoot.mapAlgHom φ (X ^ 2) (X ^ 2) (by simp)
  let eA := ArcGroup.Unipotent.sl2JetAmbientMatrixEquiv k A 1
  let eB := ArcGroup.Unipotent.sl2JetAmbientMatrixEquiv k B 1
  have h (p : WithConv (JS →ₐ[k] A)) : eB (AlgHom.mapValue φ p) =
      SpecialLinearGroup.map ψ.toRingHom (eA p) := by
    simp only [eA, eB, ArcGroup.Unipotent.sl2JetAmbientMatrixEquiv, MulEquiv.trans_apply,
      HopfAlgebra.jetPointsMulEquiv_naturality]
    exact SpecialLinear.pointsMulEquiv_mapValue k 2 ψ _
  apply eB.injective
  rw [h]
  simp only [diagonalJet, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  change SpecialLinearGroup.map ψ.toRingHom (eA (eA.symm _)) = eB (eB.symm _)
  rw [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
  exact SpecialLinearGroup.map_diag2nUnit _ ψ.toRingHom u

private def constantDiagonalPoints :
    HopfAlgebra.pointsFunctor (R := k) (H := LaurentPolynomial k) ⟶
      HopfAlgebra.pointsFunctor (R := k) (H := JS) where
  app A := GrpCat.ofHom ((diagonalJet A).comp
    ((Units.map (algebraMap A (R₂[A])).toMonoidHom).comp
      MultiplicativeGroup.pointsMulEquiv.toMonoidHom))
  naturality {A B} φ := GrpCat.ext fun x => by
    change WithConv (LaurentPolynomial k →ₐ[k] A) at x
    let u := MultiplicativeGroup.pointsMulEquiv x
    change diagonalJet B (Units.map (algebraMap B (R₂[B])).toMonoidHom
      (MultiplicativeGroup.pointsMulEquiv (AlgHom.mapValue φ.hom x))) =
      AlgHom.mapValue φ.hom (diagonalJet A (Units.map (algebraMap A (R₂[A])).toMonoidHom u))
    rw [MultiplicativeGroup.pointsMulEquiv_mapValue, diagonalJet_naturality]
    congr 1
    apply Units.ext
    exact (AdjoinRoot.map_of φ.hom.toRingHom (X ^ 2) (X ^ 2) (by simp) (u : A)).symm

private def firstDiagonalPoints :
    HopfAlgebra.pointsFunctor (R := k) (H := SymmetricAlgebra k k) ⟶
      HopfAlgebra.pointsFunctor (R := k) (H := JS) where
  app A := GrpCat.ofHom ((diagonalJet A).comp
    ((firstUnit A).comp AdditiveGroup.gaPointsMulEquiv.toMonoidHom))
  naturality {A B} φ := GrpCat.ext fun x => by
    change WithConv (SymmetricAlgebra k k →ₐ[k] A) at x
    let d := AdditiveGroup.gaPointsMulEquiv x
    change diagonalJet B (firstUnit B (AdditiveGroup.gaPointsMulEquiv (AlgHom.mapValue φ.hom x))) =
      AlgHom.mapValue φ.hom (diagonalJet A (firstUnit A d))
    rw [AdditiveGroup.gaPointsMulEquiv_mapValue, diagonalJet_naturality]
    congr 1
    apply Units.ext
    let ψ := AdjoinRoot.mapAlgHom φ.hom (X ^ 2) (X ^ 2) (by simp)
    change 1 + t₂[B] * algebraMap B (R₂[B]) (φ.hom d.toAdd) =
      ψ (1 + t₂[A] * algebraMap A (R₂[A]) d.toAdd)
    rw [map_add, map_one, map_mul]
    rw [show ψ (t₂[A]) = t₂[B] from AdjoinRoot.map_root φ.hom.toRingHom _ _ (by simp),
      show ψ (algebraMap A (R₂[A]) d.toAdd) = algebraMap B (R₂[B]) (φ.hom d.toAdd) from
        AdjoinRoot.map_of φ.hom.toRingHom _ _ (by simp) _]

private theorem constantDiagonal_isSemisimple (a : kˣ) :
    HopfAlgebra.IsSemisimplePoint
      (diagonalJet (k := k) k (Units.map (algebraMap k (R₂[k])).toMonoidHom a)) := by
  let α := constantDiagonalPoints (k := k)
  let φ := TauCeti.CommHopfAlgCat.homOfPointsMap
    (H := _root_.CommHopfAlgCat.of k (LaurentPolynomial k)) (K := _root_.CommHopfAlgCat.of k JS) α
  let x : WithConv (LaurentPolynomial k →ₐ[k] k) := MultiplicativeGroup.pointsMulEquiv.symm a
  have e := congrArg (fun η => η.app (CommAlgCat.of k k) x)
    (TauCeti.CommHopfAlgCat.mapPointsFunctor_homOfPointsMap
      (H := _root_.CommHopfAlgCat.of k (LaurentPolynomial k))
      (K := _root_.CommHopfAlgCat.of k JS) α)
  rw [_root_.CommHopfAlgCat.Hom.mapPointsFunctor_app_apply] at e
  have e' : BialgHom.mapDomain φ.hom x = diagonalJet k
      (Units.map (algebraMap k (R₂[k])).toMonoidHom (MultiplicativeGroup.pointsMulEquiv x)) := by
    rw [BialgHom.mapDomain_apply]
    exact e
  rw [show MultiplicativeGroup.pointsMulEquiv x = a from MulEquiv.apply_symm_apply _ _] at e'
  rw [← e']
  exact (MultiplicativeGroup.isSemisimplePoint x).mapDomain φ.hom

private theorem firstDiagonal_isUnipotent (d : k) :
    HopfAlgebra.IsUnipotentPoint
      (diagonalJet (k := k) k (firstUnit k (Multiplicative.ofAdd d))) := by
  let α := firstDiagonalPoints (k := k)
  let φ := TauCeti.CommHopfAlgCat.homOfPointsMap
    (H := _root_.CommHopfAlgCat.of k (SymmetricAlgebra k k)) (K := _root_.CommHopfAlgCat.of k JS) α
  let x : WithConv (SymmetricAlgebra k k →ₐ[k] k) :=
    AdditiveGroup.gaPointsMulEquiv.symm (Multiplicative.ofAdd d)
  have e := congrArg (fun η => η.app (CommAlgCat.of k k) x)
    (TauCeti.CommHopfAlgCat.mapPointsFunctor_homOfPointsMap
      (H := _root_.CommHopfAlgCat.of k (SymmetricAlgebra k k))
      (K := _root_.CommHopfAlgCat.of k JS) α)
  rw [_root_.CommHopfAlgCat.Hom.mapPointsFunctor_app_apply] at e
  have e' : BialgHom.mapDomain φ.hom x =
      diagonalJet k (firstUnit k (AdditiveGroup.gaPointsMulEquiv x)) := by
    rw [BialgHom.mapDomain_apply]
    exact e
  rw [show AdditiveGroup.gaPointsMulEquiv x = Multiplicative.ofAdd d from
    MulEquiv.apply_symm_apply _ _] at e'
  rw [← e']
  exact (AdditiveGroup.isUnipotentPoint k x).mapDomain φ.hom

/-- A constant diagonal, viewed as a point of the first projective jet group
(X l.5620–5635). -/
def cuffFirstConstantDiagonalPoint (a : kˣ) : WithConv (JP →ₐ[k] k) :=
  cuffMatrixJetPoint 2 (SpecialLinearGroup.toPGL
    (SpecialLinearGroup.diag2nUnit (zero_ne_one (α := Fin 2))
      (Units.map (algebraMap k (R₂[k])).toMonoidHom a)))

private theorem map_diagonalJet (u : (R₂[k])ˣ) :
    BialgHom.mapDomain (cuffProjectivization 2) (diagonalJet (k := k) k u) =
      cuffMatrixJetPoint 2 (SpecialLinearGroup.toPGL
        (SpecialLinearGroup.diag2nUnit (zero_ne_one (α := Fin 2)) u)) := by
  rw [cuffProjectivization_matrixPoint 1]
  simp only [diagonalJet, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.apply_symm_apply]
  rfl

private theorem map_firstDiagonalJet (d : k) :
    BialgHom.mapDomain (cuffProjectivization 2)
      (diagonalJet (k := k) k (firstUnit k (Multiplicative.ofAdd d))) =
      cuffFirstDiagonalPoint d := by
  rw [map_diagonalJet, cuffFirstDiagonalPoint]
  congr 2
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [SpecialLinearGroup.diag2nUnit_coe, firstUnit,
    cuffSL2_ofLeading, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, sub_eq_add_neg]
  rfl

/-- In a diagonal frame the normalized first coefficient is the unipotent
Jordan factor. The reduced closure containing the cuff contains this factor
in both characteristic zero and odd characteristic (X l.5620–5635). -/
theorem cuffFirstDiagonal_mem_of_factorization [IsAlgClosed k]
    (U : Subgroup (WithConv (JP →ₐ[k] k))) (a : kˣ) (d : k)
    (h : ∀ x ∈ HopfIdeal.vanishingIdeal U,
      (cuffFirstConstantDiagonalPoint a * cuffFirstDiagonalPoint d).ofConv x = 0) :
    ∀ x ∈ HopfIdeal.vanishingIdeal U, (cuffFirstDiagonalPoint d).ofConv x = 0 := by
  let f := (BialgHom.mapDomain (cuffProjectivization (k := k) 2)).comp (diagonalJet (k := k) k)
  let s := cuffFirstConstantDiagonalPoint a
  let u := cuffFirstDiagonalPoint d
  have hs : f (Units.map (algebraMap k (R₂[k])).toMonoidHom a) = s := map_diagonalJet _
  have hu : f (firstUnit k (Multiplicative.ofAdd d)) = u := map_firstDiagonalJet d
  have hc : Commute s u := by
    rw [← hs, ← hu]
    exact (Commute.all _ _).map f
  have hss : HopfAlgebra.IsSemisimplePoint s := by
    rw [← hs]
    exact (constantDiagonal_isSemisimple a).mapDomain (cuffProjectivization 2)
  have huu : HopfAlgebra.IsUnipotentPoint u := by
    rw [← hu]
    exact (firstDiagonal_isUnipotent d).mapDomain (cuffProjectivization 2)
  have hj := (HopfAlgebra.Point.isSemisimple_isUnipotent_unique k JP k (s * u) s u hc rfl
    ((HopfAlgebra.isSemisimplePoint_def s).mp hss) huu).2
  let H := _root_.CommHopfAlgCat.of k JP
  let I := HopfIdeal.vanishingIdeal U
  let A := CommAlgCat.of k k
  let q := TauCeti.CommHopfAlgCat.liftQuotientPoint H I A (s * u) h
  let π := (_root_.CommHopfAlgCat.mkQuotient H I).hom
  have hq : BialgHom.mapDomain π q = s * u :=
    TauCeti.CommHopfAlgCat.quotientPointsHom_liftQuotientPoint H I A (s * u) h
  have hu' : BialgHom.mapDomain π (HopfAlgebra.Point.unipotentPart k _ k q) = u := by
    rw [← HopfAlgebra.Point.unipotentPart_mapDomain, hq, ← hj]
  intro x hx
  change u.ofConv x = 0
  rw [← hu', BialgHom.mapDomain_apply_apply,
    (_root_.CommHopfAlgCat.mkQuotient_eq_zero_iff H I x).mpr hx, map_zero]

/-- In a diagonal frame, the nonzero first squared trace gives a nonzero
normalized coefficient in the determinant-one factorization (X l.5620–5635). -/
theorem cuffFirstMatrix_factorization (g : SL(2, R₂[k]))
    (h01 : g.val 0 1 = 0) (h10 : g.val 1 0 = 0)
    (htr : (ArcGroup.Unipotent.secondJetCoefficientEquiv k (g.val.trace ^ 2)).snd ≠ 0) :
    ∃ (a : kˣ) (d : k), d ≠ 0 ∧ cuffMatrixJetPoint 2 (SpecialLinearGroup.toPGL g) =
      cuffFirstConstantDiagonalPoint a * cuffFirstDiagonalPoint d := by
  let e := ArcGroup.Unipotent.secondJetCoefficientEquiv k
  have hdet : g.val 0 0 * g.val 1 1 = 1 := by
    simpa only [Matrix.det_fin_two, h01, h10, zero_mul, sub_zero] using g.prop
  let z := Units.mkOfMulEqOne (g.val 0 0) (g.val 1 1) hdet
  let a : kˣ := Units.map ((fstHom k k k).toRingHom.comp e.toRingHom).toMonoidHom z
  let d := (↑a⁻¹ : k) * (e (z : R₂[k])).snd
  have ha : (a : k) = (e (z : R₂[k])).fst := rfl
  have hb : (↑a⁻¹ : k) = (e (g.val 1 1)).fst := rfl
  let G := e.toRingHom.mapMatrix g.val
  have hG : G.map fst = !![(a : k), 0; 0, (↑a⁻¹ : k)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [G, RingHom.mapMatrix_apply, Matrix.map_apply,
      h01, h10, ha, hb, z]
  have hGdet : G.det = 1 := by
    change (e.toRingHom.mapMatrix g.val).det = 1
    rw [← RingHom.map_det, g.prop, map_one]
  have hGtrace : (G.trace ^ 2).snd ≠ 0 := by
    change ((g.val.map e.toRingHom).trace ^ 2).snd ≠ 0
    rw [← AddMonoidHom.map_trace e.toRingHom, ← map_pow]
    exact htr
  obtain ⟨_, hd, he, -⟩ := cuffFirstJet_nonzero_diagonal (Units.mul_inv a) G hG hGdet hGtrace
  have hd' : d ≠ 0 := fun hz => hd (he.symm.trans hz)
  have hg : g = diagonalMatrix _ z := by
    apply Subtype.ext
    change g.val = (SpecialLinearGroup.diag2nUnit (zero_ne_one (α := Fin 2)) z).val
    ext i j
    fin_cases i <;> fin_cases j <;> simp [SpecialLinearGroup.diag2nUnit_coe, h01, h10, z]
    rfl
  have hz : z = Units.map (algebraMap k (R₂[k])).toMonoidHom a *
      firstUnit k (Multiplicative.ofAdd d) := by
    apply Units.ext
    apply e.injective
    have hc (x : k) : e (algebraMap k (R₂[k]) x) = algebraMap k (DualNumber k) x := e.commutes x
    have ht : e (t₂[k]) = DualNumber.eps := ArcGroup.Unipotent.secondJetCoefficientEquiv_root k
    change e (z : R₂[k]) = e (algebraMap k (R₂[k]) (a : k) *
      (1 + t₂[k] * algebraMap k (R₂[k]) d))
    rw [map_mul, map_add, map_one, map_mul, ht, hc, hc]
    apply TrivSqZeroExt.ext
    · have hf : (algebraMap k (DualNumber k) (a : k)).fst = (a : k) := rfl
      simpa [hf] using ha.symm
    · have hf (v : k) : (algebraMap k (DualNumber k) v).fst = v := rfl
      have hs (v : k) : (algebraMap k (DualNumber k) v).snd = 0 := rfl
      simp [d, ← mul_assoc, hf, hs, a.ne_zero]
  refine ⟨a, d, hd', ?_⟩
  rw [hg, hz, map_mul, map_mul, map_mul, ← map_firstDiagonalJet, map_diagonalJet]
  rfl

/-- Constant density and a marked first cuff with a nonzero normalized diagonal
coefficient suffice for density at every order (X l.5615–5637). The factored
first cuff is supplied in the frame of the pair. -/
theorem cuffPairDense_of_factoredFirstCuff [IsAlgClosed k] (h₂ : (2 : k) ≠ 0)
    (a b : PGL(Fin 2, k⟦X⟧))
    (constant : ∀ x : HopfAlgebra.jetHopfAlgebra k P 1,
      (∀ g ∈ cuffMatrixJetPair 1 a b, g.ofConv x = 0) → x = 0)
    (a₀ : kˣ) (d : k) (hd : d ≠ 0)
    (h : cuffFirstConstantDiagonalPoint a₀ * cuffFirstDiagonalPoint d ∈ cuffMatrixJetPair 2 a b) :
    Annular.DefectRealization.CuffPairDense
      (cuffMatrixArcPoint a).ofConv (cuffMatrixArcPoint b).ofConv := by
  refine cuffPairDense_of_matrixKernels a b constant (cuffMatrixKernels_of_diagonal h₂
    a b constant d hd (cuffFirstDiagonal_mem_of_factorization _ a₀ d ?_))
  intro x hx
  exact (HopfIdeal.mem_vanishingIdeal _ x).mp hx ⟨_, h⟩

/-- The projective cuff pair is dense on the rational arc group when its
constant reductions are dense and it contains a diagonalized first cuff with
nonzero first squared trace (X l.5615–5637). -/
theorem cuffPairDense_of_diagonalFirstCuff [IsAlgClosed k] (h₂ : (2 : k) ≠ 0)
    (a b : PGL(Fin 2, k⟦X⟧))
    (constant : ∀ x : HopfAlgebra.jetHopfAlgebra k P 1,
      (∀ g ∈ cuffMatrixJetPair 1 a b, g.ofConv x = 0) → x = 0)
    (g : SL(2, R₂[k])) (h01 : g.val 0 1 = 0) (h10 : g.val 1 0 = 0)
    (htr : (ArcGroup.Unipotent.secondJetCoefficientEquiv k (g.val.trace ^ 2)).snd ≠ 0)
    (hg : cuffMatrixJetPoint 2 (SpecialLinearGroup.toPGL g) ∈ cuffMatrixJetPair 2 a b) :
    Annular.DefectRealization.CuffPairDense
      (cuffMatrixArcPoint a).ofConv (cuffMatrixArcPoint b).ofConv := by
  obtain ⟨u, d, hd, he⟩ := cuffFirstMatrix_factorization g h01 h10 htr
  exact cuffPairDense_of_factoredFirstCuff h₂ a b constant u d hd (he ▸ hg)

end ExoticS4.Handles
