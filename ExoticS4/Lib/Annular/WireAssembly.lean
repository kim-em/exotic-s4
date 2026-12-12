module

public import ExoticS4.Lib.ArcGroup.Jg
public import ExoticS4.Lib.ArcGroup.Unipotent.LowDegree
public import ExoticS4.Lib.ArcGroup.Unipotent.SL2JetCoordinates
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Yoneda
public import TauCeti.Algebra.Coalgebra.Convolution

/-!
# Assembling the forward wire representation

For the affine group reconstructed from the marked heart, X lines 4355–4374
first construct the moving matrices over the finite colour algebras. The
coordinate maps for those actions commute with reduction. This constructs a
formal representation before the comparison with the arc group has an inverse.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti WithConv Matrix PowerSeries
open scoped TensorProduct

namespace ExoticS4.Annular

variable (k H : Type) [Field k] [CommRing H] [_root_.HopfAlgebra k H]

/-- The universal finite-order matrices over the coordinate algebra of the
source group, with their group law and reduction maps (X lines 4355–4367).
Level one is the residue representation and level zero is the trivial jet. -/
structure FiniteWireActions where
  /-- The finite action at order `n`. -/
  atOrder : ∀ n, HopfAlgebra.jetHopfAlgebra k (GeneralLinear.coordinateHopfAlgebra k 2) n →ₐc[k] H
  reduce : ∀ n, (atOrder (n + 1)).comp (HopfAlgebra.jetTruncation k _ n) = atOrder n

namespace FiniteWireActions

variable {k H} (W : FiniteWireActions k H)

local notation "GL₂" => GeneralLinear.coordinateHopfAlgebra k 2

/-- The forward map on coordinate algebras, assembled from all finite
representations (X lines 4365–4367). -/
def coordinates : HopfAlgebra.positiveLoopHopfAlgebra k GL₂ →ₐc[k] H :=
  DirectLimit.Bialgebra.lift _ W.atOrder (fun i j h => by
    induction j, h using Nat.le_induction with
    | base => simp
    | succ j h ih => rw [BialgHom.natLERec_succ _ h, ← BialgHom.comp_assoc, W.reduce, ih])

/-- Restriction of the assembled map recovers the specified finite action. -/
theorem coordinates_atOrder (n : ℕ) :
    W.coordinates.comp (DirectLimit.Bialgebra.of _ _ n) = W.atOrder n :=
  DirectLimit.Bialgebra.lift_comp_of ..

/-- The actual invertible matrix over an arbitrary coefficient algebra. -/
def matrix (A : Type) [CommRing A] [Algebra k A] :
    WithConv (H →ₐ[k] A) →* GL (Fin 2) A⟦X⟧ :=
  (GeneralLinear.pointsMulEquiv (R := k) 2).toMonoidHom.comp <|
    (HopfAlgebra.positiveLoopPointsMulEquiv k GL₂ A).toMonoidHom.comp
      (BialgHom.mapDomain W.coordinates)

/-- Coefficient-algebra maps act entrywise on the assembled wire. -/
theorem matrix_natural {A B : Type} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    (φ : A →ₐ[k] B) (x : WithConv (H →ₐ[k] A)) :
    W.matrix B (AlgHom.mapValue φ x) =
      GeneralLinearGroup.map (PowerSeries.map φ.toRingHom) (W.matrix A x) := by
  simp only [matrix, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  rw [← MonoidHom.comp_apply, BialgHom.mapValue_mapDomain, MonoidHom.comp_apply,
    HopfAlgebra.positiveLoopPointsMulEquiv_naturality, GeneralLinear.pointsMulEquiv_mapValue]
  rfl

/-- Before the determinant calculation, the finite truncation of the actual
matrix is the action on the corresponding colour algebra (X lines 4365–4367). -/
theorem matrix_jet (A : Type) [CommRing A] [Algebra k A] (n : ℕ) (x : WithConv (H →ₐ[k] A)) :
    GeneralLinearGroup.map (jet A n).toRingHom (W.matrix A x) =
      GeneralLinear.pointsMulEquiv 2 (HopfAlgebra.jetPointsMulEquiv k GL₂ A n
        (BialgHom.mapDomain (W.atOrder n) x)) := by
  let f := BialgHom.mapDomain W.coordinates x
  change GeneralLinearGroup.map ((jet A n).restrictScalars k).toRingHom
    (GeneralLinear.pointsMulEquiv 2 (HopfAlgebra.positiveLoopPointsMulEquiv k GL₂ A f)) = _
  erw [← GeneralLinear.pointsMulEquiv_mapValue 2 ((jet A n).restrictScalars k),
    ← HopfAlgebra.jetPointsMulEquiv_jetProjection,
    HopfAlgebra.jetProjection_positiveLoopPointsMulEquiv]
  dsimp only [f]
  rw [← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp, coordinates_atOrder]

/-- Divide the universal wire determinant by its constant determinant, still
as a multiplicative character on all coefficient-algebra points. -/
def determinantRatio (A : Type) [CommRing A] [Algebra k A] :
    WithConv (H →ₐ[k] A) →* A⟦X⟧ˣ :=
  let d := GeneralLinearGroup.det.comp (W.matrix A)
  d / (Units.map ((C.comp constantCoeff : A⟦X⟧ →+* A⟦X⟧).toMonoidHom)).comp d

/-- Evaluation of the normalized determinant at the residue is one. -/
theorem determinantRatio_constant (A : Type) [CommRing A] [Algebra k A] (x : WithConv (H →ₐ[k] A)) :
    constantCoeff (W.determinantRatio A x : A⟦X⟧) = 1 := by
  let d := GeneralLinearGroup.det (W.matrix A x)
  change constantCoeff ((d : A⟦X⟧) * C (constantCoeff (↑d⁻¹ : A⟦X⟧))) = 1
  rw [map_mul, constantCoeff_C, ← map_mul, Units.mul_inv, map_one]

/-- The normalized determinant commutes with arbitrary change of coefficients. -/
theorem determinantRatio_natural {A B : Type} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    (φ : A →ₐ[k] B) (x : WithConv (H →ₐ[k] A)) :
    PowerSeries.map φ.toRingHom (W.determinantRatio A x : A⟦X⟧) =
      (W.determinantRatio B (AlgHom.mapValue φ x) : B⟦X⟧) := by
  let d := GeneralLinearGroup.det (W.matrix A x)
  let d' := GeneralLinearGroup.det (W.matrix B (AlgHom.mapValue φ x))
  have hd : Units.map (PowerSeries.map φ.toRingHom).toMonoidHom d = d' := by
    apply Units.ext
    dsimp only [d, d']
    rw [matrix_natural]
    exact
      (RingHom.map_det (PowerSeries.map φ.toRingHom) (W.matrix A x).val)
  change PowerSeries.map φ.toRingHom ((d : A⟦X⟧) * C (constantCoeff (↑d⁻¹ : A⟦X⟧))) =
    (d' : B⟦X⟧) * C (constantCoeff (↑d'⁻¹ : B⟦X⟧))
  rw [← hd, map_mul, PowerSeries.map_C,
    ← map_inv (Units.map (PowerSeries.map φ.toRingHom).toMonoidHom) d]
  simp only [Units.coe_map]
  change _ = PowerSeries.map φ.toRingHom (d : A⟦X⟧) *
    C (constantCoeff (PowerSeries.map φ.toRingHom (↑d⁻¹ : A⟦X⟧)))
  exact congrArg (fun b => PowerSeries.map φ.toRingHom (d : A⟦X⟧) * C b)
    (by simpa only [coeff_zero_eq_constantCoeff] using (coeff_map φ.toRingHom 0 (↑d⁻¹ : A⟦X⟧)).symm)

/-- The normalized determinant evaluated at the universal point. -/
def universalRatio : H⟦X⟧ := W.determinantRatio H (toConv (AlgHom.id k H))

/-- Every evaluation of the normalized determinant is pulled back from the
same series of regular functions, even on nonreduced algebras. -/
theorem universalRatio_eval {A : Type} [CommRing A] [Algebra k A] (x : H →ₐ[k] A) :
    PowerSeries.map x.toRingHom W.universalRatio = (W.determinantRatio A (toConv x) : A⟦X⟧) := by
  simpa only [universalRatio, AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_id] using
    W.determinantRatio_natural x (toConv (AlgHom.id k H))

/-- Multiplicativity on the universal pair of points gives the coproduct
equation for the normalized determinant (X lines 4367–4370). -/
theorem universalRatio_comul :
    PowerSeries.map (Bialgebra.comulAlgHom k H).toRingHom W.universalRatio =
      PowerSeries.map (Algebra.TensorProduct.includeLeft (R := k) (S := k)
        (A := H) (B := H)).toRingHom W.universalRatio *
      PowerSeries.map (Algebra.TensorProduct.includeRight (R := k)
        (A := H) (B := H)).toRingHom W.universalRatio := by
  rw [universalRatio_eval, universalRatio_eval, universalRatio_eval,
    TauCeti.Bialgebra.comulPoint_eq_include_mul, map_mul, Units.val_mul]

/-- If all smaller positive coefficients vanish, the next coefficient is a
primitive function on the reconstructed group (X lines 4367–4369). -/
theorem ratio_primitive_of_lower {n : ℕ} (hn : n ≠ 0)
    (lower : ∀ i, 0 < i → i < n → coeff i W.universalRatio = 0) :
    Bialgebra.IsPrimitiveElem k (coeff n W.universalRatio) := by
  apply Bialgebra.isPrimitiveElem_iff_comul_eq_tmul_add_tmul.mpr
  have h := congrArg (coeff n) W.universalRatio_comul
  rw [coeff_mul_of_ne_zero _ _ hn, Finset.sum_eq_zero] at h
  · have h0 : coeff 0 W.universalRatio = 1 := (coeff_zero_eq_constantCoeff_apply _).trans
      (W.determinantRatio_constant H (toConv (AlgHom.id k H)))
    simpa only [← coeff_zero_eq_constantCoeff, coeff_map, h0, map_one, one_mul, mul_one,
      add_zero, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Bialgebra.comulAlgHom_apply,
      Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply] using h
  · intro i hi
    rw [coeff_map, lower i (Finset.mem_Ioo.mp hi).1 (Finset.mem_Ioo.mp hi).2, map_zero, zero_mul]

/-- Vanishing of first *rational* cohomology forces the entire normalized
determinant to be one (X lines 4367–4370). -/
theorem universalRatio_eq_one (h₁ : Subsingleton (ArcGroup.rationalCohomology k H 1)) :
    W.universalRatio = 1 := by
  let e := (ArcGroup.Unipotent.rationalFirstCohomologyIsoPrimitive k H).toLinearEquiv
  let : Subsingleton (ArcGroup.Unipotent.PrimitiveFunctions k H) :=
    e.symm.injective.subsingleton
  have vanish (n : ℕ) : n ≠ 0 → coeff n W.universalRatio = 0 := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      let p : ArcGroup.Unipotent.PrimitiveFunctions k H :=
        ⟨_, W.ratio_primitive_of_lower hn fun i hi hlt => ih i hlt hi.ne'⟩
      exact congrArg Subtype.val (Subsingleton.elim p 0)
  exact PowerSeries.ext fun n => by
    cases n with
    | zero => simpa only [universalRatio, coeff_zero_eq_constantCoeff, map_one] using
        W.determinantRatio_constant H (toConv (AlgHom.id k H))
    | succ n => simpa only [coeff_one, ite_eq_right (Nat.succ_ne_zero n)] using
        (vanish (n + 1) (Nat.succ_ne_zero n))

/-- The wire lands in the constant-determinant subgroup over every test
algebra, using only the finite actions and the rational cohomology of their
source (X lines 4365–4374). -/
theorem matrix_mem_constDet (h₁ : Subsingleton (ArcGroup.rationalCohomology k H 1))
    (A : Type) [CommRing A] [Algebra k A] (x : WithConv (H →ₐ[k] A)) :
    W.matrix A x ∈ ArcGroup.constDetSubgroup A := by
  let d := GeneralLinearGroup.det (W.matrix A x)
  have h := W.universalRatio_eval x.ofConv
  rw [universalRatio_eq_one _ h₁, map_one, toConv_ofConv] at h
  have hu : W.determinantRatio A x = 1 := Units.ext h.symm
  change d / Units.map (C.comp constantCoeff).toMonoidHom d = 1 at hu
  exact ArcGroup.mem_constDetSubgroup.mpr
    ⟨Units.map constantCoeff.toMonoidHom d, congrArg Units.val (div_eq_one.mp hu).symm⟩

/-- The forward wire homomorphism of group functors. This construction precedes
the Iwahori and kernel arguments of X lines 4746–4826. -/
def forward (h₁ : Subsingleton (ArcGroup.rationalCohomology k H 1)) :
    HopfAlgebra.pointsFunctor (R := k) (H := H) ⟶ ArcGroup.Jg k where
  app A := GrpCat.ofHom ((W.matrix A).codRestrict (ArcGroup.constDetSubgroup A)
    (W.matrix_mem_constDet h₁ A))
  naturality {A B} φ := by
    ext x : 2
    exact Subtype.ext (W.matrix_natural φ.hom x)

end FiniteWireActions
open ArcGroup.Unipotent

/-- The matrix handoff from the marked cut: the order-(s+1) action on two
compatible generators of the free moving core. The reduction at s=0 gives
the marked straight core (X lines 4355–4367, 4406–4435). -/
structure MovingCoreMatrices where
  /-- The moving-core matrix action at truncation order `s` over the coefficient algebra `A`. -/
  action : ∀ (s : ℕ) (A : CommAlgCat k),
    WithConv (H →ₐ[k] A) →* GL (Fin 2) (TruncatedJetRing A s)
  baseChange : ∀ (s : ℕ) {A B : CommAlgCat k} (φ : A ⟶ B) (x : WithConv (H →ₐ[k] A)),
    action s B (AlgHom.mapValue φ.hom x) = GeneralLinearGroup.map
      (AdjoinRoot.mapAlgHom φ.hom (Polynomial.X ^ (s + 1)) (Polynomial.X ^ (s + 1))
        (by simp)).toRingHom (action s A x)
  reduction : ∀ (s : ℕ) (A : CommAlgCat k) (x : WithConv (H →ₐ[k] A)),
    GeneralLinearGroup.map (truncatedJetDropLast A s).toRingHom (action (s + 1) A x) =
      action s A x

namespace MovingCoreMatrices

variable {k H} (M : MovingCoreMatrices k H)
local notation "GL₂" => GeneralLinear.coordinateHopfAlgebra k 2
local notation "J" => HopfAlgebra.jetHopfAlgebra k GL₂

/-- Identify points of the positive-order jet group with actual matrices
on the moving core (X lines 4363–4367). -/
def readMatrix (s : ℕ) (A : CommAlgCat k) :
    WithConv (J (s + 1) →ₐ[k] A) ≃* GL (Fin 2) (TruncatedJetRing A s) :=
  (HopfAlgebra.jetPointsMulEquiv k GL₂ A (s + 1)).trans (GeneralLinear.pointsMulEquiv 2)

omit H in
theorem readMatrix_natural (s : ℕ) {A B : CommAlgCat k} (φ : A ⟶ B)
    (z : WithConv (J (s + 1) →ₐ[k] A)) :
    readMatrix s B (AlgHom.mapValue φ.hom z) = GeneralLinearGroup.map
      (AdjoinRoot.mapAlgHom φ.hom (Polynomial.X ^ (s + 1)) (Polynomial.X ^ (s + 1))
        (by simp)).toRingHom (readMatrix s A z) := by
  rw [readMatrix, MulEquiv.trans_apply, HopfAlgebra.jetPointsMulEquiv_naturality,
    GeneralLinear.pointsMulEquiv_mapValue]
  rfl

omit H in
theorem readMatrix_reduce (s : ℕ) (A : CommAlgCat k) (z : WithConv (J (s + 2) →ₐ[k] A)) :
    readMatrix s A (BialgHom.mapDomain (HopfAlgebra.jetTruncation k GL₂ (s + 1)) z) =
      GeneralLinearGroup.map (truncatedJetDropLast A s).toRingHom (readMatrix (s + 1) A z) := by
  rw [readMatrix, MulEquiv.trans_apply, HopfAlgebra.jetPointsMulEquiv_mapDomain_jetTruncation,
    GeneralLinear.pointsMulEquiv_mapValue]
  rfl

/-- Regard the measured rank-two matrices as a natural map to the finite jet group. -/
def points (s : ℕ) : HopfAlgebra.pointsFunctor (R := k) (H := H) ⟶
    HopfAlgebra.pointsFunctor (R := k) (H := J (s + 1)) where
  app A := GrpCat.ofHom ((readMatrix s A).symm.toMonoidHom.comp (M.action s A))
  naturality {A B} φ := by
    ext x : 2
    apply (readMatrix s B).injective
    change readMatrix s B ((readMatrix s B).symm (M.action s B (AlgHom.mapValue φ.hom x))) =
      readMatrix s B (AlgHom.mapValue φ.hom ((readMatrix s A).symm (M.action s A x)))
    rw [readMatrix_natural, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
    exact M.baseChange s φ x

/-- The coordinate morphism representing the action on a finite moving core. -/
def coordinate (s : ℕ) : J (s + 1) →ₐc[k] H :=
  (TauCeti.CommHopfAlgCat.homOfPointsMap (H := _root_.CommHopfAlgCat.of k H)
    (K := _root_.CommHopfAlgCat.of k (J (s + 1))) (M.points s)).hom

theorem coordinate_eval (s : ℕ) (A : CommAlgCat k) (x : WithConv (H →ₐ[k] A)) :
    BialgHom.mapDomain (M.coordinate s) x = (readMatrix s A).symm (M.action s A x) :=
  congrArg (fun η => η.app A x) (TauCeti.CommHopfAlgCat.mapPointsFunctor_homOfPointsMap
    (H := _root_.CommHopfAlgCat.of k H) (K := _root_.CommHopfAlgCat.of k (J (s + 1)))
    (M.points s))

theorem coordinate_reduce (s : ℕ) :
    (M.coordinate (s + 1)).comp (HopfAlgebra.jetTruncation k GL₂ (s + 1)) = M.coordinate s := by
  let A := CommAlgCat.of k H
  let x := toConv (AlgHom.id k H)
  have h : BialgHom.mapDomain (HopfAlgebra.jetTruncation k GL₂ (s + 1))
      (BialgHom.mapDomain (M.coordinate (s + 1)) x) = BialgHom.mapDomain (M.coordinate s) x := by
    apply (readMatrix s A).injective
    rw [readMatrix_reduce, M.coordinate_eval (s + 1) A, M.coordinate_eval s A,
      MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
    exact M.reduction s A x
  apply BialgHom.ext
  intro t
  simpa only [BialgHom.mapDomain_apply, x, ofConv_toConv, AlgHom.id_comp, AlgHom.comp_apply,
    BialgHom.comp_apply, BialgHom.coe_toAlgHom] using congrArg (fun z => z.ofConv t) h

/-- Recover all the finite coordinate maps and their compatibility from the
actual actions on two marked generators (X lines 4365–4367). -/
def toFinite : FiniteWireActions k H where
  atOrder
    | 0 => (M.coordinate 0).comp (HopfAlgebra.jetTruncation k GL₂ 0)
    | n + 1 => M.coordinate n
  reduce n := by cases n with
    | zero => rfl
    | succ n => exact M.coordinate_reduce n

/-- Each finite action obtained from the marked cut is exactly the corresponding
jet of the constructed forward wire (X lines 4365–4374). -/
theorem forward_jet (h₁ : Subsingleton (ArcGroup.rationalCohomology k H 1))
    (s : ℕ) (A : CommAlgCat k) (x : WithConv (H →ₐ[k] A)) :
    GeneralLinearGroup.map (jet A (s + 1)).toRingHom ((M.toFinite.forward h₁).app A x).val =
      M.action s A x := by
  change GeneralLinearGroup.map _ (M.toFinite.matrix A x) = _
  rw [FiniteWireActions.matrix_jet]
  change readMatrix s A (BialgHom.mapDomain (M.coordinate s) x) = _
  rw [M.coordinate_eval, MulEquiv.apply_symm_apply]

/-- The coefficient basis of the finite colour algebra recovers precisely the
power-series coefficients below its order (X lines 4355–4367). -/
theorem jet_coefficients (A : Type) [CommRing A] (s : ℕ) (v : A⟦X⟧) :
    truncatedJetCoeffs A s (jet A (s + 1) v) = fun m => coeff m.val v := by
  apply (truncatedJetCoeffs A s).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  rw [jet_apply]
  change AdjoinRoot.mk (Polynomial.X ^ (s + 1)) (trunc (s + 1) v) =
    ∑ m : Fin (s + 1), coeff m.val v •
      AdjoinRoot.root (Polynomial.X ^ (s + 1) : Polynomial A) ^ m.val
  rw [trunc_apply, Nat.Ico_zero_eq_range, map_sum, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C,
    AdjoinRoot.mk_X, Algebra.smul_def, AdjoinRoot.algebraMap_eq]

/-- On the translated generator uⁿeⱼ, the coefficient of uᵐeᵢ is the
(m−n)-th coefficient of the forward wire when n≤m, and zero otherwise.
This is the matrix action used in the C9 heart interface (X lines 4363–4367). -/
theorem forward_basis_entry (h₁ : Subsingleton (ArcGroup.rationalCohomology k H 1))
    (s : ℕ) (A : CommAlgCat k) (x : WithConv (H →ₐ[k] A)) (i j : Fin 2)
    (m n : Fin (s + 1)) :
    truncatedJetCoeffs A s ((M.action s A x).val i j * AdjoinRoot.root _ ^ n.val) m =
      if n.val ≤ m.val then
        coeff (m.val - n.val) (((M.toFinite.forward h₁).app A x).val.val i j) else 0 := by
  have h := congrArg (fun g => g.val i j) (M.forward_jet h₁ s A x)
  change jet A (s + 1) _ = (M.action s A x).val i j at h
  rw [← h, ← jet_X, ← map_pow, ← map_mul, jet_coefficients]
  exact coeff_mul_X_pow' _ _ _

/-- The finite measurements characterize the forward morphism over every
coefficient algebra, including nonreduced ones (X lines 4365–4374). -/
theorem forward_unique (h₁ : Subsingleton (ArcGroup.rationalCohomology k H 1))
    (f : HopfAlgebra.pointsFunctor (R := k) (H := H) ⟶ ArcGroup.Jg k)
    (reads : ∀ (s : ℕ) (A : CommAlgCat k) (x : WithConv (H →ₐ[k] A)),
      GeneralLinearGroup.map (jet A (s + 1)).toRingHom (f.app A x).val = M.action s A x) :
    f = M.toFinite.forward h₁ := by
  ext A : 3
  apply MonoidHom.ext
  intro x
  apply Subtype.ext
  apply Units.ext
  apply Matrix.ext
  intro i j
  apply PowerSeries.ext
  intro n
  have h := (reads n A x).trans (M.forward_jet h₁ n A x).symm
  exact PowerSeries.jet_eq_jet_iff.mp (congrArg (fun g => g.val i j) h) n (Nat.lt_succ_self n)

end MovingCoreMatrices
end ExoticS4.Annular
