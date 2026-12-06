module

public import ExoticS4.Lib.ArcGroup.Unipotent.CurrentJets
public import ExoticS4.Lib.ArcGroup.Unipotent.RankTwoJetTangent
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import TauCeti.Algebra.Lie.Sl2.Basic

/-!
# Finite congruence-kernel tangents as positive current jets

For Step B of X Lemma 7.9 (lines 4830–4913), coefficient reduction
identifies the finite current quotient with trace-zero matrices over
the truncated polynomial ring. It identifies reduction to constant
matrices with truncation to the first current jet. Restricting to the
positive currents gives the intrinsic tangent Lie algebra of each
rank-two congruence kernel. In characteristic zero it yields the
absolute finite-level rational/CE comparison with positive currents.
-/

@[expose] public noncomputable section

open scoped TensorProduct
open Polynomial LieAlgebra.SpecialLinear Function TauCeti

namespace ExoticS4.ArcGroup.Unipotent

variable (k : Type) [Field k] (N : ℕ)

local notation "𝔤" => sl (Fin 2) k
local notation "Q" => TruncatedJetRing k N
local notation "Pcut" => (X ^ (N + 1) : k[X])

/-- Reduction of the coefficient polynomials gives the Lie homomorphism to truncated currents. -/
def reduceCurrentCoefficients :
    PolyCurrents k →ₗ⁅k⁆ Q ⊗[k] 𝔤 :=
  LieAlgebra.ExtendScalars.map (AdjoinRoot.mkₐ Pcut) LieHom.id

/-- Reduction acts on the polynomial coefficient of a pure tensor. -/
theorem reduceCurrentCoefficients_tmul (a : k[X]) (z : 𝔤) :
    reduceCurrentCoefficients k N (a ⊗ₜ[k] z) = (AdjoinRoot.mk Pcut a) ⊗ₜ[k] z :=
  rfl

/-- Every truncated current lifts to a polynomial current. -/
theorem reduceCurrentCoefficients_surjective :
    Surjective (reduceCurrentCoefficients k N) :=
  LinearMap.rTensor_surjective 𝔤 (AdjoinRoot.mk_surjective (g := Pcut))

private theorem highCurrents_eq_range :
    highCurrents k (N + 1) =
      LinearMap.range ((LinearMap.mulLeft k Pcut).rTensor 𝔤) := by
  let f := (LinearMap.mulLeft k Pcut).rTensor 𝔤
  change highCurrents k (N + 1) = LinearMap.range f
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨m, z, hm, rfl⟩
    refine ⟨monomial (m - (N + 1)) (1 : k) ⊗ₜ[k] z, ?_⟩
    change ((Pcut * monomial (m - (N + 1)) (1 : k)) ⊗ₜ[k] z) = _
    rw [show Pcut * monomial (m - (N + 1)) (1 : k) = monomial m (1 : k) by
      rw [← monomial_one_right_eq_X_pow, monomial_mul_monomial, one_mul,
        Nat.add_sub_of_le hm]]
  · rintro _ ⟨v, rfl⟩
    refine Submodule.span_induction (p := fun x _ => f x ∈ highCurrents k (N + 1))
      ?_ (by simp) (fun x y _ _ hx hy => by simpa only [map_add] using add_mem hx hy)
      (fun r x _ hx => by
        rw [LinearMap.map_smul]
        exact Submodule.smul_mem _ r hx)
      (by rw [span_modes k]; trivial)
    rintro _ ⟨⟨m, z⟩, rfl⟩
    change ((Pcut * monomial m (1 : k)) ⊗ₜ[k] z) ∈ highCurrents k (N + 1)
    rw [← monomial_one_right_eq_X_pow, monomial_mul_monomial, one_mul]
    exact Submodule.subset_span ⟨N + 1 + m, z, Nat.le_add_right _ _, rfl⟩

/-- The kernel of coefficient reduction is exactly the high-current Lie ideal. -/
theorem reduceCurrentCoefficients_ker :
    (reduceCurrentCoefficients k N).ker = currentJetIdeal k (N + 1) := by
  have h : Exact (LinearMap.mulLeft k Pcut) (AdjoinRoot.mkₐ Pcut).toLinearMap := by
    intro a
    change AdjoinRoot.mk Pcut a = 0 ↔ ∃ b, Pcut * b = a
    rw [AdjoinRoot.mk_eq_zero]
    exact by simp only [dvd_iff_exists_eq_mul_left, mul_comm, eq_comm]
  have h' := rTensor_exact 𝔤 h (AdjoinRoot.mk_surjective (g := Pcut))
  rw [LinearMap.exact_iff, ← highCurrents_eq_range k N] at h'
  apply SetLike.ext
  intro x
  exact (SetLike.ext_iff.mp h' x)

/-- The current jet quotient is the scalar extension of the constant Lie algebra
to the truncated polynomial ring. -/
def currentJetTruncatedEquiv : CurrentJet k (N + 1) ≃ₗ⁅k⁆ Q ⊗[k] 𝔤 := by
  let f := reduceCurrentCoefficients k N
  let I := currentJetIdeal k (N + 1)
  have hker : f.ker = I := reduceCurrentCoefficients_ker k N
  exact LieEquiv.ofBijective (I.liftQ f hker.ge) ⟨
    (I.liftQ_injective_iff f hker.ge).2 hker.le,
    (I.liftQ_surjective_iff f hker.ge).2 (reduceCurrentCoefficients_surjective k N)⟩

/-- The quotient comparison is induced by coefficient reduction. -/
theorem currentJetTruncatedEquiv_mkQ (x : PolyCurrents k) :
    currentJetTruncatedEquiv k N (currentJetProjection k (N + 1) x) =
      reduceCurrentCoefficients k N x := by
  change (currentJetIdeal k (N + 1)).liftQ _ _ ((currentJetIdeal k (N + 1)).mkQ x) = _
  exact LieIdeal.liftQ_apply _ _ _ _

section Matrices

variable (B : Type) [CommRing B] [Algebra k B]

/-- The standard triple determines base change of trace-zero matrices. -/
def sl2BaseChangeLieHom : B ⊗[k] 𝔤 →ₗ⁅B⁆ sl (Fin 2) B := by
  let b := (slFinTwoBasis k).baseChange B
  have hef : ⁅b 0, b 1⁆ = b 2 := by
    simp only [b, Module.Basis.baseChange_apply, LieAlgebra.ExtendScalars.bracket_tmul,
      one_mul, lie_slFinTwoBasis_zero_one]
  have hhe : ⁅b 2, b 0⁆ = (2 : B) • b 0 := by
    simp only [b, Module.Basis.baseChange_apply, LieAlgebra.ExtendScalars.bracket_tmul,
      one_mul, lie_slFinTwoBasis_two_zero, ← TensorProduct.smul_tmul, TensorProduct.smul_tmul']
    simp [Algebra.smul_def, map_ofNat]
  have hhf : ⁅b 2, b 1⁆ = -((2 : B) • b 1) := by
    simp only [b, Module.Basis.baseChange_apply, LieAlgebra.ExtendScalars.bracket_tmul,
      one_mul, lie_slFinTwoBasis_two_one, TensorProduct.tmul_neg, ← TensorProduct.smul_tmul,
      TensorProduct.smul_tmul']
    simp [Algebra.smul_def, map_ofNat]
  exact lieHomOfSl2Basis b hef hhe hhf (slFinTwoBasis B 0) (slFinTwoBasis B 1)
    (slFinTwoBasis B 2) (lie_slFinTwoBasis_zero_one B) (lie_slFinTwoBasis_two_zero B)
    (lie_slFinTwoBasis_two_one B)

/-- The standard basis is carried to the same basis over the coefficient ring. -/
theorem sl2BaseChangeLieHom_basis (i : Fin 3) :
    sl2BaseChangeLieHom k B ((slFinTwoBasis k).baseChange B i) = slFinTwoBasis B i := by
  unfold sl2BaseChangeLieHom
  rw [lieHomOfSl2Basis_apply]
  fin_cases i <;> rfl

/-- Base change of the rank-two trace-zero Lie algebra, with its standard basis. -/
def sl2BaseChangeLieEquiv : B ⊗[k] 𝔤 ≃ₗ⁅B⁆ sl (Fin 2) B := by
  let b := (slFinTwoBasis k).baseChange B
  let f := sl2BaseChangeLieHom k B
  let e := b.repr.trans (slFinTwoBasis B).repr.symm
  have h (i : Fin 3) : f (b i) = e (b i) := by
    rw [sl2BaseChangeLieHom_basis]
    simp only [e, LinearEquiv.trans_apply, Module.Basis.repr_self,
      Module.Basis.repr_symm_single_one]
  exact LieEquiv.ofBijective f (show Bijective f.toLinearMap from
    (show f.toLinearMap = e.toLinearMap from b.ext h).symm ▸ e.bijective)

/-- A pure tensor with a basis vector is the corresponding multiple of the new basis vector. -/
theorem sl2BaseChangeLieEquiv_tmul_basis (a : B) (i : Fin 3) :
    sl2BaseChangeLieEquiv k B (a ⊗ₜ[k] slFinTwoBasis k i) = a • slFinTwoBasis B i := by
  rw [show a ⊗ₜ[k] slFinTwoBasis k i = a • (slFinTwoBasis k).baseChange B i by
    rw [Module.Basis.baseChange_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one], map_smul]
  exact congrArg (a • ·) (sl2BaseChangeLieHom_basis k B i)

/-- The same base change comparison, viewed as a Lie equivalence over the base field. -/
def sl2BaseChangeLieEquivOverBase : B ⊗[k] 𝔤 ≃ₗ⁅k⁆ sl2Over k B :=
  let e := sl2BaseChangeLieEquiv k B
  { toFun := e
    invFun := e.symm
    left_inv := e.left_inv
    right_inv := e.right_inv
    map_add' := e.map_add
    map_smul' := fun c x => by
      apply Subtype.ext
      change (e (c • x) : Matrix (Fin 2) (Fin 2) B) = c • (e x : Matrix (Fin 2) (Fin 2) B)
      have hx : (algebraMap k B c) • x = c • x := IsScalarTower.algebraMap_smul B c x
      calc
        _ = (e ((algebraMap k B c) • x) : Matrix (Fin 2) (Fin 2) B) :=
          congrArg (fun y => (e y : Matrix (Fin 2) (Fin 2) B)) hx.symm
        _ = (algebraMap k B c) • (e x : Matrix (Fin 2) (Fin 2) B) :=
          congrArg Subtype.val (e.map_smul (algebraMap k B c) x)
        _ = _ := IsScalarTower.algebraMap_smul B c _
    map_lie' := fun {x y} => e.map_lie x y }

/-- The finite current quotient identifies with all truncated trace-zero matrices. -/
def currentJetMatrixEquiv : CurrentJet k (N + 1) ≃ₗ⁅k⁆ sl2Over k Q :=
  (currentJetTruncatedEquiv k N).trans (sl2BaseChangeLieEquivOverBase k Q)

/-- The current-jet matrix equivalence sends a basis current to the corresponding
trace-zero basis matrix multiplied by the truncated monomial. -/
theorem currentJetMatrixEquiv_mode (m : ℕ) (i : Fin 3) :
    (currentJetMatrixEquiv k N
      (currentJetProjection k (N + 1) (monomial m (1 : k) ⊗ₜ[k] slFinTwoBasis k i)) :
        Matrix (Fin 2) (Fin 2) Q) =
    AdjoinRoot.root Pcut ^ m • (slFinTwoBasis Q i).val := by
  rw [currentJetMatrixEquiv, LieEquiv.trans_apply, currentJetTruncatedEquiv_mkQ,
    reduceCurrentCoefficients_tmul, monomial_one_right_eq_X_pow, map_pow, AdjoinRoot.mk_X]
  exact congrArg Subtype.val (sl2BaseChangeLieEquiv_tmul_basis k Q _ i)

/-- Positive modes have zero constant term and the zeroth mode is the original basis matrix. -/
theorem currentJetMatrixEquiv_mode_constantCoeff (m : ℕ) (i : Fin 3) :
    (sl2JetMatrixReduction k N (currentJetMatrixEquiv k N
      (currentJetProjection k (N + 1) (monomial m (1 : k) ⊗ₜ[k] slFinTwoBasis k i))) :
        Matrix (Fin 2) (Fin 2) k) =
    if m = 0 then (slFinTwoBasis k i).val else 0 := by
  rw [sl2JetMatrixReduction_apply, currentJetMatrixEquiv_mode]
  have hr : truncatedConstantCoeff k N (AdjoinRoot.root Pcut) = 0 := by
    simp [truncatedConstantCoeff]
  ext a b
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_pow, hr]
  cases m with
  | succ m => simp
  | zero =>
    fin_cases i <;> fin_cases a <;> fin_cases b <;> simp

/-- Reduction of matrix currents to constant matrices agrees with reduction of
the current quotient to the first jet. -/
theorem currentJetMatrixEquiv_truncation (x : CurrentJet k (N + 1)) :
    sl2JetMatrixReduction k N (currentJetMatrixEquiv k N x) =
      sl2JetMatrixReduction k 0
        (currentJetMatrixEquiv k 0
          (currentJetTruncation k (Nat.succ_le_succ (Nat.zero_le N)) x)) := by
  obtain ⟨x, rfl⟩ := (currentJetIdeal k (N + 1)).surjective_mkQ x
  let f := ((sl2JetMatrixReduction k N).comp (currentJetMatrixEquiv k N).toLieHom).comp
    (currentJetProjection k (N + 1))
  let g := ((sl2JetMatrixReduction k 0).comp (currentJetMatrixEquiv k 0).toLieHom).comp
    (currentJetProjection k 1)
  have h : f.toLinearMap = g.toLinearMap := by
    apply LinearMap.ext_on (span_modes k)
    rintro _ ⟨⟨m, z⟩, rfl⟩
    change f (monomial m (1 : k) ⊗ₜ[k] z) = g (monomial m (1 : k) ⊗ₜ[k] z)
    rw [← (slFinTwoBasis k).sum_repr z, TensorProduct.tmul_sum, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [TensorProduct.tmul_smul, map_smul, map_smul]
    congr 1
    apply Subtype.ext
    exact (currentJetMatrixEquiv_mode_constantCoeff k N m i).trans
      (currentJetMatrixEquiv_mode_constantCoeff k 0 m i).symm
  have ht := DFunLike.congr_fun (currentJetTruncation_projection k
    (Nat.succ_le_succ (Nat.zero_le N))) x
  change currentJetTruncation k _ (currentJetProjection k (N + 1) x) = _ at ht
  rw [show (currentJetIdeal k (N + 1)).mkQ x = currentJetProjection k (N + 1) x from rfl, ht]
  exact LinearMap.congr_fun h x

/-- The positive part of the current quotient consists of currents with zero constant term. -/
abbrev PositiveCurrentJet :=
  (currentJetTruncation k (Nat.succ_le_succ (Nat.zero_le N))).ker

/-- The first jet of the matrix Lie algebra retains exactly the constant matrices. -/
theorem sl2JetMatrixReduction_first_injective :
    Injective (sl2JetMatrixReduction k 0) := by
  intro x y h
  apply Subtype.ext
  have hm := congrArg Subtype.val h
  rw [sl2JetMatrixReduction_apply, sl2JetMatrixReduction_apply] at hm
  ext a b
  apply (firstJetConstantCoeffEquiv k).injective
  change truncatedConstantCoeff k 0 _ = truncatedConstantCoeff k 0 _
  exact congrFun (congrFun hm a) b

/-- The positive current and positive matrix jet models agree. -/
def positiveCurrentJetMatrixEquiv :
    PositiveCurrentJet k N ≃ₗ⁅k⁆ PositiveSL2JetMatrices k N := by
  let e := currentJetMatrixEquiv k N
  let P := (PositiveCurrentJet k N).toLieSubalgebra
  let M := (PositiveSL2JetMatrices k N).toLieSubalgebra
  have he (x : CurrentJet k (N + 1)) :
      sl2JetMatrixReduction k N (e x) = 0 ↔ x ∈ P := by
    rw [currentJetMatrixEquiv_truncation]
    change _ ↔ currentJetTruncation k _ x = 0
    constructor
    · intro h
      have hz := (sl2JetMatrixReduction_first_injective k)
        (h.trans ((sl2JetMatrixReduction k 0).map_zero).symm)
      exact (currentJetMatrixEquiv k 0).injective
        (hz.trans ((currentJetMatrixEquiv k 0).map_zero).symm)
    · intro h
      rw [h, map_zero, map_zero]
  refine e.ofSubalgebras P M ?_
  ext y
  constructor
  · intro hy
    rcases (P.mem_map e.toLieHom y).mp hy with ⟨x, hx, rfl⟩
    exact LieHom.mem_ker.mpr ((he x).2 hx)
  · intro hy
    refine (P.mem_map e.toLieHom y).mpr ⟨e.symm y, (he _).1 ?_, e.apply_symm_apply y⟩
    rw [e.apply_symm_apply]
    exact LieHom.mem_ker.mp hy

/-- The finite `SL₂` congruence-kernel tangent is the positive current quotient. -/
def sl2JetKernelLieEquivPositiveCurrent :
    TangentLie k (SL2JetKernel k N) ≃ₗ⁅k⁆ PositiveCurrentJet k N :=
  (sl2JetKernelLieEquivPositiveMatrices k N).trans (positiveCurrentJetMatrixEquiv k N).symm

/-- The finite `PGL₂` congruence-kernel tangent is the positive current quotient. -/
def pgl2JetKernelLieEquivPositiveCurrent [CharZero k] :
    TangentLie k (PGL2JetKernel k N) ≃ₗ⁅k⁆ PositiveCurrentJet k N :=
  (pgl2JetKernelLieEquivPositiveMatrices k N).trans (positiveCurrentJetMatrixEquiv k N).symm

end Matrices

open CategoryTheory
attribute [local instance] Comodule.trivial

/-- Rational cohomology of each finite `SL₂` congruence kernel agrees with
Chevalley–Eilenberg cohomology of the positive current quotient. -/
def sl2JetCohomologyPositiveCurrentIso [CharZero k] (n : ℕ) :
    Comodule.Cohomology.cohomology k (SL2JetKernel k N) k n ≅
      TauCeti.LieModule.Cohomology.cohomology k (PositiveCurrentJet k N)
        (TrivialLieModule k (PositiveCurrentJet k N) k) n :=
  (sl2JetCohomologyCEIso k N n).trans
    (TauCeti.LieModule.Cohomology.cohomologyIso
      (show TangentScalarModule k (SL2JetKernel k N) ≃ₗ[k]
        TrivialLieModule k (PositiveCurrentJet k N) k from LinearEquiv.refl k k)
      (sl2JetKernelLieEquivPositiveCurrent k N).symm (fun _ _ => rfl) n)

/-- Rational cohomology of each finite `PGL₂` congruence kernel agrees with
Chevalley–Eilenberg cohomology of the positive current quotient. -/
def pgl2JetCohomologyPositiveCurrentIso [CharZero k] (n : ℕ) :
    Comodule.Cohomology.cohomology k (PGL2JetKernel k N) k n ≅
      TauCeti.LieModule.Cohomology.cohomology k (PositiveCurrentJet k N)
        (TrivialLieModule k (PositiveCurrentJet k N) k) n :=
  (pgl2JetCohomologyCEIso k N n).trans
    (TauCeti.LieModule.Cohomology.cohomologyIso
      (show TangentScalarModule k (PGL2JetKernel k N) ≃ₗ[k]
        TrivialLieModule k (PositiveCurrentJet k N) k from LinearEquiv.refl k k)
      (pgl2JetKernelLieEquivPositiveCurrent k N).symm (fun _ _ => rfl) n)

end ExoticS4.ArcGroup.Unipotent
