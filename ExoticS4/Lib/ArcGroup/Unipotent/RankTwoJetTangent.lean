module

public import ExoticS4.Lib.ArcGroup.Unipotent.WeilTangent
public import ExoticS4.Lib.ArcGroup.Unipotent.PGL2JetComparison
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Tangent.Basic

/-!
# Rank-two congruence-kernel matrix Lie algebras

The intrinsic tangent Lie algebras of the finite rank-two congruence
kernels identify with the trace-zero matrices over the truncated
polynomial ring whose entries vanish at zero.
-/

@[expose] public noncomputable section

open TauCeti LieAlgebra.SpecialLinear

namespace ExoticS4.ArcGroup.Unipotent

attribute [local instance 100] LieRing.ofAssociativeRing

section MatrixModel

variable (R : Type) [CommRing R] (N : ℕ)

local notation "Q" => TruncatedJetRing R N
local notation "H" => SpecialLinear.coordinateHopfAlgebra R 2
local notation "D⟮" B "⟯" => Derivation R H (Bialgebra.CounitAlgebra R H B)

/-- Trace-zero matrices over a coefficient algebra, with the base-ring Lie structure. -/
def sl2Over (B : Type) [CommRing B] [Algebra R B] :
    LieSubalgebra R (Matrix (Fin 2) (Fin 2) B) where
  __ := (sl (Fin 2) B).toSubmodule.restrictScalars R
  lie_mem' := fun hx hy => (sl (Fin 2) B).lie_mem hx hy

/-- The special-linear tangent matrix equivalence with scalars restricted to the base ring. -/
def sl2TangentCoeffEquiv (B : Type) [CommRing B] [Algebra R B] :
    D⟮B⟯ ≃ₗ⁅R⁆ sl2Over R B :=
  let e := SpecialLinear.tangentLieEquivSl (R := R) (B := B) 2
  { toFun := e
    invFun := e.symm
    left_inv := e.left_inv
    right_inv := e.right_inv
    map_add' := e.map_add
    map_smul' := fun r d ↦ by
      apply Subtype.ext
      have hd : (algebraMap R B r) • d = (r • d : D⟮B⟯) :=
        IsScalarTower.algebraMap_smul B r d
      change (e (r • d) : Matrix (Fin 2) (Fin 2) B) =
        r • (e d : Matrix (Fin 2) (Fin 2) B)
      calc
        _ = (e ((algebraMap R B r) • d) : Matrix (Fin 2) (Fin 2) B) :=
          congrArg (fun z => (e z : Matrix (Fin 2) (Fin 2) B)) hd.symm
        _ = (algebraMap R B r) • (e d : Matrix (Fin 2) (Fin 2) B) :=
          congrArg Subtype.val (e.map_smul (algebraMap R B r) d)
        _ = _ := IsScalarTower.algebraMap_smul B r _
    map_lie' := fun {x y} ↦ e.map_lie x y }

private theorem sl2TangentCoeffEquiv_coe (B : Type) [CommRing B] [Algebra R B] (d : D⟮B⟯) :
    (sl2TangentCoeffEquiv R B d : Matrix (Fin 2) (Fin 2) B) =
      (SpecialLinear.tangentMatrix 2 d : Matrix (Fin 2) (Fin 2) B) := by
  change (SpecialLinear.tangentLieEquivSl 2 d : Matrix (Fin 2) (Fin 2) B) = _
  rw [SpecialLinear.tangentLieEquivSl_apply]

/-- Coefficient evaluation for trace-zero matrices. -/
def sl2JetMatrixReduction : sl2Over R Q →ₗ⁅R⁆ sl2Over R R :=
  (sl2TangentCoeffEquiv R R).toLieHom.comp <|
    (Derivation.lieMapValue (A := H) ((truncatedConstantCoeff R N).restrictScalars R)).comp
      (sl2TangentCoeffEquiv R Q).symm.toLieHom

/-- The trace-zero matrix reduction is the entrywise constant coefficient. -/
theorem sl2JetMatrixReduction_apply (x : sl2Over R Q) :
    (sl2JetMatrixReduction R N x : Matrix (Fin 2) (Fin 2) R) =
      (x : Matrix (Fin 2) (Fin 2) Q).map (truncatedConstantCoeff R N) := by
  let e := sl2TangentCoeffEquiv R Q
  simp only [sl2JetMatrixReduction, LieHom.comp_apply, LieEquiv.coe_toLieHom]
  have hv : Derivation.lieMapValue (A := H) ((truncatedConstantCoeff R N).restrictScalars R)
      (e.symm x) = Derivation.mapValue ((truncatedConstantCoeff R N).restrictScalars R)
        (e.symm x) := by
    ext a
    simp only [Derivation.lieMapValue_apply, Derivation.mapValue_apply]
    rfl
  change (sl2TangentCoeffEquiv R R
    (Derivation.lieMapValue (A := H) ((truncatedConstantCoeff R N).restrictScalars R) (e.symm x)) :
    Matrix (Fin 2) (Fin 2) R) = _
  rw [sl2TangentCoeffEquiv_coe, hv, SpecialLinear.tangentMatrix_mapValue_coe,
    ← sl2TangentCoeffEquiv_coe]
  change ((e (e.symm x) : sl2Over R Q) : Matrix (Fin 2) (Fin 2) Q).map _ = _
  rw [e.apply_symm_apply]
  rfl

/-- The Lie algebra of positive truncated trace-zero matrix currents. -/
abbrev PositiveSL2JetMatrices := (sl2JetMatrixReduction R N).ker

/-- The actual finite special-linear congruence-kernel tangent algebra is the
positive truncated trace-zero matrix Lie algebra. -/
def sl2JetKernelLieEquivPositiveMatrices :
    TangentLie R (SL2JetKernel R N) ≃ₗ⁅R⁆ PositiveSL2JetMatrices R N := by
  let reduction := Derivation.lieMapValue (A := H)
    ((truncatedConstantCoeff R N).restrictScalars R)
  let e := sl2TangentCoeffEquiv R Q
  have he (x : D⟮Q⟯) :
      sl2JetMatrixReduction R N (e x) = 0 ↔ reduction x = 0 := by
    change sl2TangentCoeffEquiv R R (reduction (e.symm (e x))) = 0 ↔ _
    rw [e.symm_apply_apply, ← (sl2TangentCoeffEquiv R R).map_zero]
    exact (sl2TangentCoeffEquiv R R).injective.eq_iff
  let source := reduction.ker.toLieSubalgebra
  let target := (sl2JetMatrixReduction R N).ker.toLieSubalgebra
  refine (jetKernelTangentPositiveEquiv R H N).trans (e.ofSubalgebras source target ?_)
  ext y
  constructor
  · intro hy
    rcases (source.mem_map e.toLieHom y).mp hy with ⟨x, hx, rfl⟩
    exact LieHom.mem_ker.mpr ((he x).mpr (LieHom.mem_ker.mp hx))
  · intro hy
    refine (source.mem_map e.toLieHom y).mpr ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    apply LieHom.mem_ker.mpr
    apply (he (e.symm y)).mp
    rw [e.apply_symm_apply]
    exact LieHom.mem_ker.mp hy

end MatrixModel

section PGL

variable (k : Type) [Field k] [CharZero k] (N : ℕ)

/-- The actual finite projective congruence-kernel tangent algebra is the same
positive truncated trace-zero matrix Lie algebra. -/
def pgl2JetKernelLieEquivPositiveMatrices :
    TangentLie k (PGL2JetKernel k N) ≃ₗ⁅k⁆ PositiveSL2JetMatrices k N := by
  let e := pgl2JetKernelEquivSL2 k N
  let f := derivationCompLieHom (B := k) e.symm.toBialgHom
  let g := derivationCompLieHom (B := k) e.toBialgHom
  have h₁ : Function.LeftInverse g f := by
    intro d
    change (g.comp f) d = d
    rw [show g.comp f = LieHom.id from by
      dsimp only [g, f]
      rw [← derivationCompLieHom_comp, e.symm_comp, derivationCompLieHom_id]]
    rfl
  have h₂ : Function.RightInverse g f := by
    intro d
    change (f.comp g) d = d
    rw [show f.comp g = LieHom.id from by
      dsimp only [f, g]
      rw [← derivationCompLieHom_comp, e.comp_symm, derivationCompLieHom_id]]
    rfl
  exact (LieEquiv.ofBijective f ⟨h₁.injective, h₂.surjective⟩).trans
    (sl2JetKernelLieEquivPositiveMatrices k N)

end PGL

end ExoticS4.ArcGroup.Unipotent
