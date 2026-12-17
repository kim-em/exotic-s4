module

public import ExoticS4.Lib.ArcGroup.Reduction.CochainPullback
public import ExoticS4.Lib.ArcGroup.Unipotent.VectorFirst
import Mathlib.RingTheory.HopfAlgebra.Primitive
public import TauCeti.Algebra.HopfAlgebra.Antipode
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Diagonal.Basic

/-! # Reversal and the degree-one gauge on one cuff -/

@[expose] public noncomputable section

namespace ExoticS4.Handles

open CategoryTheory Matrix TauCeti

/-- In the ordered frame, the reflected monodromy is inverse transpose applied to the
inverse monodromy. The reflected gauge is inverse transpose applied to the gauge.
The formulas apply to diagonal matrices over any truncated jet ring (X l.5657–5674). -/
theorem orderedCuff_reversal {R : Type*} [CommRing R] (a g : Rˣ) :
    let D : Rˣ → Matrix.SpecialLinearGroup (Fin 2) R :=
      Matrix.SpecialLinearGroup.diag2nUnit (zero_ne_one (α := Fin 2))
    (((D a)⁻¹)⁻¹).val.transpose = (D a).val ∧
      ((D g)⁻¹).val.transpose = (D g⁻¹).val := by
  simp [Matrix.SpecialLinearGroup.diag2nUnit_inv, Matrix.SpecialLinearGroup.diag2nUnit_coe]

section RationalCohomology

open ArcGroup.Reduction ArcGroup.Unipotent
open scoped TensorProduct

variable (k M : Type) [Field k] [AddCommGroup M] [Module k M]

local notation "O" => SymmetricAlgebra k M
attribute [local instance] Comodule.trivial

/-- In logarithmic coordinates on the positive jet torus, each linear coordinate represents
a degree-one gauge class. The first jet of a single ordered cuff uses `M = k`
(X l.5492–5503). -/
def orderedCuffGaugeEquiv [CharZero k] : M ≃ₗ[k] Comodule.Cohomology.cohomology k O k 1 :=
  (vectorPrimitiveEquiv k M).trans (rationalFirstCohomologyIsoPrimitive k O).toLinearEquiv.symm

/-- Inversion pulls a regular gauge cocycle back to its negative in the
trivial-coefficient Hochschild complex (X l.5670–5674). -/
theorem orderedCuffGauge_reversal (m : M) :
    trivialCochainsMap (TauCeti.HopfAlgebra.antipodeBialgHom (R := k) (A := O)) 1
      (1 ⊗ₜ[k] SymmetricAlgebra.ι k M m) = -(1 ⊗ₜ[k] SymmetricAlgebra.ι k M m) := by
  rw [trivialCochainsMap_succ_tmul _ 0, trivialCochainsMap_zero, LinearMap.id_apply,
    TauCeti.HopfAlgebra.antipodeBialgHom_apply,
    (SymmetricAlgebra.isPrimitiveElem_ι (R := k) m).antipode_eq_neg,
    TensorProduct.tmul_neg]

/-- The first logarithmic coordinate of the positive torus on one ordered cuff gives a
nonzero class in rational cohomology (X l.5498–5503). -/
theorem orderedCuffFirstGauge_ne_zero [CharZero k] : orderedCuffGaugeEquiv k k 1 ≠ 0 :=
  (map_ne_zero_iff _ (orderedCuffGaugeEquiv k k).injective).2 one_ne_zero

end RationalCohomology

end ExoticS4.Handles
