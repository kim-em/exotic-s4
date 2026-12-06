module

import ExoticS4.Paper.Characters.PinSlice
public import ExoticS4.Paper.Characters.PinTraceCharts
public import TauCeti.FieldTheory.FunctionField.ConstantField
import TauCeti.FieldTheory.FunctionField.AffineModel.IntegralClosure
import TauCeti.RingTheory.IntegralClosure.MvPolynomial
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.FieldTheory.TranscendentalSeparable
import TauCeti.FieldTheory.Separable.Regular

/-!
# The normalized affine model of a pin slice

In X l.1523–1529 the full field of constants is used for the residue model.
After slicing, extend the constants again to the exact constants of the curve.
Normalization still permits evaluation of the original pin coordinates.
-/

@[expose] public section

namespace ExoticS4.Characters.Marking

open Polynomial TauCeti
open scoped nonZeroDivisors IntermediateField TensorProduct

/-- The slice over its exact finite field of constants is geometrically integral
(X l.1523–1529). This also applies to its common principal open in the function
field. -/
theorem isDomain_pinSlice_baseChange {B C F E : Type*} [Field B] [Finite B]
    [CommRing C] [Algebra B C] [Field F] [Algebra B F] [Field E] [Algebra B E]
    (hF : IsFunctionField B F) (hex : IsIntegrallyClosedIn B F)
    (incl : C →ₐ[B] F) (hincl : Function.Injective incl) : IsDomain (C ⊗[B] E) := by
  have : Algebra.EssFiniteType B F := hF.essFiniteType
  have : Algebra.IsGeometricallyReduced B F := isGeometricallyReduced_of_isSeparablyGenerated
  have : IsDomain (F ⊗[B] E) := isDomain_tensorProduct_of_isGeometricallyReduced hex E
  let e := Algebra.TensorProduct.map incl (AlgHom.id B E)
  have he : Function.Injective e :=
    TensorProduct.map_injective_of_flat_flat _ _ hincl Function.injective_id
  exact he.isDomain e

private theorem functionField_of_finite_polynomial {k D F : Type*} [Field k]
    [CommRing D] [IsDomain D] [Algebra k D] [Algebra.FiniteType k D]
    [Field F] [Algebra k F] [Algebra D F] [IsScalarTower k D F] [IsFractionRing D F]
    (j : k[X] →ₐ[k] D) (hj : Function.Injective j) (hfin : j.Finite) : IsFunctionField k F := by
  let : Algebra k[X] D := j.toRingHom.toAlgebra
  let e := (IsScalarTower.toAlgHom k D F).comp j
  let : Algebra k[X] F := e.toRingHom.toAlgebra
  have : IsScalarTower k[X] D F := .of_algebraMap_eq' rfl
  have : IsScalarTower k k[X] F := .of_algebraMap_eq fun a ↦ (e.commutes a).symm
  have : Module.IsTorsionFree k[X] F := Module.isTorsionFree_iff_algebraMap_injective.mpr
    ((IsFractionRing.injective D F).comp hj)
  have : Algebra.IsIntegral k[X] D := ⟨hfin.to_isIntegral⟩
  have : Algebra.IsAlgebraic k[X] F := (IsFractionRing.isAlgebraic_iff' k[X] D F).mp inferInstance
  have : Algebra.EssFiniteType D F := Algebra.EssFiniteType.of_isLocalization F D⁰
  have : Algebra.EssFiniteType k F := Algebra.EssFiniteType.comp k D F
  apply isFunctionField_iff_trdeg_eq_one.mpr
  have h := lift_trdeg_add_eq k k[X] F
  rw [Polynomial.trdeg_of_isDomain, trdeg_eq_zero (R := k[X]) (A := F),
    Cardinal.lift_one, Cardinal.lift_zero, add_zero] at h
  exact Cardinal.lift_eq_one.mp h.symm

/-- Normalize the affine line in the field of the slice over its full field of constants.
This chart contains the original affine slice algebra (X l.1523–1529). -/
noncomputable abbrev pinSliceModel (k F : Type*) [Field k] [Field F] [Algebra k F] (t : F) :=
  integralClosure (Algebra.adjoin (algebraicClosure k F) {t}) F

private theorem normalized_slice_model {k D F : Type*} [Field k] [Finite k]
    [CommRing D] [IsDomain D] [Algebra k D] [Algebra.FiniteType k D]
    [Field F] [Algebra k F] [Algebra D F] [IsScalarTower k D F] [IsFractionRing D F]
    (j : k[X] →ₐ[k] D) (hj : Function.Injective j) (hfin : j.Finite) :
    let B := algebraicClosure k F
    let C := pinSliceModel k F (algebraMap D F (j X))
    Finite B ∧ IsFunctionField B F ∧ IsIntegrallyClosedIn B F ∧
      Algebra.FiniteType B C ∧ IsFractionRing C F ∧ IsIntegrallyClosed C ∧
      ∃ l : D →ₐ[k] C, ∀ d, (l d : F) = algebraMap D F d := by
  let e := IsScalarTower.toAlgHom k D F
  let t := e (j X)
  let B := algebraicClosure k F
  let R := Algebra.adjoin B ({t} : Set F)
  let C := pinSliceModel k F t
  have hkF : IsFunctionField k F := functionField_of_finite_polynomial j hj hfin
  have hBF : IsFunctionField B F := hkF.algebraicClosure
  have : FiniteDimensional k B := hkF.finiteDimensional_algebraicClosure
  have hB : Finite B := Module.finite_of_finite k
  have hkt : Transcendental k t := transcendental_iff_injective.mpr <| by
    rw [show (aeval t : k[X] →ₐ[k] F) = e.comp j from Polynomial.algHom_ext (aeval_X t)]
    exact (IsFractionRing.injective D F).comp hj
  have hBt : Transcendental B t := hkt.extendScalars B
  have : FiniteDimensional B⟮t⟯ F := hBF.finiteDimensional_adjoin hBt
  have hCtype : Algebra.FiniteType B C := finiteType_integralClosure_adjoin
  have hCfrac : IsFractionRing C F := isFractionRing_integralClosure_adjoin hBF hBt
  have hCDedekind : IsDedekindDomain C := isDedekindDomain_integralClosure_adjoin hBF t
  have hCnormal : IsIntegrallyClosed C := hCDedekind.toIsDedekindRing.toIsIntegralClosure
  refine ⟨hB, hBF, inferInstance, hCtype, hCfrac, hCnormal, ?_⟩
  let r : R := ⟨t, Algebra.subset_adjoin (Set.mem_singleton t)⟩
  let jR : k[X] →ₐ[k] R := aeval r
  let : Algebra k[X] R := jR.toRingHom.toAlgebra
  let : Algebra k[X] D := j.toRingHom.toAlgebra
  let : Algebra k[X] F := (e.comp j).toRingHom.toAlgebra
  have : IsScalarTower k[X] D F := .of_algebraMap_eq' rfl
  have hRF : IsScalarTower k[X] R F := .of_algebraMap_eq' (congrArg AlgHom.toRingHom
    (show e.comp j = (IsScalarTower.toAlgHom k R F).comp jR from
      Polynomial.algHom_ext (by
        change t = IsScalarTower.toAlgHom k R F ((aeval r) X)
        rw [aeval_X]
        rfl)))
  have hmem (d : D) : algebraMap D F d ∈ C :=
    (show IsIntegral k[X] d from hfin.to_isIntegral d).algebraMap.tower_top
  let l : D →ₐ[k] C := e.codRestrict (C.restrictScalars k) hmem
  exact ⟨l, fun _ ↦ rfl⟩

set_option maxHeartbeats 800000 in
-- The normalized subalgebra carries several nested scalar towers.
private theorem normalized_slice_with_charts {k D F ι : Type*} [Field k] [Finite k]
    [CommRing D] [IsDomain D] [Algebra k D] [Algebra.FiniteType k D]
    [Field F] [Algebra k F] [Algebra D F] [IsScalarTower k D F] [IsFractionRing D F]
    [Finite ι] (j : k[X] →ₐ[k] D) (hj : Function.Injective j) (hfin : j.Finite)
    (f : ι → D) (hf : ∀ i, Transcendental k (f i)) :
    let B := algebraicClosure k F
    let C := pinSliceModel k F (algebraMap D F (j X))
    Finite B ∧ IsFunctionField B F ∧ IsIntegrallyClosedIn B F ∧
      Algebra.FiniteType B C ∧ IsFractionRing C F ∧ IsIntegrallyClosed C ∧
      ∃ (l : D →ₐ[k] C) (s : C), s ≠ 0 ∧ (∀ i, Transcendental B (l (f i))) ∧
        ∀ i, Nonempty (PinTraceChart B s (l (f i))) := by
  let e := IsScalarTower.toAlgHom k D F
  let B := algebraicClosure k F
  let C := pinSliceModel k F (e (j X))
  obtain ⟨hB, hF, hex, hCtype, hCfrac, hnormal, l, hl⟩ :=
    normalized_slice_model (F := F) j hj hfin
  have htraceC (i : ι) : Transcendental B (l (f i)) := by
    have ht : Transcendental k (e (f i)) :=
      fun h ↦ hf i ((isAlgebraic_algHom_iff e (IsFractionRing.injective D F)).mp h)
    intro h
    have ha : IsAlgebraic B (l (f i) : F) := IsAlgebraic.algHom (C.restrictScalars B).val h
    rw [hl] at ha
    exact ht.extendScalars B ha
  let : CommRing C := C.toCommRing
  let : Algebra B C := C.algebra' (R' := B)
  let : Algebra.FiniteType B C := hCtype
  let incl : C →ₐ[B] F := (C.restrictScalars B).val
  obtain ⟨s, hs, hcharts⟩ := exists_pin_trace_charts hF incl Subtype.val_injective
    (fun i ↦ l (f i)) htraceC
  exact ⟨hB, hF, hex, hCtype, hCfrac, hnormal, l, s, hs, htraceC, hcharts⟩

/-- Simultaneous slicing, normalization over the exact constants, and a common
open with one finite free chart for each of the specified traces (X l.1523–1545,
1567–1590). The map `σ` allows evaluation of the entire opened residue model. -/
theorem exists_normalized_pin_slice {k A ι : Type*} [Field k] [Finite k]
    [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A]
    [Finite ι] [Nonempty ι] (f : ι → A) (hf : ∀ i, Transcendental k (f i)) :
    ∃ (Q : Ideal A) (_hQ : Q.IsPrime) (j : k[X] →ₐ[k] A ⧸ Q),
      let B := algebraicClosure k (FractionRing (A ⧸ Q))
      let C := pinSliceModel k (FractionRing (A ⧸ Q)) (algebraMap _ _ (j X))
      Function.Injective j ∧ j.Finite ∧ Finite B ∧
      IsFunctionField B (FractionRing (A ⧸ Q)) ∧
      IsIntegrallyClosedIn B (FractionRing (A ⧸ Q)) ∧ Algebra.FiniteType B C ∧
      IsFractionRing C (FractionRing (A ⧸ Q)) ∧ IsIntegrallyClosed C ∧
      ∃ (σ : A →ₐ[k] C) (s : C), s ≠ 0 ∧
        (∀ i, Transcendental B (σ (f i))) ∧
        ∀ i, Nonempty (PinTraceChart B s (σ (f i))) := by
  obtain ⟨Q, hQ, j, hj, hfin, htrace⟩ := exists_pin_slice f hf
  obtain ⟨hB, hF, hex, hCtype, hCfrac, hnormal, l, s, hs, htraceC, hcharts⟩ :=
    normalized_slice_with_charts (F := FractionRing (A ⧸ Q)) j hj hfin
      (fun i ↦ Ideal.Quotient.mkₐ k Q (f i)) htrace
  let F := FractionRing (A ⧸ Q)
  let C := pinSliceModel k F (algebraMap _ _ (j X))
  let : CommRing C := C.toCommRing
  let : Algebra k C := (C.restrictScalars k).algebra
  let σ : A →ₐ[k] C := l.comp (Ideal.Quotient.mkₐ k Q)
  exact ⟨Q, hQ, j, hj, hfin, hB, hF, hex, hCtype, hCfrac, hnormal,
    σ, s, hs, htraceC, hcharts⟩

end ExoticS4.Characters.Marking
