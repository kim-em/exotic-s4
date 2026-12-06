module

public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Algebra.Polynomial.FieldDivision
public import TauCeti.FieldTheory.FunctionField.Basic
import TauCeti.FieldTheory.RatFunc.Transcendental

/-!
# Finite trace charts on the pin slice

A trace in X l.1539–1545 gives a finite free chart after clearing the denominators
of a finite set of affine generators. All charts are read on one common open.
-/

@[expose] public section

namespace ExoticS4.Characters.Marking

open Polynomial TauCeti

private theorem exists_trace_chart {B A : Type*} [Field B] [CommRing A]
    [Algebra B A] [Algebra.FiniteType B A] {f : A} (hf : Transcendental B f)
    (halg : letI := (aeval f : B[X] →ₐ[B] A).toRingHom.toAlgebra
      Algebra.IsAlgebraic B[X] A) :
    ∃ (C : Subalgebra B A) (z : C) (d : A), (z : A) = f ∧ d ≠ 0 ∧
      (aeval z : B[X] →ₐ[B] C).Finite ∧
      ∀ {E : Type*} [Field E] [Algebra B E] {x y : A →ₐ[B] E},
        x d ≠ 0 → x.comp C.val = y.comp C.val → x = y := by
  let a : B[X] →ₐ[B] A := aeval f
  let : Algebra B[X] A := a.toRingHom.toAlgebra
  let : IsScalarTower B B[X] A := .of_algebraMap_eq fun b ↦ (a.commutes b).symm
  obtain ⟨s, hs⟩ := (Algebra.FiniteType.out (R := B) (A := A))
  obtain ⟨p, hp, hscaled⟩ := Algebra.IsAlgebraic.exists_integral_multiples B[X] s
  let C' := Algebra.adjoin B[X] ((p • ·) '' (s : Set A))
  let C := C'.restrictScalars B
  let z : C := algebraMap B[X] C' X
  have hz : (z : A) = f := aeval_X f
  have hfin : Module.Finite B[X] C' := Algebra.finite_adjoin_of_finite_of_isIntegral
    (s.finite_toSet.image _) (by rintro _ ⟨b, hb, rfl⟩; exact hscaled b hb)
  have heq : (aeval z : B[X] →ₐ[B] C) = IsScalarTower.toAlgHom B B[X] C' :=
    Polynomial.algHom_ext (aeval_X z)
  have hinj : Function.Injective a := transcendental_iff_injective.mp hf
  refine ⟨C, z, a p, hz, fun h ↦ hp (hinj (h.trans a.map_zero.symm)), ?_, ?_⟩
  · rw [heq]
    exact (RingHom.finite_algebraMap (A := B[X]) (B := C')).mpr hfin
  · intro E _ _ x y hx hxy
    apply AlgHom.ext_of_adjoin_eq_top hs
    intro b hb
    have hd : x (a p) = y (a p) := by
      have h : a p ∈ C' := C'.algebraMap_mem p
      exact DFunLike.congr_fun hxy (⟨a p, h⟩ : C)
    have hdb : p • b ∈ C' := Algebra.subset_adjoin (Set.mem_image_of_mem _ hb)
    have h := DFunLike.congr_fun hxy (⟨p • b, hdb⟩ : C)
    change x (a p * b) = y (a p * b) at h
    exact mul_left_cancel₀ hx (by simpa only [map_mul, ← hd] using h)

private theorem algebraic_over_trace {B A F : Type*} [Field B] [CommRing A]
    [Algebra B A] [Field F] [Algebra B F] (hF : IsFunctionField B F)
    (e : A →ₐ[B] F) (he : Function.Injective e) {f : A}
    (hf : Transcendental B f) :
    letI := (aeval f : B[X] →ₐ[B] A).toRingHom.toAlgebra
    Algebra.IsAlgebraic B[X] A := by
  let : Algebra B[X] A := (aeval f : B[X] →ₐ[B] A).toRingHom.toAlgebra
  let u := e f
  have hu : Transcendental B u := fun h ↦ hf ((isAlgebraic_algHom_iff e he).mp h)
  let : Algebra B[X] F := (aeval u : B[X] →ₐ[B] F).toRingHom.toAlgebra
  let e' : A →ₐ[B[X]] F :=
    { e.toRingHom with
      commutes' := fun p ↦ (DFunLike.congr_fun (Polynomial.aeval_algHom e f) p).symm }
  have : IsScalarTower B B[X] F := .of_algebraMap_eq fun _ ↦ (aeval u).commutes _ |>.symm
  have : FaithfulSMul B[X] F :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (transcendental_iff_injective.mp hu)
  let : Algebra (RatFunc B) F := RatFunc.liftAlgebra B F
  have : IsScalarTower B[X] (RatFunc B) F := RatFunc.isScalarTower_liftAlgebra B F
  have : FiniteDimensional (RatFunc B) F := by
    have := hF.finiteDimensional_adjoin hu
    change @Module.Finite (RatFunc B) F _ _ (RatFunc.liftAlgebra B F).toModule
    rw [← ratFuncAlgebraOfTranscendental_eq_liftAlgebra hu (aeval_X u)]
    exact finiteDimensional_ratFuncAlgebraOfTranscendental hu
  have hAlg : Algebra.IsAlgebraic B[X] F :=
    (IsFractionRing.comap_isAlgebraic_iff (A := B[X]) (K := RatFunc B) (C := F)).mpr inferInstance
  exact ⟨fun x ↦ (isAlgebraic_algHom_iff e' he).mp (hAlg.isAlgebraic (e x))⟩

/-- A chart for a trace of the slice open `D(s)` from X l.1539–1545. Points of
`D(s)` can be restricted to the chart without identifying distinct evaluations. -/
structure PinTraceChart (B : Type*) {A : Type*} [Field B] [CommRing A] [Algebra B A]
    (s f : A) where
  /-- The finite subalgebra generated over the trace by the scaled affine generators. -/
  ring : Subalgebra B A
  /-- The element to which the polynomial variable maps. -/
  coordinate : ring
  coordinate_eq : (coordinate : A) = f
  finite_free : letI := (aeval coordinate : B[X] →ₐ[B] ring).toRingHom.toAlgebra
    Module.Finite B[X] ring ∧ Module.Free B[X] ring
  restrict_injective : ∀ {E : Type*} [Field E] [Algebra B E],
    Function.Injective (fun x : Localization.Away s →ₐ[B] E ↦
      x.comp ((IsScalarTower.toAlgHom B A (Localization.Away s)).comp ring.val))

/-- The finite trace charts for X l.1539–1545 admit one common principal open.
For each trace, its chart has the specified coordinate over `B[X]` and restriction
from the common open to that chart is injective on points over any field. -/
theorem exists_pin_trace_charts {B A F ι : Type*} [Field B] [CommRing A] [IsDomain A]
    [Algebra B A] [Algebra.FiniteType B A] [Finite ι]
    [Field F] [Algebra B F] (hF : IsFunctionField B F)
    (e : A →ₐ[B] F) (he : Function.Injective e)
    (trace : ι → A) (htrans : ∀ i, Transcendental B (trace i)) :
    ∃ s : A, s ≠ 0 ∧ ∀ i, Nonempty (PinTraceChart B s (trace i)) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  choose C z d hz hd hfinite hrestrict using
    fun i ↦ exists_trace_chart (htrans i) (algebraic_over_trace hF e he (htrans i))
  let s := ∏ i, d i
  refine ⟨s, Finset.prod_ne_zero_iff.mpr fun i _ ↦ hd i, fun i ↦ ⟨⟨C i, z i, hz i, ?_, ?_⟩⟩⟩
  · let : Algebra B[X] (C i) := (aeval (z i) : B[X] →ₐ[B] C i).toRingHom.toAlgebra
    have htrans' : Transcendental B (z i) := by
      exact fun h ↦ htrans i (hz i ▸ h.algHom (C i).val)
    have : Module.IsTorsionFree B[X] (C i) :=
      Module.isTorsionFree_iff_algebraMap_injective.mpr (transcendental_iff_injective.mp htrans')
    have : Module.Finite B[X] (C i) := hfinite i
    exact ⟨inferInstance, inferInstance⟩
  · intro E _ _ x y hxy
    let j := IsScalarTower.toAlgHom B A (Localization.Away s)
    have hsx : (x.comp j) s ≠ 0 := ((IsLocalization.Away.algebraMap_isUnit s).map x).ne_zero
    have hdx : (x.comp j) (d i) ≠ 0 := by
      change (x.comp j) (∏ i, d i) ≠ 0 at hsx
      rw [map_prod] at hsx
      exact Finset.prod_ne_zero_iff.mp hsx i (Finset.mem_univ i)
    have hxyA : x.comp j = y.comp j := hrestrict i hdx hxy
    apply AlgHom.toRingHom_injective
    exact IsLocalization.ringHom_ext (.powers s) (congrArg AlgHom.toRingHom hxyA)

end ExoticS4.Characters.Marking
