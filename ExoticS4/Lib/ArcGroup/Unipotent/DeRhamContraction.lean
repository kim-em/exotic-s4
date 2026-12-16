module

public import TauCeti.RingTheory.Kaehler.DeRham.LieDerivative
public import TauCeti.RingTheory.Kaehler.DeRham.Polynomial
public import TauCeti.LinearAlgebra.ExteriorAlgebra.Derivation.Basic
import Mathlib.Tactic.NoncommRing

/-!
# Contraction of the algebraic de Rham complex

For the characteristic-zero comparison route to X Lemma 7.9 (lines 4830–4913),
construct interior multiplication on the actual algebraic de Rham complex.
Cartan's formula supplies the homotopy needed for the polynomial resolution.
This file does not assume or assert the rational/CE comparison.
-/

@[expose] public section

noncomputable section

open CliffordAlgebra TauCeti.KaehlerDeRham
open TauCeti.ExteriorAlgebra (algebraMap_mem_restrictScalarsIntegerGrading_zero involute_of_mem_restrictScalarsIntegerGrading mem_restrictScalarsIntegerGrading_iff restrictScalarsIntegerGrading restrictScalarsIntegerGrading_of_neg)

namespace ExoticS4.ArcGroup.Unipotent

variable {k S : Type*} [CommRing k] [CommRing S] [Algebra k S]

/-- Interior multiplication by a vector field on the algebraic de Rham algebra. -/
def deRhamContraction (δ : Derivation k S S) :
    Module.End k (ExteriorAlgebra S Ω[S⁄k]) :=
  ExteriorAlgebra.liftTwistedDerivation
    (involute (Q := (0 : QuadraticForm S Ω[S⁄k])))
    (0 : Derivation k S (ExteriorAlgebra S Ω[S⁄k]))
    (fun _ _ ↦ by simp)
    (((Algebra.linearMap S (ExteriorAlgebra S Ω[S⁄k])).comp
      δ.liftKaehlerDifferential).restrictScalars k)
    (fun _ _ ↦ by simp [Algebra.smul_def])
    (fun ω ↦ by simp [Algebra.commutes])

/-- Contraction annihilates functions. -/
@[simp] theorem deRhamContraction_algebraMap (δ : Derivation k S S) (s : S) :
    deRhamContraction δ (algebraMap S (ExteriorAlgebra S Ω[S⁄k]) s) = 0 := by
  simp [deRhamContraction]

/-- Contraction of a Kähler one-form lifts the derivation. -/
@[simp] theorem deRhamContraction_ι (δ : Derivation k S S) (ω : Ω[S⁄k]) :
    deRhamContraction δ (ExteriorAlgebra.ι S ω) =
      algebraMap S (ExteriorAlgebra S Ω[S⁄k]) (δ.liftKaehlerDifferential ω) := by
  simp [deRhamContraction]

/-- Contraction of an exact one-form is the value of the vector field. -/
theorem deRhamContraction_ι_D (δ : Derivation k S S) (s : S) :
    deRhamContraction δ (ExteriorAlgebra.ι S (KaehlerDifferential.D k S s)) =
      algebraMap S (ExteriorAlgebra S Ω[S⁄k]) (δ s) := by
  simp [deRhamContraction]

/-- Interior multiplication satisfies the odd Leibniz rule in every degree. -/
theorem deRhamContraction_mul (δ : Derivation k S S)
    (x y : ExteriorAlgebra S Ω[S⁄k]) :
    deRhamContraction δ (x * y) = deRhamContraction δ x * y +
      involute x * deRhamContraction δ y :=
  ExteriorAlgebra.liftTwistedDerivation_mul _ _ _ _ _ _ x y

/-- Interior multiplication is linear over functions. -/
@[simp] theorem deRhamContraction_smul (δ : Derivation k S S) (s : S)
    (x : ExteriorAlgebra S Ω[S⁄k]) :
    deRhamContraction δ (s • x) = s • deRhamContraction δ x := by
  simp [Algebra.smul_def, deRhamContraction_mul]

/-- Interior multiplication lowers integer form degree by one. -/
theorem deRhamContraction_mem_grading (δ : Derivation k S S) {p : ℤ}
    {x : ExteriorAlgebra S Ω[S⁄k]} (hx : x ∈ restrictScalarsIntegerGrading k S Ω[S⁄k] p) :
    deRhamContraction δ x ∈ restrictScalarsIntegerGrading k S Ω[S⁄k] (p - 1) := by
  simpa only [deRhamContraction, sub_eq_add_neg] using mem_restrictScalarsIntegerGrading_iff.mpr <|
    ExteriorAlgebra.liftTwistedDerivation_mem_integerGrading _ _ _ _ _ _ (r := -1)
      (fun ω ↦ by
        rw [involute_ι]
        exact neg_mem (TauCeti.ExteriorAlgebra.ι_mem_integerGrading_one ω))
      (fun _ ↦ by simp)
      (fun ω ↦ by
        simpa using mem_restrictScalarsIntegerGrading_iff.mp
          (algebraMap_mem_restrictScalarsIntegerGrading_zero (S := k) (δ.liftKaehlerDifferential ω)))
      (mem_restrictScalarsIntegerGrading_iff.mp hx)

/-- Interior multiplication annihilates degree-zero forms. -/
theorem deRhamContraction_eq_zero_of_mem_grading_zero (δ : Derivation k S S)
    {x : ExteriorAlgebra S Ω[S⁄k]} (hx : x ∈ restrictScalarsIntegerGrading k S Ω[S⁄k] 0) :
    deRhamContraction δ x = 0 := by
  have hmem := deRhamContraction_mem_grading δ hx
  rw [zero_sub, restrictScalarsIntegerGrading_of_neg (by omega), Submodule.mem_bot] at hmem
  exact hmem

/-- Interior multiplication reverses parity. -/
theorem deRhamContraction_involute (δ : Derivation k S S)
    (x : ExteriorAlgebra S Ω[S⁄k]) :
    deRhamContraction δ (involute x) = -involute (deRhamContraction δ x) := by
  induction x using TauCeti.KaehlerDeRham.inductionOn with
  | algebraMap s => simp
  | ι_D s => simp
  | mul x y ihx ihy => simp [deRhamContraction_mul, ihx, ihy, add_comm]
  | add x y ihx ihy => simp [ihx, ihy, add_comm]

/-- Successive interior multiplications anticommute. -/
theorem deRhamContraction_anticomm (δ₁ δ₂ : Derivation k S S)
    (x : ExteriorAlgebra S Ω[S⁄k]) :
    deRhamContraction δ₁ (deRhamContraction δ₂ x) +
      deRhamContraction δ₂ (deRhamContraction δ₁ x) = 0 := by
  induction x using TauCeti.KaehlerDeRham.inductionOn with
  | algebraMap s => simp
  | ι_D s => simp
  | mul x y ihx ihy =>
    have hx := eq_neg_of_add_eq_zero_left ihx
    have hy := eq_neg_of_add_eq_zero_left ihy
    simp only [deRhamContraction_mul, map_add, deRhamContraction_involute, involute_involute,
      hx, hy]
    noncomm_ring
  | add x y ihx ihy =>
    simpa only [map_add, add_add_add_comm, add_zero] using congrArg₂ (· + ·) ihx ihy

/-- Contracting twice along the same vector field vanishes. -/
@[simp] theorem deRhamContraction_self (δ : Derivation k S S)
    (x : ExteriorAlgebra S Ω[S⁄k]) :
    deRhamContraction δ (deRhamContraction δ x) = 0 := by
  induction x using TauCeti.KaehlerDeRham.inductionOn with
  | algebraMap s => simp
  | ι_D s => simp
  | mul x y ihx ihy =>
    simp only [deRhamContraction_mul, map_add, deRhamContraction_involute, involute_involute,
      ihx, ihy]
    noncomm_ring
  | add x y ihx ihy => simp [ihx, ihy]

/-- Cartan's homotopy formula on the actual algebraic de Rham algebra. -/
theorem deRham_cartan (δ : Derivation k S S) (x : ExteriorAlgebra S Ω[S⁄k]) :
    extDeriv k S (deRhamContraction δ x) + deRhamContraction δ (extDeriv k S x) =
      δ.deRhamLieDeriv (fun r ↦ by simp) x := by
  induction x using TauCeti.KaehlerDeRham.inductionOn with
  | algebraMap s => simp
  | ι_D s => simp
  | mul x y ihx ihy =>
    simp only [Derivation.deRhamLieDeriv_mul, ← ihx, ← ihy, deRhamContraction_mul,
      extDeriv_mul, map_add, deRhamContraction_involute, extDeriv_involute,
      involute_involute]
    noncomm_ring
  | add x y ihx ihy =>
    simpa only [map_add, add_add_add_comm] using congrArg₂ (· + ·) ihx ihy

/-- Commutator of a Lie derivative and an interior multiplication. -/
theorem deRhamLieDeriv_deRhamContraction (δ₁ δ₂ : Derivation k S S)
    (x : ExteriorAlgebra S Ω[S⁄k]) :
    δ₁.deRhamLieDeriv (fun r ↦ by simp) (deRhamContraction δ₂ x) -
      deRhamContraction δ₂ (δ₁.deRhamLieDeriv (fun r ↦ by simp) x) =
      deRhamContraction ⁅δ₁, δ₂⁆ x := by
  induction x using TauCeti.KaehlerDeRham.inductionOn with
  | algebraMap s => simp
  | ι_D s =>
    simp [Derivation.kaehlerLieDeriv_D, Derivation.commutator_apply]
  | mul x y ihx ihy =>
    have hx : δ₁.deRhamLieDeriv (fun r ↦ by simp) (deRhamContraction δ₂ x) =
        deRhamContraction δ₂ (δ₁.deRhamLieDeriv (fun r ↦ by simp) x) +
          deRhamContraction ⁅δ₁, δ₂⁆ x := sub_eq_iff_eq_add'.mp ihx
    have hy : δ₁.deRhamLieDeriv (fun r ↦ by simp) (deRhamContraction δ₂ y) =
        deRhamContraction δ₂ (δ₁.deRhamLieDeriv (fun r ↦ by simp) y) +
          deRhamContraction ⁅δ₁, δ₂⁆ y := sub_eq_iff_eq_add'.mp ihy
    simp only [deRhamContraction_mul, Derivation.deRhamLieDeriv_mul, map_add,
      Derivation.deRhamLieDeriv_involute, hx, hy]
    noncomm_ring
  | add x y ihx ihy =>
    simpa only [map_add, sub_add_sub_comm] using congrArg₂ (· + ·) ihx ihy

/-- Naturality of interior multiplication along an algebra homomorphism intertwining vector
fields. -/
theorem map_deRhamContraction {T : Type*} [CommRing T] [Algebra k T]
    (f : S →ₐ[k] T) {δS : Derivation k S S} {δT : Derivation k T T}
    (hf : ∀ s : S, f (δS s) = δT (f s)) (x : ExteriorAlgebra S Ω[S⁄k]) :
    TauCeti.KaehlerDeRham.map f (deRhamContraction δS x) =
      deRhamContraction δT (TauCeti.KaehlerDeRham.map f x) := by
  have hinv (z : ExteriorAlgebra S Ω[S⁄k]) :
      TauCeti.KaehlerDeRham.map f (involute z) = involute (TauCeti.KaehlerDeRham.map f z) := by
    induction z using DirectSum.Decomposition.inductionOn (restrictScalarsIntegerGrading k S Ω[S⁄k]) with
    | zero => simp
    | homogeneous z =>
      have hfz : TauCeti.KaehlerDeRham.map f z.val ∈ restrictScalarsIntegerGrading k T Ω[T⁄k] _ :=
        (TauCeti.KaehlerDeRham.map f).map_mem z.property
      rw [involute_of_mem_restrictScalarsIntegerGrading z.property, involute_of_mem_restrictScalarsIntegerGrading hfz,
        Units.smul_def, Units.smul_def, map_zsmul]
    | add z₁ z₂ ih₁ ih₂ => simp [ih₁, ih₂]
  induction x using TauCeti.KaehlerDeRham.inductionOn with
  | algebraMap s => simp
  | ι_D s =>
    rw [← extDeriv_algebraMap, ← (TauCeti.KaehlerDeRham.map f).map_d, map_algebraMap,
      extDeriv_algebraMap]
    simp [hf]
  | mul x y ihx ihy => simp [deRhamContraction_mul, ihx, ihy, hinv]
  | add x y ihx ihy => simp [ihx, ihy]

end ExoticS4.ArcGroup.Unipotent
