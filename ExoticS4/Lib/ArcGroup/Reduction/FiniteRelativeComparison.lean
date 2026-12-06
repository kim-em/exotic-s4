/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ExoticS4.Lib.ArcGroup.Reduction.ConstantLieInvariants
public import ExoticS4.Lib.ArcGroup.Reduction.RelativeCurrentWeight
public import ExoticS4.Lib.ArcGroup.Reduction.RotationComparison

/-!
# Restriction of the finite comparison to relative cochains

For Step B of X Lemma 7.9 (lines 4898–4909), the natural comparison
factors through the split relative complex in each rotation weight.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TauCeti LieAlgebra.SpecialLinear
open TauCeti.LieModule.Cohomology
open scoped TensorProduct Polynomial

namespace ExoticS4.ArcGroup.Reduction

open Unipotent

variable (k H : Type) [Field k] [CommRing H] [HopfAlgebra k H] (N w : ℕ)

attribute [local instance] Comodule.trivial

local notation "A" => jetKernelHopfAlgebra k H N
local notation "T" => TangentLie k A
local notation "Scalar" => Coeff k
local notation "S" => TangentScalarModule k A
local notation "I" => PositiveCurrentJet k N
local notation "J" => LieHom.range (currentJetConstantSection k N)
local notation "F" => fixedJetWeightComplex k H N w
local notation "D" => jetWeightRelativeComplex k (N + 1) w
local notation "C" => cochainComplex k T S


/-- Include a finite relative weight complex into the full relative jet complex. -/
def jetWeightRelativeInclusion :
    D ⟶ relativeCochainComplex k Scalar J :=
  cochainSubcomplexInclusion (jetWeightRelativeCochains k (N + 1) w) _ _ (fun n _ h ↦
    ((mem_jetWeightRelativeCochains_iff k N w n _).mp h).1)

theorem jetWeightRelativeInclusion_val (n : ℕ) (x : (D).X n) :
    ((jetWeightRelativeInclusion k N w).f n x).val = x.val := by
  erw [jetWeightRelativeInclusion, cochainSubcomplexInclusion_f]
  rfl

theorem jetWeightRelativeInclusion_injective (n : ℕ) :
    Function.Injective ((jetWeightRelativeInclusion k N w).f n) :=
  fun x y h ↦ Subtype.ext ((jetWeightRelativeInclusion_val k N w n x).symm.trans
    ((congrArg Subtype.val h).trans (jetWeightRelativeInclusion_val k N w n y)))

variable (e : TangentLie k (jetKernelHopfAlgebra k H N) ≃ₗ⁅k⁆ PositiveCurrentJet k N)

local notation "invariants" n =>
  LieModule.maxTrivSubmodule k J (I [⋀^Fin n]→ₗ[k] Scalar)

/-- Restriction of a relative weight cochain to the actual kernel tangent. -/
def jetWeightRelativeToTangent : D ⟶ C :=
  jetWeightRelativeInclusion k N w ≫ (currentJetRelativeComplexIso k N).hom ≫
    cochainSubcomplexSubtype (fun n ↦ LieSubmodule.toSubmodule (invariants n)) _ ≫
      cochainComplexMap (show Scalar →ₗ[k] S from LinearMap.id) e.toLieHom (fun _ _ ↦ rfl)

theorem jetWeightRelativeToTangent_apply (n : ℕ) (x : (D).X n)
    (v : Fin n → T) :
    (show T [⋀^Fin n]→ₗ[k] S from (jetWeightRelativeToTangent k H N w e).f n x) v =
      x.val (fun j ↦ (e (v j)).val) := by
  let p := currentJetRelativeProjection k N
  let a := (jetWeightRelativeInclusion k N w).f n x
  let q := cochainSubcomplexSubtype (fun n ↦ LieSubmodule.toSubmodule (invariants n))
    (fun n _ h ↦ SplitRelative.d_mem_invariantIdeal J I p n h)
  let c := cochainComplexMap (show Scalar →ₗ[k] S from LinearMap.id) e.toLieHom (fun _ _ ↦ rfl)
  change (show T [⋀^Fin n]→ₗ[k] S from c.f n
    (q.f n ((currentJetRelativeComplexIso k N).hom.f n a))) v = _
  erw [cochainComplexMap_f, cochainSubcomplexSubtype_f, cochainMap_apply]
  change a.val (fun j ↦ (e (v j)).val) = _
  rw [jetWeightRelativeInclusion_val]

theorem jetWeightRelativeToTangent_injective (n : ℕ) :
    Function.Injective ((jetWeightRelativeToTangent k H N w e).f n) := by
  intro x y h
  let a := (jetWeightRelativeInclusion k N w).f n x
  let b := (jetWeightRelativeInclusion k N w).f n y
  let p := currentJetRelativeProjection k N
  let E := SplitRelative.cochainEquiv (M := Scalar) J I p n
  apply jetWeightRelativeInclusion_injective k N w n
  have hE : E a = E b := by
    apply Subtype.ext
    apply AlternatingMap.ext
    intro v
    have hv : (show T [⋀^Fin n]→ₗ[k] S from (jetWeightRelativeToTangent k H N w e).f n x)
        (e.symm ∘ v) = (show T [⋀^Fin n]→ₗ[k] S from (jetWeightRelativeToTangent k H N w e).f n y)
        (e.symm ∘ v) := congrArg (fun ω : T [⋀^Fin n]→ₗ[k] S ↦ ω (e.symm ∘ v)) h
    rw [jetWeightRelativeToTangent_apply, jetWeightRelativeToTangent_apply] at hv
    change a.val (fun j ↦ (v j).val) = b.val (fun j ↦ (v j).val)
    rw [jetWeightRelativeInclusion_val, jetWeightRelativeInclusion_val]
    change (show Scalar from x.val (fun j ↦ (e ((e.symm ∘ v) j)).val)) =
      y.val (fun j ↦ (e ((e.symm ∘ v) j)).val) at hv
    simpa only [Function.comp_apply, e.apply_symm_apply] using hv
  exact E.injective hE

/-- Underlying finite Hochschild cochain of a stabilized invariant weight. -/
abbrev fixedJetWeightToCochains :
    F ⟶ Comodule.Cohomology.cochainComplex k A k :=
  pullback.snd (rotationWeightInclusion (fixedArcKernelCochainRescale k H 2) w ≫
    fixedArcKernelInclusion k H) (trivialCochainComplexMap (kernelJetPullback k H N))

/-- Transport the absolute finite tangent comparison along the positive-current equivalence. -/
def fixedJetWeightPositiveCochain (n : ℕ) (x : (F).X n) : I [⋀^Fin n]→ₗ[k] Scalar :=
  jetTangentCEPositiveCochain k N e n ((fixedJetWeightToCochains k H N w).f n x)

theorem fixedJetWeightPositiveCochain_apply (n : ℕ) (x : (F).X n) (v : Fin n → I) :
    fixedJetWeightPositiveCochain k H N w e n x v =
      (show T [⋀^Fin n]→ₗ[k] S from
        (hochschildToTangentCE k A).f n ((fixedJetWeightToCochains k H N w).f n x))
          (e.symm ∘ v) := by
  unfold fixedJetWeightPositiveCochain jetTangentCEPositiveCochain
  erw [cochainMap_apply]
  rfl

/-- Rotation has its degree eigenvalue on every positive current mode. -/
abbrev PositiveCurrentRotation : Prop :=
  ∀ (m : ℕ) (hm : m ≠ 0) (z : sl (Fin 2) k),
    let d := e.symm (positiveCurrentJetMode k N m hm z)
    derivationCompLieHom (B := k) (jetKernelRescale k H 2 N) d = (2 : k) ^ m • d

/-- The transported finite comparison cochains are invariant under the constant Lie algebra. -/
abbrev ConstantInvariantComparison : Prop :=
  ∀ (n : ℕ) (x : (F).X n), fixedJetWeightPositiveCochain k H N w e n x ∈ invariants n

variable (hrot : PositiveCurrentRotation k H N e) (hinv : ConstantInvariantComparison k H N w e)

variable [CharZero k] [Algebra.FormallySmooth k H]

include hrot hinv in
theorem finiteWeightComparison_mem_range (n : ℕ) (x : (F).X n) :
    ((fixedJetWeightToCochains k H N w ≫ hochschildToTangentCE k A).f n) x ∈
      LinearMap.range ((jetWeightRelativeToTangent k H N w e).f n).hom := by
  let ω : LieModule.maxTrivSubmodule k J (I [⋀^Fin n]→ₗ[k] Scalar) :=
    ⟨fixedJetWeightPositiveCochain k H N w e n x, hinv n x⟩
  let p := currentJetRelativeProjection k N
  have hw := extend_mem_jetWeightRelativeCochains k N w n ω (fun m z hm ↦ by
    let v : Fin n → I := fun j ↦
      ⟨currentJetProjection k (N + 1) (Polynomial.monomial (m j) (1 : k) ⊗ₜ[k] z j),
        currentJetMode_mem_positive k N (m j) (hm j) (z j)⟩
    have he := fixedJetWeight_tangentCE_rotation k H N w n x (e.symm ∘ v)
    have hfun : derivationCompLieHom (B := k) (jetKernelRescale k H 2 N) ∘ (e.symm ∘ v) =
        (fun j ↦ e.symm ((2 : k) ^ m j • v j)) := by
      funext j
      exact (hrot (m j) (hm j) (z j)).trans (e.symm.map_smul _ _).symm
    dsimp only at he
    rw [hfun] at he
    change fixedJetWeightPositiveCochain k H N w e n x (fun j ↦ (2 : k) ^ m j • v j) =
      (2 : k) ^ w • fixedJetWeightPositiveCochain k H N w e n x v
    rw [fixedJetWeightPositiveCochain_apply, fixedJetWeightPositiveCochain_apply]
    exact he)
  let y : (D).X n := ⟨(SplitRelative.extend (M := Scalar) J I p n ω).val, hw⟩
  refine ⟨y, ?_⟩
  apply AlternatingMap.ext
  intro v
  have h := jetWeightRelativeToTangent_apply k H N w e n y v
  refine h.trans ?_
  change ω.val (fun j ↦ p.proj (e (v j)).val) = _
  have hp : (fun j ↦ p.proj (e (v j)).val) = e ∘ v :=
    funext (fun j ↦ p.proj_ideal (e (v j)))
  rw [hp]
  change fixedJetWeightPositiveCochain k H N w e n x (e ∘ v) = _
  erw [fixedJetWeightPositiveCochain_apply]
  have he : e.symm ∘ e ∘ v = v := funext (fun j ↦ e.symm_apply_apply (v j))
  rw [he]
  rfl

/-- The finite weightwise comparison, using constant Lie invariance and the
rotation formula for the actual positive-current modes. -/
def finiteRelativeComparison : F ⟶ D :=
  liftComplex _ _ (jetWeightRelativeToTangent_injective k H N w e)
    (finiteWeightComparison_mem_range k H N w e hrot hinv)

theorem finiteRelativeComparison_comp :
    finiteRelativeComparison k H N w e hrot hinv ≫ jetWeightRelativeToTangent k H N w e =
      fixedJetWeightToCochains k H N w ≫ hochschildToTangentCE k A :=
  liftComplex_comp _ _ _ _

end ExoticS4.ArcGroup.Reduction
