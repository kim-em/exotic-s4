/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ExoticS4.Lib.ArcGroup.Reduction.FiniteRelativeComparison
public import ExoticS4.Lib.ArcGroup.Unipotent.LowDegree

/-!
# Degree zero of the finite relative comparison

For X Lemma 7.9 (lines 4830–4913), in cohomological degree zero, the
finite weight comparison reduces to its map on cochains.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TauCeti

namespace ExoticS4.ArcGroup.Reduction

open Unipotent

private theorem quasiIsoAt_zero_iff_isIso_f {k : Type} [Field k]
    {C D : CochainComplex (ModuleCat k) ℕ} (g : C ⟶ D)
    (hC : C.d 0 1 = 0) (hD : D.d 0 1 = 0) :
    QuasiIsoAt g 0 ↔ IsIso (g.f 0) := by
  have : IsIso (C.iCycles 0) := C.isIso_iCycles 0 1 (by simp) hC
  have : IsIso (D.iCycles 0) := D.isIso_iCycles 0 1 (by simp) hD
  rw [quasiIsoAt_iff_isIso_homologyMap]
  constructor
  · intro hg
    have : IsIso (HomologicalComplex.cyclesMap g 0 ≫ D.homologyπ 0) := by
      rw [← HomologicalComplex.homologyπ_naturality]
      infer_instance
    have : IsIso (HomologicalComplex.cyclesMap g 0) := IsIso.of_isIso_comp_right _ (D.homologyπ 0)
    have : IsIso (C.iCycles 0 ≫ g.f 0) := by
      rw [← HomologicalComplex.cyclesMap_i]
      infer_instance
    exact IsIso.of_isIso_comp_left (C.iCycles 0) _
  · intro hg
    have : IsIso (HomologicalComplex.cyclesMap g 0 ≫ D.iCycles 0) := by
      rw [HomologicalComplex.cyclesMap_i]
      infer_instance
    have : IsIso (HomologicalComplex.cyclesMap g 0) := IsIso.of_isIso_comp_right _ (D.iCycles 0)
    have : IsIso (C.homologyπ 0 ≫ HomologicalComplex.homologyMap g 0) := by
      rw [HomologicalComplex.homologyπ_naturality]
      infer_instance
    exact IsIso.of_isIso_comp_left (C.homologyπ 0) _

attribute [local instance] Comodule.trivial

variable (k H : Type) [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FormallySmooth k H] (N : ℕ)

local notation "A" => jetKernelHopfAlgebra k H N
local notation "F" w => fixedJetWeightComplex k H N w
local notation "R" => fixedArcKernelCochainRescale k H 2
local notation "finiteInclusion" w => fixedJetWeightToCochains k H N w
local notation "D" w => jetWeightRelativeComplex k (N + 1) w
local notation "C" => Comodule.Cohomology.cochainComplex k A k
local notation "T" => TangentLie k A
local notation "S" => TangentScalarModule k A

open TauCeti.LieModule.Cohomology

private theorem zeroWeight_jetCochain_surjective :
    Function.Surjective ((finiteInclusion 0).f 0) := by
  intro z
  let a : (fixedComplex k H (arcKernelCochainComplex k H)).X 0 :=
    ⟨z, Comodule.mem_fixedSubcomodule.mpr (Comodule.trivial_coact_apply z)⟩
  have ha : ((R).f 0).hom a = (2 : k) ^ (0 : ℕ) • a := by
    apply Subtype.ext
    rw [pow_zero, one_smul, fixedArcKernelRescale_val, trivialCochainsMap_zero]
    rfl
  let y : (rotationWeightComplex R 0).X 0 := ⟨a, Module.End.mem_eigenspace_iff.mpr ha⟩
  let x := (fixedJetWeightIso k H N 0 (Nat.zero_le N)).inv.f 0 y
  refine ⟨x, ?_⟩
  let incl := rotationWeightInclusion R 0 ≫ fixedArcKernelInclusion k H
  let j := trivialCochainComplexMap (kernelJetPullback k H N)
  have h := DFunLike.congr_fun
    (congrArg (fun f ↦ (f.f 0).hom) (pullback.condition (f := incl) (g := j))) x
  change ((fixedJetWeightIso k H N 0 (Nat.zero_le N)).hom.f 0 x).val.val =
    (finiteInclusion 0).f 0 x at h
  let e := (HomologicalComplex.eval (ModuleCat k) (ComplexShape.up ℕ) 0).mapIso
    (fixedJetWeightIso k H N 0 (Nat.zero_le N))
  have he : e.hom x = y := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom e.inv_hom_id) y
  change (fixedJetWeightIso k H N 0 (Nat.zero_le N)).hom.f 0 x = y at he
  rw [he] at h
  exact h.symm

omit [CharZero k] in
private theorem nonzeroWeight_relativeCochain_zero (w : ℕ) (hw : w ≠ 0) (y : (D w).X 0) :
    y = 0 := by
  have hy := y.property.2 Fin.elim0 Fin.elim0 (by simpa using Ne.symm hw)
  apply Subtype.ext
  apply AlternatingMap.ext
  intro v
  change y.val v = 0
  have hv := jetCochainPullback_eq k (N + 1) 0 y.val
  rw [hv, AlternatingMap.compLinearMap_apply] at hy
  exact (congrArg y.val (Subsingleton.elim _ _)).trans hy

open HomologicalComplex

/-- A square with the absolute comparison is a quasi-isomorphism in degree
zero whenever both vertical inclusions are injective and the bottom map is
the absolute quasi-isomorphism. -/
theorem quasiIsoAt_zero_finiteWeight_of_comparison (w : ℕ)
    (f : C ⟶ cochainComplex k T S) [QuasiIsoAt f 0]
    (g : (F w) ⟶ (D w)) (j : (D w) ⟶ cochainComplex k T S)
    (hi : ∀ n, Function.Injective ((finiteInclusion w).f n)) (hj : ∀ n, Function.Injective (j.f n))
    (hsq : (finiteInclusion w) ≫ f = g ≫ j) : QuasiIsoAt g 0 := by
  have h₁ : (C).d 0 1 = 0 := by
    rw [Comodule.Cohomology.cochainComplex_d_succ]
    exact ModuleCat.hom_ext (LinearMap.ext (hochschild_d_zero k A))
  have h₂ : (cochainComplex k T S).d 0 1 = 0 := by
    rw [cochainComplex_d_succ]
    refine ModuleCat.hom_ext (LinearMap.ext fun ω ↦ AlternatingMap.ext fun v ↦ ?_)
    change d k T S 0 ω v = 0
    rw [d_zero_apply, LieModule.IsTrivial.trivial]
  have hF : (F w).d 0 1 = 0 := by
    have : Mono ((finiteInclusion w).f 1) := (ModuleCat.mono_iff_injective _).mpr (hi 1)
    rw [← cancel_mono ((finiteInclusion w).f 1), zero_comp,
      ← (finiteInclusion w).comm, h₁, comp_zero]
  have hD : (D w).d 0 1 = 0 := by
    have : Mono (j.f 1) := (ModuleCat.mono_iff_injective _).mpr (hj 1)
    rw [← cancel_mono (j.f 1), zero_comp, ← j.comm, h₂, comp_zero]
  have hf := (quasiIsoAt_zero_iff_isIso_f f h₁ h₂).mp inferInstance
  have hcomp (x : (F w).X 0) : f.f 0 ((finiteInclusion w).f 0 x) = j.f 0 (g.f 0 x) :=
    DFunLike.congr_fun (congrArg (fun b ↦ (b.f 0).hom) hsq) x
  apply (quasiIsoAt_zero_iff_isIso_f g hF hD).mpr
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  have hfB := (ConcreteCategory.isIso_iff_bijective (f.f 0)).mp hf
  constructor
  · intro x y h
    apply hi 0
    apply hfB.injective
    rw [hcomp x, hcomp y, h]
  · intro y
    rcases eq_or_ne w 0 with rfl | hw
    · obtain ⟨z, hz⟩ := hfB.surjective (j.f 0 y)
      obtain ⟨x, hx⟩ := zeroWeight_jetCochain_surjective k H N z
      refine ⟨x, hj 0 ?_⟩
      rw [← hcomp, hx, hz]
    · refine ⟨0, ?_⟩
      exact (g.f 0).hom.map_zero.trans (nonzeroWeight_relativeCochain_zero k N w hw y).symm

end ExoticS4.ArcGroup.Reduction
