/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ExoticS4.Lib.ArcGroup.Reduction.ArcKernel
public import ExoticS4.Lib.ArcGroup.Reduction.SplitKernel
public import ExoticS4.Lib.ArcGroup.Reduction.Homogeneous
public import ExoticS4.Lib.ArcGroup.Reduction.SplitInduced

/-!
# The concrete homogeneous arc-kernel resolution

For the characteristic-zero algebraic route to X Lemma 7.9 (lines 4830–4913),
`O(K₁)` carries an action of the arc group, restricting to right translation
by `K₁` and conjugation by constant arcs. This file instantiates the augmented
homogeneous complex with that actual coordinate ring, proves exactness in
rational arc-group comodules, identifies every term as cotensor induction from
the constant group `Spec H`, and proves termwise injectivity (making the
complex a genuine `InjectiveResolution`) whenever `H` is linearly reductive.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti WithConv
open scoped TensorProduct

-- Arc points involve both a direct limit and Weil restriction.
set_option maxSynthPendingDepth 6

namespace ExoticS4.ArcGroup.Reduction

universe u

section CommRing

variable (k H : Type u) [CommRing k] [CommRing H] [HopfAlgebra k H]

/-- Bundled coordinate morphism of arc evaluation. -/
abbrev arcEvaluationHom : _root_.CommHopfAlgCat.of k H ⟶
    _root_.CommHopfAlgCat.of k (HopfAlgebra.positiveLoopHopfAlgebra k H) :=
  _root_.CommHopfAlgCat.ofHom (X := H) (Y := HopfAlgebra.positiveLoopHopfAlgebra k H)
    (arcEvaluation k H)

/-- Bundled coordinate morphism of the constant section. -/
abbrev constantArcHom : _root_.CommHopfAlgCat.of k (HopfAlgebra.positiveLoopHopfAlgebra k H) ⟶
    _root_.CommHopfAlgCat.of k H :=
  _root_.CommHopfAlgCat.ofHom (X := HopfAlgebra.positiveLoopHopfAlgebra k H) (Y := H)
    (constantArc k H)

/-- The split identity in the category of coordinate Hopf algebras. -/
theorem arcSplitting : arcEvaluationHom k H ≫ constantArcHom k H = 𝟙 _ := by
  rw [arcEvaluationHom, constantArcHom, ← _root_.CommHopfAlgCat.ofHom_comp,
    constantArc_comp_arcEvaluation, _root_.CommHopfAlgCat.ofHom_id]

/-- The arc-group coaction on the actual coordinate Hopf quotient `O(K₁)`.
It is the action on the homogeneous space of left cosets by constant arcs. -/
@[implicit_reducible] def kernelCoaction :
    ComoduleAlgebra k (HopfAlgebra.positiveLoopHopfAlgebra k H) (arcKernelHopfAlgebra k H) :=
  SplitKernel.comoduleAlgebra (arcEvaluationHom k H) (constantArcHom k H) (arcSplitting k H)

/-- The conjugation coaction of the constant group on `O(K₁)`. -/
@[implicit_reducible] def constantKernelCoaction : Comodule k H (arcKernelHopfAlgebra k H) :=
  letI := kernelCoaction k H
  Comodule.Corestrict (constantArc k H).toCoalgHom

/-- The concrete algebra coaction is the universal split-kernel coaction. -/
theorem kernelCoaction_coactAlgHom :
    letI := kernelCoaction k H
    ComoduleAlgebra.coactAlgHom k (HopfAlgebra.positiveLoopHopfAlgebra k H)
        (arcKernelHopfAlgebra k H) =
      SplitKernel.coactAlgHom (arcEvaluationHom k H) (constantArcHom k H) (arcSplitting k H) :=
  letI := kernelCoaction k H
  AlgHom.ext fun a => ComoduleAlgebra.coactAlgHom_apply a

/-- The constant-group conjugation coaction as an algebra morphism. -/
def constantKernelCoactAlgHom : arcKernelHopfAlgebra k H →ₐ[k] arcKernelHopfAlgebra k H ⊗[k] H :=
  letI := kernelCoaction k H
  (Algebra.TensorProduct.map (AlgHom.id k (arcKernelHopfAlgebra k H))
    (constantArc k H).toAlgHom).comp
      (ComoduleAlgebra.coactAlgHom k (HopfAlgebra.positiveLoopHopfAlgebra k H)
        (arcKernelHopfAlgebra k H))

/-- The conjugation algebra map and the actual constant-group comodule agree. -/
theorem constantKernelCoactAlgHom_toLinearMap :
    (constantKernelCoactAlgHom k H).toLinearMap =
      letI := constantKernelCoaction k H
      Comodule.coact (R := k) (C := H) (M := arcKernelHopfAlgebra k H) := by
  let := kernelCoaction k H
  simp only [constantKernelCoactAlgHom, AlgHom.comp_toLinearMap,
    Algebra.TensorProduct.toLinearMap_map, TensorProduct.AlgebraTensorModule.map_eq,
    AlgHom.toLinearMap_id, ComoduleAlgebra.toLinearMap_coactAlgHom,
    Comodule.corestrict_coact, Comodule.corestrictCoact]
  rfl

/-- The unit is invariant under the actual arc-group coaction. -/
theorem kernelCoaction_unit :
    letI := kernelCoaction k H
    Comodule.coact (R := k) (C := HopfAlgebra.positiveLoopHopfAlgebra k H)
      (1 : arcKernelHopfAlgebra k H) = 1 ⊗ₜ[k] 1 := by
  let := kernelCoaction k H
  simpa only [Algebra.TensorProduct.one_def] using
    (ComoduleAlgebra.coact_one (R := k) (H := HopfAlgebra.positiveLoopHopfAlgebra k H)
      (A := arcKernelHopfAlgebra k H))

/-- Identification of coordinate-kernel points with the kernel of evaluation on arcs. -/
def arcEvaluationKernelEquiv (R : CommAlgCat.{u} k) :
    MonoidHom.ker (G := WithConv (HopfAlgebra.positiveLoopHopfAlgebra k H →ₐ[k] R))
      (BialgHom.mapDomain (A := R) (arcEvaluation k H)) ≃*
      (HopfAlgebra.positiveLoopEvalZero k H R).ker where
  toFun g := ⟨HopfAlgebra.positiveLoopPointsMulEquiv k H R g.val,
    (arcEvaluation_points k H R g.val).symm.trans g.property⟩
  invFun g := ⟨(HopfAlgebra.positiveLoopPointsMulEquiv k H R).symm g.val, by
    change BialgHom.mapDomain (arcEvaluation k H)
      ((HopfAlgebra.positiveLoopPointsMulEquiv k H R).symm g.val) = 1
    simpa only [arcEvaluation_points, MulEquiv.apply_symm_apply, MonoidHom.mem_ker] using
      g.property⟩
  left_inv g := Subtype.ext (MulEquiv.symm_apply_apply _ g.val)
  right_inv g := Subtype.ext (MulEquiv.apply_symm_apply _ g.val)
  map_mul' g h := Subtype.ext (map_mul (HopfAlgebra.positiveLoopPointsMulEquiv k H R) g.val h.val)

/-- `O(K₁)` represents the ordinary first congruence kernel, over every test algebra. -/
def arcKernelPointsEquiv (R : CommAlgCat.{u} k) :
    WithConv (arcKernelHopfAlgebra k H →ₐ[k] R) ≃*
      (HopfAlgebra.positiveLoopEvalZero k H R).ker :=
  (SplitKernel.pointsEquiv (arcEvaluationHom k H) R).trans (arcEvaluationKernelEquiv k H R)

/-- The represented kernel is exactly the first congruence subgroup. -/
def arcKernelCongruencePointsEquiv (R : CommAlgCat.{u} k) :
    WithConv (arcKernelHopfAlgebra k H →ₐ[k] R) ≃*
      HopfAlgebra.congruenceSubgroup k H (Ideal.span {(PowerSeries.X : PowerSeries R)}) :=
  (arcKernelPointsEquiv k H R).trans
    (MulEquiv.subgroupCongr (HopfAlgebra.ker_positiveLoopEvalZero (k := k) (H := H) (R := R)))

end CommRing

section Field

variable (k H : Type u) [Field k] [CommRing H] [HopfAlgebra k H]

attribute [local instance] kernelCoaction

local instance : Nontrivial (arcKernelHopfAlgebra k H) := Bialgebra.nontrivial k

/-- The actual augmented homogeneous complex on powers of `K₁`, with the
arc-group action on every term. -/
def arcKernelComplex :
    CochainComplex (ComoduleCat.{u, u, u} k (HopfAlgebra.positiveLoopHopfAlgebra k H)) ℕ :=
  Homogeneous.complex k (HopfAlgebra.positiveLoopHopfAlgebra k H)
    (arcKernelHopfAlgebra k H) (kernelCoaction_unit k H)

/-- Equivariant constants augment the concrete arc-kernel complex. -/
def arcKernelAugmentation :
    (CochainComplex.single₀
      (ComoduleCat.{u, u, u} k (HopfAlgebra.positiveLoopHopfAlgebra k H))).obj
        (ComoduleCat.trivial k (HopfAlgebra.positiveLoopHopfAlgebra k H)) ⟶ arcKernelComplex k H :=
  Homogeneous.augmentation k (HopfAlgebra.positiveLoopHopfAlgebra k H)
    (arcKernelHopfAlgebra k H) (kernelCoaction_unit k H)

/-- Exactness holds in actual rational arc-group comodules, before taking
invariants. -/
instance arcKernelAugmentation_quasiIso : QuasiIso (arcKernelAugmentation k H) :=
  Homogeneous.augmentation_quasiIso k (HopfAlgebra.positiveLoopHopfAlgebra k H)
    (arcKernelHopfAlgebra k H) (kernelCoaction_unit k H)

/-- Diagonal conjugation `H`-coaction on degree-`n` Hochschild cochains of `O(K₁)`. -/
@[implicit_reducible] def arcKernelCochainCoaction (n : ℕ) :
    Comodule k H (Comodule.Cohomology.cochains k (arcKernelHopfAlgebra k H) k n) :=
  SplitInduced.kernelCochainCoaction (arcEvaluationHom k H) (constantArcHom k H)
    (arcSplitting k H) n

/-- Degree-`n` Hochschild cochains of `O(K₁)` bundled as a rational `H`-comodule
under conjugation by constant arcs. -/
@[implicit_reducible] def arcKernelCochainTerm (n : ℕ) : ComoduleCat.{u, u, u} k H :=
  SplitInduced.kernelCochainTerm (arcEvaluationHom k H) (constantArcHom k H)
    (arcSplitting k H) n

/-- Every term of `arcKernelComplex k H` is canonically isomorphic in
`ComoduleCat k O(L⁺G)` to cotensor induction along `constantArc k H` of the
degree-`n` Hochschild cochains of `O(K₁)` under conjugation. -/
def arcKernelTermInducedIso (n : ℕ) :
    (arcKernelComplex k H).X n ≅
      (ComoduleCat.inducedFunctor.{u, u, u, u} (constantArc k H).toCoalgHom).obj
        (arcKernelCochainTerm k H n) :=
  SplitInduced.termInducedIso (arcEvaluationHom k H) (constantArcHom k H)
    (arcSplitting k H) n

/-- When the constant group `Spec H` is linearly reductive over `k`, every term
of `arcKernelComplex k H` is injective in rational arc-group comodules. -/
theorem arcKernelTerm_injective
    (hH : Coalgebra.IsLinearlyReductive.{u, u, u} k H) (n : ℕ) :
    Injective ((arcKernelComplex k H).X n) :=
  SplitInduced.term_injective_of_linearlyReductive (arcEvaluationHom k H)
    (constantArcHom k H) (arcSplitting k H) hH n

/-- When `H` is linearly reductive over `k`, `arcKernelComplex k H` with
`arcKernelAugmentation k H` is a genuine `InjectiveResolution` of the trivial
arc-group comodule. -/
def arcKernelInjectiveResolution
    (hH : Coalgebra.IsLinearlyReductive.{u, u, u} k H) :
    InjectiveResolution (ComoduleCat.trivial k (HopfAlgebra.positiveLoopHopfAlgebra k H)) :=
  Homogeneous.injectiveResolution k (HopfAlgebra.positiveLoopHopfAlgebra k H)
    (arcKernelHopfAlgebra k H) (kernelCoaction_unit k H)
    (arcKernelTerm_injective k H hH)

/-- When `H` is linearly reductive over `k`, the fixed homogeneous arc-kernel
complex is homotopy equivalent to the actual trivial-coefficient Hochschild
complex of the arc group. -/
def arcFixedHochschildComparison
    (hH : Coalgebra.IsLinearlyReductive.{u, u, u} k H) :
    letI : Comodule k (HopfAlgebra.positiveLoopHopfAlgebra k H) k := Comodule.trivial
    HomotopyEquiv
      (fixedComplex k (HopfAlgebra.positiveLoopHopfAlgebra k H) (arcKernelComplex k H))
      (Comodule.Cohomology.cochainComplex k (HopfAlgebra.positiveLoopHopfAlgebra k H) k) :=
  letI : Comodule k (HopfAlgebra.positiveLoopHopfAlgebra k H) k := Comodule.trivial
  Homogeneous.fixedHochschildComparison k (HopfAlgebra.positiveLoopHopfAlgebra k H)
    (arcKernelHopfAlgebra k H) (kernelCoaction_unit k H)
    (arcKernelTerm_injective k H hH)

end Field

end ExoticS4.ArcGroup.Reduction
