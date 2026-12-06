/-
Finite-jet stabilization and assembly for the characteristic-zero part of X Lemma 7.9.
-/
module

public import ExoticS4.Lib.ArcGroup.Reduction.JetWeights
public import ExoticS4.Lib.ArcGroup.Reduction.RotationInvariants
public import ExoticS4.Lib.ArcGroup.Reduction.WeightComplex
public import ExoticS4.Lib.ArcGroup.Unipotent.CurrentJets
public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.SmoothConnected
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Smooth

/-!
# From finite jet comparisons to rank-two arc cohomology

The finite comparison used for X Lemma 7.9 has source the weight-w
constant-group-invariant complex at finite level. It is expressed as a
pullback of complexes along the injective map from finite jet cochains.
The pullback is isomorphic to the arc weight complex once the finite
quotient retains coefficients through w (X lines 4898–4909).

A quasi-isomorphism from each such finite complex to the corresponding
relative current weight is the remaining Step B input. Step A identifies
the rational arc cohomology with the fixed kernel cohomology. Step C and
the direct sum over the nonnegative weights give positive-degree vanishing.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TauCeti

namespace ExoticS4.ArcGroup.Unipotent

open TauCeti.LieModule.Cohomology

variable (k : Type) [Field k]

/-- The finite relative CE complex in one rotation weight. -/
def jetWeightRelativeComplex (N w : ℕ) : CochainComplex (ModuleCat k) ℕ :=
  cochainSubcomplex (jetWeightRelativeCochains k N w)
    (fun _ _ => d_mem_jetWeightRelativeCochains k)

/-- Pullback from a sufficiently long current jet on the relative pieces. -/
def jetWeightRelativeEquiv {N w : ℕ} (hw : w < N) (n : ℕ) :
    jetWeightRelativeCochains k N w n ≃ₗ[k] weightRelativeCochains k w n :=
  LinearEquiv.ofBijective
    ((jetCochainPullback k N n).restrict (fun _ hx => hx)) <| by
    refine ⟨fun x y h => Subtype.ext (jetCochainPullback_injective k N n
      (congrArg Subtype.val h)), ?_⟩
    rintro ⟨x, hx⟩
    obtain ⟨y, hy⟩ := exists_currentJetCochain k x hx.2 hw
    have hp : jetCochainPullback k N n y = x := (jetCochainPullback_eq k N n y).trans hy
    exact ⟨⟨y, show jetCochainPullback k N n y ∈ weightRelativeCochains k w n from hp.symm ▸ hx⟩,
      Subtype.ext hp⟩

@[simp]
theorem jetWeightRelativeEquiv_val {N w : ℕ} (hw : w < N) (n : ℕ)
    (x : jetWeightRelativeCochains k N w n) :
    (jetWeightRelativeEquiv k hw n x).val = jetCochainPullback k N n x.val := rfl

theorem jetWeightRelativeEquiv_comm {N w : ℕ} (hw : w < N) (n : ℕ) :
    cochainSubcomplexD (weightRelativeCochains k w) (fun _ _ => d_mem_weightRelativeCochains k) n
        ∘ₗ (jetWeightRelativeEquiv k hw n).toLinearMap =
      (jetWeightRelativeEquiv k hw (n + 1)).toLinearMap ∘ₗ
        cochainSubcomplexD (jetWeightRelativeCochains k N w)
          (fun _ _ => d_mem_jetWeightRelativeCochains k) n := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    coe_cochainSubcomplexD, jetWeightRelativeEquiv_val]
  exact (jetCochainPullback_d k N n x.val).symm

set_option backward.isDefEq.respectTransparency false in
/-- The relative CE stabilization is an isomorphism of cochain complexes. -/
def jetWeightRelativeIso {N w : ℕ} (hw : w < N) :
    jetWeightRelativeComplex k N w ≅ weightRelativeComplex k w :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => (jetWeightRelativeEquiv k hw n).toModuleIso) (by
      rintro n _ rfl
      simp only [jetWeightRelativeComplex, weightRelativeComplex, cochainSubcomplex_d_succ,
        LinearEquiv.toModuleIso_hom]
      have h := congrArg ModuleCat.ofHom (jetWeightRelativeEquiv_comm k hw n)
      rw [ModuleCat.ofHom_comp, ModuleCat.ofHom_comp] at h
      exact h)

end ExoticS4.ArcGroup.Unipotent

namespace ExoticS4.ArcGroup.Reduction

open Unipotent

variable (k H : Type) [Field k] [CommRing H] [HopfAlgebra k H]

attribute [local instance] Comodule.trivial

local notation "K" => arcKernelHopfAlgebra k H
local notation "C" => Comodule.Cohomology.cochainComplex k K k
local notation "F" => fixedComplex k H (arcKernelCochainComplex k H)
local notation "T" => fixedArcKernelCochainRescale k H 2

/-- Inclusion of the invariant Hochschild cochains into the actual kernel cochains. -/
def fixedArcKernelInclusion : F ⟶ C :=
  CochainComplex.ofHom (fun n => ModuleCat.ofHom
    (Comodule.fixedSubcomodule k H ((arcKernelCochainComplex k H).X n)).toSubmodule.subtype)
    fun n => by
      rw [Comodule.Cohomology.cochainComplex_d_succ]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact fixedArcKernel_d_val k H n x

/-- The Reynolds retraction preserves rotation weights, so the invariant
Hochschild cochains are also finite sums of their weight components. -/
theorem fixedArcKernelRotationWeights_span
    (hH : Coalgebra.IsLinearlyReductive.{0, 0, 0} k H) (n : ℕ) :
    ⨆ w, rotationWeight ((T).f n).hom w = ⊤ := by
  let V : Type := Comodule.Cohomology.cochains k K k n
  let := SplitInduced.kernelCochainCoaction (arcEvaluationHom k H) (constantArcHom k H)
    (arcSplitting k H) n
  let r := kernelCochainRescaleHom k H 2 n
  let I := sweedlerIntegral hH.sSup_simpleCoefficientSubmodules_eq_top
  have hI : IsLeftCointegral I := LinearMap.isLeftInvariantIntegral_iff_isLeftCointegral.mp
    (isLeftInvariantIntegral_sweedlerIntegral hH.sSup_simpleCoefficientSubmodules_eq_top)
  have h1 : I 1 = 1 := sweedlerIntegral_one _
  let proj := hI.isProj_coactComponent h1 V
  let p : V →ₗ[k] (F).X n := proj.codRestrict
  have hp : Submodule.map p ⊤ = ⊤ :=
    Submodule.map_top p |>.trans (LinearMap.range_eq_top.mpr fun x =>
      ⟨x.val, proj.codRestrict_apply_cod x⟩)
  apply top_unique
  rw [← hp, ← kernelCochainRotationWeights_span k H n, Submodule.map_iSup]
  apply iSup_mono
  rintro w _ ⟨x, hx, rfl⟩
  have hx' := (Module.End.mem_eigenspace_iff
    (f := trivialCochainsMap (kernelRescale k H 2) n) (x := x)).mp hx
  apply Module.End.mem_eigenspace_iff.mpr
  have hr := DFunLike.congr_fun (hI.fixedMap_comp_codRestrict_coactComponent h1 r) x
  change r.fixedMap (p x) = p (r.toLinearMap x) at hr
  change r.fixedMap (p x) = _
  exact hr.trans ((congrArg p hx').trans (map_smul p _ _))

/-- The fixed-weight finite jet complex, realized inside the finite Hochschild
complex by requiring that pullback to the arc kernel is invariant and of weight w. -/
abbrev fixedJetWeightComplex (N w : ℕ) : CochainComplex (ModuleCat k) ℕ :=
  pullback (rotationWeightInclusion T w ≫ fixedArcKernelInclusion k H)
    (trivialCochainComplexMap (kernelJetPullback k H N))

/-- The successive truncation maps restrict to the finite invariant weight complexes. -/
def fixedJetWeightTruncation (N w : ℕ) :
    fixedJetWeightComplex k H N w ⟶ fixedJetWeightComplex k H (N + 1) w :=
  pullback.lift (pullback.fst _ _)
    (pullback.snd _ _ ≫ trivialCochainComplexMap (jetKernelTruncation k H N)) (by
      rw [Category.assoc, ← trivialCochainComplexMap_comp, kernelJetPullback_comp_truncation]
      exact pullback.condition)

section Lift

variable {R : Type} [Field R]
variable {A B D : CochainComplex (ModuleCat R) ℕ}
variable (i : A ⟶ D) (j : B ⟶ D)
variable (hj : ∀ n, Function.Injective (j.f n))
variable (hi : ∀ n (x : A.X n), i.f n x ∈ LinearMap.range (j.f n).hom)

/-- The degreewise lift through an injective cochain map. -/
def liftComp (n : ℕ) : A.X n ⟶ B.X n :=
  ModuleCat.ofHom (((LinearEquiv.ofInjective (j.f n).hom (hj n)).symm.toLinearMap).comp
    ((i.f n).hom.codRestrict _ (hi n)))

theorem liftComp_comp (n : ℕ) : liftComp i j hj hi n ≫ j.f n = i.f n := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact congrArg Subtype.val ((LinearEquiv.ofInjective (j.f n).hom (hj n)).apply_symm_apply
    ⟨i.f n x, hi n x⟩)

/-- The degreewise lifts commute with the differential by injectivity. -/
def liftComplex : A ⟶ B :=
  CochainComplex.ofHom (liftComp i j hj hi) fun n => by
    have : Mono (j.f (n + 1)) := (ModuleCat.mono_iff_injective _).mpr (hj _)
    rw [← cancel_mono (j.f (n + 1)), Category.assoc, Category.assoc, liftComp_comp,
      ← j.comm, ← Category.assoc, liftComp_comp, ← i.comm]

theorem liftComplex_comp : liftComplex i j hj hi ≫ j = i := by
  apply HomologicalComplex.Hom.ext
  apply funext
  intro n
  exact liftComp_comp i j hj hi n

/-- A degreewise injection pulls back to an isomorphism over a complex whose
image lies in its range in every degree. -/
def weightPullbackIso : pullback i j ≅ A where
  hom := pullback.fst i j
  inv := pullback.lift (𝟙 _) (liftComplex i j hj hi) (by rw [Category.id_comp, liftComplex_comp])
  hom_inv_id := by
    have : Mono j := HomologicalComplex.mono_of_mono_f _
      (fun n => (ModuleCat.mono_iff_injective _).mpr (hj n))
    have : Mono (pullback.fst i j) := inferInstance
    rw [← cancel_mono (pullback.fst i j)]
    simp
  inv_hom_id := by simp

end Lift

variable [CharZero k] [Algebra.FormallySmooth k H]

/-- Fixed-weight stabilization, including the differential and the constant-group
invariance condition, for any jet retaining coefficients through weight w. -/
def fixedJetWeightIso (N w : ℕ) (hw : w ≤ N) :
    fixedJetWeightComplex k H N w ≅ rotationWeightComplex T w :=
  weightPullbackIso _ _
    (fun n => trivialCochainsMap_injective _ (kernelJetPullback_injective k H N) n)
    (fun n x => by
      change x.val.val ∈ LinearMap.range (trivialCochainsMap (kernelJetPullback k H N) n)
      exact kernelCochainRotationWeight_le_jetRange k H N n w hw
        (fixedArcKernelRotationWeight_coe k H n w x.property))

/-- Beyond the weight cutoff, the actual successive pullback is an isomorphism. -/
theorem isIso_fixedJetWeightTruncation (N w : ℕ) (hw : w ≤ N) :
    IsIso (fixedJetWeightTruncation k H N w) := by
  let e := fixedJetWeightIso k H (N + 1) w (hw.trans N.le_succ)
  have h : fixedJetWeightTruncation k H N w ≫ e.hom =
      (fixedJetWeightIso k H N w hw).hom := by
    exact pullback.lift_fst _ _ _
  have : IsIso (fixedJetWeightTruncation k H N w ≫ e.hom) := by
    rw [h]
    infer_instance
  exact IsIso.of_isIso_comp_right _ e.hom

/-- Step B, stated only for the stabilized weight of the genuine finite-jet
cochains and with the relative Lie complex as its target. -/
def FiniteJetWeightComparison : Prop :=
  ∀ w, ∃ f : fixedJetWeightComplex k H w w ⟶ jetWeightRelativeComplex k (w + 1) w, QuasiIso f

/-- Steps A, W, and C imply positive-degree vanishing given the finite,
weightwise Step B comparison. -/
theorem positiveCohomologyVanishes_of_finiteJetWeightComparison
    (hH : Coalgebra.IsLinearlyReductive.{0, 0, 0} k H) (hB : FiniteJetWeightComparison k H) :
    PositiveCohomologyVanishes k (HopfAlgebra.positiveLoopHopfAlgebra k H) := by
  intro n
  apply IsZero.of_iso _ (arcStepACohomologyIso k H hH (n + 1))
  apply isZero_homology_of_rotationWeights T (fixedArcKernelRotationWeights_span k H hH) n
  intro w
  obtain ⟨f, hf⟩ := hB w
  let homology := HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) (n + 1)
  exact (weightRelativeCohomologyVanishes k w n).of_iso
    (homology.mapIso (fixedJetWeightIso k H w w le_rfl).symm ≪≫
      isoOfQuasiIsoAt f (n + 1) ≪≫
        homology.mapIso (jetWeightRelativeIso k (Nat.lt_succ_self w)))

end ExoticS4.ArcGroup.Reduction

namespace ExoticS4.ArcGroup

open Reduction

/-- Characteristic-zero part of X Lemma 7.9, conditional on the finite-jet
Step B comparisons for the two rank-two groups. -/
theorem cohomologyOfRankTwoArcs_of_finiteJetWeightComparison (k : Type) [Field k] [CharZero k]
    (hSL : FiniteJetWeightComparison k (SpecialLinear.coordinateHopfAlgebra k 2))
    (hPGL : FiniteJetWeightComparison k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)) :
    CohomologyOfRankTwoArcs k :=
  ⟨positiveCohomologyVanishes_of_finiteJetWeightComparison k _
    ((linearlyReductiveCommHopfAlgProperty_iff k _).mp
      (SpecialLinear.linearlyReductiveCommHopfAlgProperty_coordinateHopfAlgebra k 2)) hSL,
    fun _ => positiveCohomologyVanishes_of_finiteJetWeightComparison k _
      ((linearlyReductiveCommHopfAlgProperty_iff k _).mp
        (ProjectiveGeneralLinear.linearlyReductiveCommHopfAlgProperty_coordinateHopfAlgebra 2 k))
      hPGL⟩

end ExoticS4.ArcGroup
