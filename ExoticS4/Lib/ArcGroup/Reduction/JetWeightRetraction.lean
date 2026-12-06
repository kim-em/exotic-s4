/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ExoticS4.Lib.ArcGroup.Reduction.JetWeightComparison

/-!
# Retraction to a finite invariant weight

For the characteristic-zero proof of X Lemma 7.9 (lines 4830–4913), an
absolute finite Hochschild primitive can be pulled back to arcs, averaged and
projected to its weight. Stabilization identifies the result with a finite
invariant weight primitive.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TauCeti
open scoped DirectSum TensorProduct Polynomial

namespace ExoticS4.ArcGroup.Reduction

section Rotation

variable {k : Type} [Field k] [CharZero k]
variable {C : CochainComplex (ModuleCat k) ℕ} (T : C ⟶ C)
variable (hspan : ∀ n, ⨆ w, rotationWeight (T.f n).hom w = ⊤)

local notation "V" => fun n w ↦ rotationWeight (ModuleCat.Hom.hom (HomologicalComplex.Hom.f T n)) w

/-- The internal direct sum decomposition of a cochain module by rotation weights. -/
@[instance_reducible]
def rotationDecomposition (n : ℕ) : DirectSum.Decomposition (V n) :=
  (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (rotationWeights_independent (T.f n).hom) (hspan n)).chooseDecomposition

/-- The projection of each cochain module to a single rotation eigenspace. -/
def rotationProjectionTerm (w n : ℕ) : C.X n →ₗ[k] V n w :=
  let _ := rotationDecomposition T hspan n
  DirectSum.component k ℕ (fun v ↦ ↥(V n v)) w ∘ₗ (DirectSum.decomposeLinearEquiv (V n)).toLinearMap

theorem rotationProjectionTerm_of_weight (w n : ℕ) (x : V n w) :
    rotationProjectionTerm T hspan w n x.val = x := by
  let _ := rotationDecomposition T hspan n
  change DirectSum.component k ℕ (fun v ↦ ↥(V n v)) w
    (DirectSum.decomposeLinearEquiv (V n) x.val) = x
  rw [DirectSum.decomposeLinearEquiv_apply_coe, DirectSum.component.lof_self]

/-- Projection to the rotation eigenspace commutes with the differential. -/
def rotationWeightProjection (w : ℕ) : C ⟶ rotationWeightComplex T w :=
  CochainComplex.ofHom (fun n ↦ ModuleCat.ofHom (rotationProjectionTerm T hspan w n))
    (fun n ↦ by
      rw [rotationWeightComplex_d]
      refine ModuleCat.hom_ext ?_
      symm
      change rotationWeightD T w n ∘ₗ rotationProjectionTerm T hspan w n =
        rotationProjectionTerm T hspan w (n + 1) ∘ₗ (C.d n (n + 1)).hom
      let (m : ℕ) := rotationDecomposition T hspan m
      apply DirectSum.decompose_lhom_ext (V n)
      intro v
      refine LinearMap.ext fun x ↦ ?_
      change rotationWeightD T w n (rotationProjectionTerm T hspan w n x.val) =
        rotationProjectionTerm T hspan w (n + 1) (rotationWeightD T v n x).val
      change rotationWeightD T w n
          (DirectSum.component k ℕ (fun v ↦ ↥(V n v)) w
            (DirectSum.decomposeLinearEquiv (V n) x.val)) =
        DirectSum.component k ℕ (fun v ↦ ↥(V (n + 1) v)) w
          (DirectSum.decomposeLinearEquiv (V (n + 1)) (rotationWeightD T v n x).val)
      rw [DirectSum.decomposeLinearEquiv_apply_coe, DirectSum.decomposeLinearEquiv_apply_coe,
        DirectSum.component.of, DirectSum.component.of]
      obtain rfl | hn := eq_or_ne v w
      · simp
      · simp [hn])

/-- Projection restricts to the identity on the chosen rotation weight. -/
theorem rotationWeightInclusion_comp_projection (w : ℕ) :
    rotationWeightInclusion T w ≫ rotationWeightProjection T hspan w = 𝟙 _ := by
  refine HomologicalComplex.Hom.ext (funext fun n ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_))
  change rotationProjectionTerm T hspan w n x.val = x
  exact rotationProjectionTerm_of_weight T hspan w n x

end Rotation

section Reynolds

variable (k H : Type) [Field k] [CommRing H] [HopfAlgebra k H]
variable (hH : Coalgebra.IsLinearlyReductive.{0, 0, 0} k H)

attribute [local instance] Comodule.trivial

local notation "K" => arcKernelHopfAlgebra k H
local notation "A" => Comodule.Cohomology.cochainComplex k K k
local notation "E" => arcKernelCochainComplex k H
local notation "F" => fixedComplex k H E

/-- The Reynolds projection on each term of the Hochschild complex of the arc kernel. -/
def arcReynoldsTerm (n : ℕ) : (A).X n →ₗ[k] (F).X n :=
  let I := sweedlerIntegral hH.sSup_simpleCoefficientSubmodules_eq_top
  let hI : IsLeftCointegral I := LinearMap.isLeftInvariantIntegral_iff_isLeftCointegral.mp
    (isLeftInvariantIntegral_sweedlerIntegral hH.sSup_simpleCoefficientSubmodules_eq_top)
  (hI.isProj_coactComponent (sweedlerIntegral_one _) ((E).X n)).codRestrict

/-- The normalized integral gives a chain retraction to constant-group invariants. -/
def arcReynoldsProjection : A ⟶ F :=
  CochainComplex.ofHom (fun n ↦ ModuleCat.ofHom (arcReynoldsTerm k H hH n)) (fun n ↦ by
    let I := sweedlerIntegral hH.sSup_simpleCoefficientSubmodules_eq_top
    have hI : IsLeftCointegral I := LinearMap.isLeftInvariantIntegral_iff_isLeftCointegral.mp
      (isLeftInvariantIntegral_sweedlerIntegral hH.sSup_simpleCoefficientSubmodules_eq_top)
    have h1 : I 1 = 1 := sweedlerIntegral_one _
    have hf := hI.fixedMap_comp_codRestrict_coactComponent h1 ((E).d n (n + 1))
    refine ModuleCat.hom_ext ?_
    symm
    dsimp only [fixedComplex, Functor.mapHomologicalComplex_obj_d, fixedFunctor,
      ModuleCat.hom_comp, ModuleCat.hom_ofHom]
    rw [Comodule.Cohomology.cochainComplex_d_succ]
    erw [ModuleCat.hom_comp, ModuleCat.hom_comp]
    change Comodule.Hom.fixedMap ((E).d n (n + 1)) ∘ₗ arcReynoldsTerm k H hH n =
      arcReynoldsTerm k H hH (n + 1) ∘ₗ Comodule.Cohomology.d k K k n
    rw [arcKernelCochainComplex_d] at hf ⊢
    exact hf)

/-- Averaging an invariant cochain leaves the cochain fixed. -/
theorem fixedArcKernelInclusion_comp_reynolds :
    fixedArcKernelInclusion k H ≫ arcReynoldsProjection k H hH = 𝟙 _ := by
  refine HomologicalComplex.Hom.ext (funext fun n ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_))
  let I := sweedlerIntegral hH.sSup_simpleCoefficientSubmodules_eq_top
  have hI : IsLeftCointegral I := LinearMap.isLeftInvariantIntegral_iff_isLeftCointegral.mp
    (isLeftInvariantIntegral_sweedlerIntegral hH.sSup_simpleCoefficientSubmodules_eq_top)
  let q := hI.isProj_coactComponent (sweedlerIntegral_one _) ((E).X n)
  change q.codRestrict x.val = x
  exact q.codRestrict_apply_cod x

end Reynolds

section Finite

variable (k H : Type) [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FormallySmooth k H]
variable (hH : Coalgebra.IsLinearlyReductive.{0, 0, 0} k H)

open Unipotent

attribute [local instance] Comodule.trivial

local notation "rotation" => fixedArcKernelCochainRescale k H 2
local notation "arcWeightInclusion" w =>
  rotationWeightInclusion rotation w ≫ fixedArcKernelInclusion k H
local notation "jetPullback" N => trivialCochainComplexMap (kernelJetPullback k H N)

/-- Pull back to arcs, average, select the weight, and descend to the finite kernel. -/
def finiteJetWeightRetraction (N w : ℕ) (hw : w ≤ N) :
    Comodule.Cohomology.cochainComplex k (jetKernelHopfAlgebra k H N) k ⟶
      fixedJetWeightComplex k H N w :=
  (jetPullback N) ≫ arcReynoldsProjection k H hH ≫
    rotationWeightProjection rotation (fixedArcKernelRotationWeights_span k H hH) w ≫
      (fixedJetWeightIso k H N w hw).inv

/-- A fixed-weight finite cochain is unchanged by the retraction. -/
theorem finiteJetWeightRetraction_section (N w : ℕ) (hw : w ≤ N) :
    pullback.snd (arcWeightInclusion w) (jetPullback N) ≫
      finiteJetWeightRetraction k H hH N w hw = 𝟙 _ := by
  rw [finiteJetWeightRetraction, ← Category.assoc, ← pullback.condition,
    Category.assoc, Category.assoc, ← Category.assoc (fixedArcKernelInclusion k H),
    fixedArcKernelInclusion_comp_reynolds, Category.id_comp,
    ← Category.assoc (rotationWeightInclusion rotation w),
    rotationWeightInclusion_comp_projection, Category.id_comp]
  exact (fixedJetWeightIso k H N w hw).hom_inv_id

include hH in
/-- A commutative comparison with the absolute quasi-isomorphism detects
positive-degree vanishing on the finite invariant weight summand. -/
theorem isZero_finiteJetWeight_homology_of_comparison (N w m : ℕ) (hw : w ≤ N)
    {D : CochainComplex (ModuleCat k) ℕ}
    (f : Comodule.Cohomology.cochainComplex k (jetKernelHopfAlgebra k H N) k ⟶ D)
    [QuasiIsoAt f m]
    (g : fixedJetWeightComplex k H N w ⟶ jetWeightRelativeComplex k (N + 1) w)
    (j : jetWeightRelativeComplex k (N + 1) w ⟶ D)
    (h : pullback.snd (arcWeightInclusion w) (jetPullback N) ≫ f = g ≫ j)
    (hB : IsZero ((jetWeightRelativeComplex k (N + 1) w).homology m)) :
    IsZero ((fixedJetWeightComplex k H N w).homology m) := by
  let P := HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) m
  let i := pullback.snd (arcWeightInclusion w) (jetPullback N)
  let r := finiteJetWeightRetraction k H hH N w hw
  have : IsIso (P.map f) := (isoOfQuasiIsoAt f m).isIso_hom
  have hg : P.map g = 0 := hB.eq_of_tgt _ _
  have hi : P.map i ≫ P.map f = 0 := by
    rw [← P.map_comp, h, P.map_comp, hg, zero_comp]
  have hzero : P.map i = 0 := (cancel_mono (P.map f)).mp (by rwa [zero_comp])
  apply (IsZero.iff_id_eq_zero _).mpr
  calc
    𝟙 _ = P.map i ≫ P.map r := by
      rw [← P.map_comp, finiteJetWeightRetraction_section, P.map_id]
    _ = 0 := by rw [hzero, zero_comp]

set_option maxHeartbeats 600000 in
-- Elaborating the maps and homology of the finite pullback unfolds the jet carriers.
/-- To prove the finite fixed-weight quasi-isomorphism in #359, an absolute
comparison suffices if its restriction lands in the relative weight complex,
commutes with the inclusion to absolute cochains, and compares degree zero. -/
theorem quasiIso_finiteJetWeight_of_comparison
    (hred : Coalgebra.IsLinearlyReductive.{0, 0, 0} k H) (N w : ℕ) (hw : w ≤ N)
    {D : CochainComplex (ModuleCat k) ℕ}
    (f : Comodule.Cohomology.cochainComplex k (jetKernelHopfAlgebra k H N) k ⟶ D)
    [QuasiIso f]
    (g : fixedJetWeightComplex k H N w ⟶ jetWeightRelativeComplex k (N + 1) w)
    (j : jetWeightRelativeComplex k (N + 1) w ⟶ D)
    (h : pullback.snd (arcWeightInclusion w) (jetPullback N) ≫ f = g ≫ j)
    (h₀ : QuasiIsoAt g 0) : QuasiIso g := by
  refine ⟨fun m ↦ ?_⟩
  cases m with
  | zero => exact h₀
  | succ m =>
    let P := HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) (m + 1)
    have hB : IsZero ((jetWeightRelativeComplex k (N + 1) w).homology (m + 1)) :=
      (weightRelativeCohomologyVanishes k w m).of_iso
        (P.mapIso (jetWeightRelativeIso k (Nat.lt_succ_of_le hw)))
    have hA := isZero_finiteJetWeight_homology_of_comparison k H hred N w (m + 1)
      hw f g j h hB
    rw [quasiIsoAt_iff_exactAt]
    · exact (HomologicalComplex.exactAt_iff_isZero_homology _ _).mpr hB
    · exact (HomologicalComplex.exactAt_iff_isZero_homology _ _).mpr hA

end Finite

section Modes

open Unipotent LieAlgebra.SpecialLinear

variable (k : Type) [Field k] [CharZero k]

/-- The rotation eigenvalue determines which total degrees can occur in a
polynomial-current cochain. -/
theorem weightCochain_of_modeRotation (w n : ℕ) (ω : PolyCurrents k [⋀^Fin n]→ₗ[k] Coeff k)
    (h : ∀ (m : Fin n → ℕ) (z : Fin n → sl (Fin 2) k),
      ω (fun j ↦ (2 : k) ^ m j • (Polynomial.monomial (m j) 1 ⊗ₜ[k] z j)) =
        (2 : k) ^ w • ω (fun j ↦ Polynomial.monomial (m j) 1 ⊗ₜ[k] z j)) :
    ω ∈ weightCochains k w n := by
  intro m z hm
  let v : Fin n → PolyCurrents k := fun j ↦ Polynomial.monomial (m j) 1 ⊗ₜ[k] z j
  have he := h m z
  change ω (fun j ↦ (2 : k) ^ m j • v j) = (2 : k) ^ w • ω v at he
  rw [AlternatingMap.map_smul_univ, Finset.prod_pow_eq_pow_sum] at he
  have hzero : ((2 : k) ^ (∑ j, m j) - (2 : k) ^ w) • ω v = 0 := by
    rw [sub_smul, he, sub_self]
  exact (smul_eq_zero.mp hzero).resolve_left
    (sub_ne_zero.mpr (fun e ↦ hm (rotationPowers_injective e)))

end Modes

end ExoticS4.ArcGroup.Reduction
