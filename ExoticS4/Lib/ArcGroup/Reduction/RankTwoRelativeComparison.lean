/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ExoticS4.Lib.ArcGroup.Reduction.ArcComparisonDegreeZero
public import ExoticS4.Lib.ArcGroup.Reduction.PGLCurrentRotation

/-!
# Finite relative comparison for the rank-two arc groups

The relative map uses the natural Hopf-to-tangent comparison of X Lemma 7.9
(lines 4830–4913) and the current-jet rotation calculation.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti

namespace ExoticS4.ArcGroup.Reduction

open Unipotent

attribute [local instance] Comodule.trivial

variable (k H : Type) [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FormallySmooth k H]

/-- The absolute finite comparison and its constant invariance give the Step B
quasi-isomorphisms whenever positive-current rotation has the mode eigenvalues. -/
theorem finiteJetWeightComparison_of_currentEquiv
    (hH : Coalgebra.IsLinearlyReductive.{0, 0, 0} k H)
    (e : ∀ N, TangentLie k (jetKernelHopfAlgebra k H N) ≃ₗ⁅k⁆ PositiveCurrentJet k N)
    (habs : ∀ N, QuasiIso (hochschildToTangentCE k (jetKernelHopfAlgebra k H N)))
    (hrot : ∀ N, PositiveCurrentRotation k H N (e N))
    (hinv : ∀ N w, ConstantInvariantComparison k H N w (e N)) :
    FiniteJetWeightComparison k H := by
  intro w
  let g := finiteRelativeComparison k H w w (e w) (hrot w) (hinv w w)
  let j := jetWeightRelativeToTangent k H w w (e w)
  let f := hochschildToTangentCE k (jetKernelHopfAlgebra k H w)
  let _ : QuasiIso f := habs w
  have h := (finiteRelativeComparison_comp k H w w (e w) (hrot w) (hinv w w)).symm
  have hr := finiteJetWeightRetraction_section k H hH w w le_rfl
  have hi (n : ℕ) : Function.Injective ((fixedJetWeightToCochains k H w w).f n) := by
    have hleft (x : (fixedJetWeightComplex k H w w).X n) :
        (finiteJetWeightRetraction k H hH w w le_rfl).f n
          ((fixedJetWeightToCochains k H w w).f n x) = x :=
      DFunLike.congr_fun (congrArg (fun gg ↦ (gg.f n).hom) hr) x
    exact Function.LeftInverse.injective hleft
  have h₀ := quasiIsoAt_zero_finiteWeight_of_comparison k H w w f g j hi
    (jetWeightRelativeToTangent_injective k H w w (e w)) h
  exact ⟨g, quasiIso_finiteJetWeight_of_comparison k H hH w w le_rfl f g j h h₀⟩

section RankTwo

variable (K : Type) [Field K] [CharZero K]

local notation "SL" => SpecialLinear.coordinateHopfAlgebra K 2
local notation "PGL" => ProjectiveGeneralLinear.coordinateHopfAlgebra 2 K

/-- Special-linear Step B reduces to constant Lie invariance of the mapped cochains. -/
theorem sl2FiniteJetWeightComparison_of_invariant
    (hSL : ∀ N w, ConstantInvariantComparison K SL N w (sl2JetKernelLieEquivPositiveCurrent K N)) :
    FiniteJetWeightComparison K SL :=
  finiteJetWeightComparison_of_currentEquiv K SL ((linearlyReductiveCommHopfAlgProperty_iff K _).mp
      (SpecialLinear.linearlyReductiveCommHopfAlgProperty_coordinateHopfAlgebra K 2))
    (sl2JetKernelLieEquivPositiveCurrent K)
    (fun N ↦ quasiIso_hochschildToTangentCE K _ (sl2JetKernelPolynomialEquiv K N))
    (fun N ↦ sl2JetTangent_rescale_positiveMode K N 2) hSL

/-- Projective-linear Step B reduces to constant Lie invariance of the mapped cochains. -/
theorem pgl2FiniteJetWeightComparison_of_invariant
    (hPGL : ∀ N w,
      ConstantInvariantComparison K PGL N w (pgl2JetKernelLieEquivPositiveCurrent K N)) :
    FiniteJetWeightComparison K PGL :=
  finiteJetWeightComparison_of_currentEquiv K PGL ((linearlyReductiveCommHopfAlgProperty_iff K _).mp
      (ProjectiveGeneralLinear.linearlyReductiveCommHopfAlgProperty_coordinateHopfAlgebra 2 K))
    (fun N ↦ pgl2JetKernelLieEquivPositiveCurrent K N)
    (fun N ↦ quasiIso_hochschildToTangentCE K _ (pgl2JetKernelPolynomialEquiv K N))
    (fun N ↦ pgl2JetTangent_rescale_positiveMode K N 2) hPGL

end RankTwo

end ExoticS4.ArcGroup.Reduction
