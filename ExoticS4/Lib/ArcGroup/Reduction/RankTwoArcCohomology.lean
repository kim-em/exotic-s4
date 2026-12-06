/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ExoticS4.Lib.ArcGroup.Reduction.ConstantLieInvariants
public import ExoticS4.Lib.ArcGroup.Reduction.RankTwoRelativeComparison

/-!
# Characteristic-zero cohomology of the rank-two arc groups

X Lemma 7.9 (lines 4830–4913) in characteristic zero follows from the
finite relative comparisons, weight stabilization, and relative vanishing.
-/

public section

namespace ExoticS4.ArcGroup

open Reduction TauCeti

/-- The characteristic-zero part of X Lemma 7.9. The positive-degree rational
cohomology of both rank-two arc groups vanishes over any characteristic-zero field. -/
theorem cohomologyOfRankTwoArcs (k : Type) [Field k] [CharZero k] :
    CohomologyOfRankTwoArcs k :=
  cohomologyOfRankTwoArcs_of_finiteJetWeightComparison k
    (sl2FiniteJetWeightComparison_of_invariant k fun N w n x ↦
      sl2JetTangentCE_lie_invariant k N _ (fixedJetWeightCochain_arcFixed k N w n x))
    (pgl2FiniteJetWeightComparison_of_invariant k fun N w n x ↦
      pgl2JetTangentCE_lie_invariant k N _ (fixedJetWeightCochain_arcFixed k N w n x))

end ExoticS4.ArcGroup
