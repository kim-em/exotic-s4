/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Jet
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Yoneda
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Kernel

/-!
# The coordinate Hopf algebra of the arc congruence kernel

For the characteristic-zero route to X Lemma 7.9 (lines 4830–4913), the
splitting of evaluation at zero must exist on coordinate Hopf algebras.
Yoneda recovers it from the natural evaluation and constant-loop maps.
The quotient below represents the kernel over every test algebra.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti WithConv
open scoped TensorProduct

namespace ExoticS4.ArcGroup.Reduction

universe u

variable (k H : Type u) [CommRing k] [CommRing H] [HopfAlgebra k H]

/-- Evaluation of arcs at zero as a natural map of group-valued points. -/
def arcEvaluationPoints :
    HopfAlgebra.pointsFunctor (R := k) (H := HopfAlgebra.positiveLoopHopfAlgebra k H) ⟶
      HopfAlgebra.pointsFunctor (R := k) (H := H) where
  app R := GrpCat.ofHom ((HopfAlgebra.positiveLoopEvalZero k H R).comp
    (HopfAlgebra.positiveLoopPointsMulEquiv k H R).toMonoidHom)
  naturality {R S} f := by
    ext g
    exact (congrArg (HopfAlgebra.positiveLoopEvalZero k H S)
      (HopfAlgebra.positiveLoopPointsMulEquiv_naturality f.hom g)).trans
        (HopfAlgebra.positiveLoopEvalZero_naturality f.hom _)

/-- The coordinate Hopf morphism representing evaluation at zero. -/
def arcEvaluation : H →ₐc[k] HopfAlgebra.positiveLoopHopfAlgebra k H :=
  (CommHopfAlgCat.homOfPointsMap
    (H := _root_.CommHopfAlgCat.of k (HopfAlgebra.positiveLoopHopfAlgebra k H))
    (K := _root_.CommHopfAlgCat.of k H) (arcEvaluationPoints k H)).hom

/-- Constant arcs as a natural map of group-valued points. -/
def constantArcPoints :
    HopfAlgebra.pointsFunctor (R := k) (H := H) ⟶
      HopfAlgebra.pointsFunctor (R := k) (H := HopfAlgebra.positiveLoopHopfAlgebra k H) where
  app R := GrpCat.ofHom (((HopfAlgebra.positiveLoopPointsMulEquiv k H R).symm.toMonoidHom).comp
    (HopfAlgebra.constantPositiveLoop k H R))
  naturality {R S} f := by
    ext g
    change WithConv (H →ₐ[k] R) at g
    change (HopfAlgebra.positiveLoopPointsMulEquiv k H S).symm
      (HopfAlgebra.constantPositiveLoop k H S (AlgHom.mapValue f.hom g)) =
      AlgHom.mapValue f.hom ((HopfAlgebra.positiveLoopPointsMulEquiv k H R).symm
        (HopfAlgebra.constantPositiveLoop k H R g))
    apply (HopfAlgebra.positiveLoopPointsMulEquiv k H S).injective
    rw [MulEquiv.apply_symm_apply, HopfAlgebra.positiveLoopPointsMulEquiv_naturality,
      MulEquiv.apply_symm_apply]
    apply ofConv_injective
    refine AlgHom.ext fun h => ?_
    simp [HopfAlgebra.ofConv_constantPositiveLoop_apply, AlgHom.mapValue_apply,
      ofConv_toConv, PowerSeries.mapAlgHom_apply, PowerSeries.map_C]

/-- The coordinate Hopf morphism representing inclusion of constant arcs. -/
def constantArc : HopfAlgebra.positiveLoopHopfAlgebra k H →ₐc[k] H :=
  (CommHopfAlgCat.homOfPointsMap
    (H := _root_.CommHopfAlgCat.of k H)
    (K := _root_.CommHopfAlgCat.of k (HopfAlgebra.positiveLoopHopfAlgebra k H))
    (constantArcPoints k H)).hom

/-- Evaluation of the recovered morphism on arbitrary algebra-valued points. -/
theorem arcEvaluation_points (R : CommAlgCat.{u} k)
    (g : WithConv (HopfAlgebra.positiveLoopHopfAlgebra k H →ₐ[k] R)) :
    BialgHom.mapDomain (arcEvaluation k H) g =
      HopfAlgebra.positiveLoopEvalZero k H R
        (HopfAlgebra.positiveLoopPointsMulEquiv k H R g) := by
  exact congrArg (fun α => α.app R g)
    (CommHopfAlgCat.mapPointsFunctor_homOfPointsMap
      (H := _root_.CommHopfAlgCat.of k (HopfAlgebra.positiveLoopHopfAlgebra k H))
      (K := _root_.CommHopfAlgCat.of k H) (arcEvaluationPoints k H))

/-- The recovered constant morphism really gives constant power series. -/
theorem constantArc_points (R : CommAlgCat.{u} k) (g : WithConv (H →ₐ[k] R)) :
    BialgHom.mapDomain (constantArc k H) g =
      (HopfAlgebra.positiveLoopPointsMulEquiv k H R).symm
        (HopfAlgebra.constantPositiveLoop k H R g) := by
  exact congrArg (fun α => α.app R g)
    (CommHopfAlgCat.mapPointsFunctor_homOfPointsMap
      (H := _root_.CommHopfAlgCat.of k H)
      (K := _root_.CommHopfAlgCat.of k (HopfAlgebra.positiveLoopHopfAlgebra k H))
      (constantArcPoints k H))

/-- Constants split evaluation, on the actual coordinate Hopf algebras. -/
theorem constantArc_comp_arcEvaluation :
    (constantArc k H).comp (arcEvaluation k H) = BialgHom.id k H := by
  have h := arcEvaluation_points k H (CommAlgCat.of k H)
    (BialgHom.mapDomain (constantArc k H) (toConv (AlgHom.id k H)))
  conv_rhs at h => rw [constantArc_points, MulEquiv.apply_symm_apply,
    HopfAlgebra.positiveLoopEvalZero_constantPositiveLoop]
  rw [← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp] at h
  exact BialgHom.coe_toAlgHom_injective (by
    simpa only [BialgHom.mapDomain_apply, ofConv_toConv, AlgHom.id_comp, BialgHom.id_toAlgHom] using
      congrArg ofConv h)

/-- Coordinate Hopf algebra of the scheme-theoretic first congruence kernel. -/
abbrev arcKernelHopfAlgebra :=
  HopfAlgebra.positiveLoopHopfAlgebra k H ⧸
    (CommHopfAlgCat.kernelHopfIdeal (_root_.CommHopfAlgCat.ofHom
      (R := k) (X := H) (Y := HopfAlgebra.positiveLoopHopfAlgebra k H) (arcEvaluation k H))).toIdeal

/-- Coordinate quotient representing inclusion of `K₁` into the arc group. -/
def arcKernelInclusion : HopfAlgebra.positiveLoopHopfAlgebra k H →ₐc[k]
    arcKernelHopfAlgebra k H :=
  (CommHopfAlgCat.mkQuotient
    (_root_.CommHopfAlgCat.of k (HopfAlgebra.positiveLoopHopfAlgebra k H))
    (CommHopfAlgCat.kernelHopfIdeal (_root_.CommHopfAlgCat.ofHom
      (R := k) (X := H) (Y := HopfAlgebra.positiveLoopHopfAlgebra k H) (arcEvaluation k H)))).hom

end ExoticS4.ArcGroup.Reduction
