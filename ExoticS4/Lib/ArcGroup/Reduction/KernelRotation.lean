/-
The loop-rotation action on the scheme-theoretic first congruence kernel.
-/
module

public import ExoticS4.Lib.ArcGroup.Reduction.KernelCoordinates

/-!
# Rotation on kernel functions

The endomorphism from substituting a scalar multiple of the loop parameter
preserves the first congruence kernel. Its action on coefficients gives the
coordinate-ring stabilization in X Lemma 7.9 (lines 4898–4909).
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti WithConv
open scoped PowerSeries

namespace ExoticS4.ArcGroup.Reduction

variable (k H : Type) [CommRing k] [CommRing H] [HopfAlgebra k H]

local notation "𝒦" => arcKernelHopfAlgebra k H

/-- Substitute a scalar multiple of the parameter in a power series. -/
abbrev arcRescaleSeries (r : k) (R : Type) [CommRing R] [Algebra k R] :
    R⟦X⟧ →ₐ[k] R⟦X⟧ :=
  (PowerSeries.rescaleAlgHom (algebraMap k R r)).restrictScalars k

theorem arcRescaleSeries_apply (r : k) (R : Type) [CommRing R] [Algebra k R] (x : R⟦X⟧) :
    arcRescaleSeries k r R x = PowerSeries.rescale (algebraMap k R r) x :=
  DFunLike.congr_fun (PowerSeries.coe_rescaleAlgHom _) x

theorem rescaleSeries_mem_ker {R : Type} [CommRing R] [Algebra k R]
    (r : k) (x : (HopfAlgebra.positiveLoopEvalZero k H R).ker) :
    (AlgHom.mapValue (arcRescaleSeries k r R)) x.val ∈
      (HopfAlgebra.positiveLoopEvalZero k H R).ker := by
  refine (show HopfAlgebra.positiveLoopEvalZero k H R _ = 1 from ?_)
  rw [← x.property]
  apply ofConv_injective
  refine AlgHom.ext fun h => ?_
  rw [HopfAlgebra.ofConv_positiveLoopEvalZero_apply, HopfAlgebra.ofConv_positiveLoopEvalZero_apply,
    AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply]
  rw [arcRescaleSeries_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_rescale, pow_zero, one_mul,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]

/-- Rescaling the loop parameter on kernel points over every test algebra. -/
def kernelRescalePoints (r : k) (R : Type) [CommRing R] [Algebra k R] :
    WithConv (𝒦 →ₐ[k] R) →* WithConv (𝒦 →ₐ[k] R) :=
  let e := arcKernelPointsEquiv k H (CommAlgCat.of k R)
  e.symm.toMonoidHom.comp <|
    ((AlgHom.mapValue (arcRescaleSeries k r R)).comp
      (HopfAlgebra.positiveLoopEvalZero k H R).ker.subtype).codRestrict _
      (rescaleSeries_mem_ker k H r) |>.comp e.toMonoidHom

theorem kernelArc_kernelRescalePoints (r : k) (R : Type) [CommRing R] [Algebra k R]
    (x : WithConv (𝒦 →ₐ[k] R)) :
    kernelArc k H (kernelRescalePoints k H r R x) =
      AlgHom.mapValue (arcRescaleSeries k r R) (kernelArc k H x) := by
  rw [kernelArc_eq]
  change (arcKernelPointsEquiv k H (CommAlgCat.of k R)
    ((arcKernelPointsEquiv k H (CommAlgCat.of k R)).symm _)).val = _
  rw [MulEquiv.apply_symm_apply]
  rfl

theorem kernelRescalePoints_natural (r : k) {R S : Type} [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] (φ : R →ₐ[k] S) (x : WithConv (𝒦 →ₐ[k] R)) :
    kernelRescalePoints k H r S (AlgHom.mapValue φ x) =
      AlgHom.mapValue φ (kernelRescalePoints k H r R x) := by
  apply kernelArc_injective k H
  rw [kernelArc_kernelRescalePoints, kernelArc_natural, kernelArc_natural,
    kernelArc_kernelRescalePoints]
  apply ofConv_injective
  refine AlgHom.ext fun h => ?_
  simp only [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply]
  rw [arcRescaleSeries_apply, arcRescaleSeries_apply,
    PowerSeries.mapAlgHom_apply, PowerSeries.mapAlgHom_apply]
  exact PowerSeries.rescale_algebraMap_map φ r _

/-- The natural rescaling transformation on represented kernel points. -/
def kernelRescalePointsMap (r : k) :
    HopfAlgebra.pointsFunctor (R := k) (H := 𝒦) ⟶ HopfAlgebra.pointsFunctor (R := k) (H := 𝒦)
    where
  app R := GrpCat.ofHom (kernelRescalePoints k H r R)
  naturality {_R _S} f := GrpCat.ext fun x => kernelRescalePoints_natural k H r f.hom x

/-- The coordinate Hopf algebra endomorphism for rescaling the loop parameter. -/
def kernelRescale (r : k) : 𝒦 →ₐc[k] 𝒦 :=
  (CommHopfAlgCat.homOfPointsMap (H := _root_.CommHopfAlgCat.of k 𝒦)
    (K := _root_.CommHopfAlgCat.of k 𝒦) (kernelRescalePointsMap k H r)).hom

theorem kernelRescale_points (r : k) (R : CommAlgCat k) (x : WithConv (𝒦 →ₐ[k] R)) :
    BialgHom.mapDomain (kernelRescale k H r) x = kernelRescalePoints k H r R x := by
  have h := congrArg (fun α => α.app R x)
    (CommHopfAlgCat.mapPointsFunctor_homOfPointsMap (H := _root_.CommHopfAlgCat.of k 𝒦)
      (K := _root_.CommHopfAlgCat.of k 𝒦) (kernelRescalePointsMap k H r))
  rw [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply] at h
  change toConv (x.ofConv.comp (kernelRescale k H r).toAlgHom) =
    kernelRescalePoints k H r R x at h
  rw [BialgHom.mapDomain_apply]
  exact h

theorem kernelRescale_kernelCoefficient (r : k) (i : ℕ) (h : H) :
    (kernelRescale k H r).toAlgHom (kernelCoefficient k H i h) =
      r ^ i • kernelCoefficient k H i h := by
  let p : WithConv (𝒦 →ₐ[k] 𝒦) := toConv (AlgHom.id k 𝒦)
  have hp := kernelRescale_points k H r (CommAlgCat.of k 𝒦) p
  have hl : toConv (kernelRescale k H r).toAlgHom = kernelRescalePoints k H r 𝒦 p := by
    simpa only [BialgHom.mapDomain_apply, p, ofConv_toConv, AlgHom.id_comp] using hp
  rw [kernelCoefficient_apply, hl, kernelArc_kernelRescalePoints,
    AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply]
  rw [arcRescaleSeries_apply, PowerSeries.coeff_rescale, ← map_pow, Algebra.smul_def]
  rfl

end ExoticS4.ArcGroup.Reduction
