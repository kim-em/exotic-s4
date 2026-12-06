/-
Finite jet pullback on the scheme-theoretic first congruence kernel.
-/
module

public import ExoticS4.Lib.ArcGroup.Reduction.KernelResolution
public import ExoticS4.Lib.ArcGroup.Unipotent.ArcKernelJets

/-!
# Pullback from the finite congruence kernels

For the fixed-weight passage in X Lemma 7.9 (lines 4898–4909), use the
coordinate Hopf map from the finite kernel to the arc kernel. The map is
injective for formally smooth groups, by lifting the universal point.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti WithConv
open scoped PowerSeries

namespace ExoticS4.ArcGroup.Reduction

open Unipotent


variable (k H : Type) [CommRing k] [CommRing H] [HopfAlgebra k H]

/-- The arc represented by an algebra-valued point of the kernel. -/
def kernelArc {R : Type} [CommRing R] [Algebra k R]
    (x : WithConv (arcKernelHopfAlgebra k H →ₐ[k] R)) :
    WithConv (H →ₐ[k] R⟦X⟧) :=
  HopfAlgebra.positiveLoopPointsMulEquiv k H R (BialgHom.mapDomain (arcKernelInclusion k H) x)

theorem kernelArc_natural {R S : Type} [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] (φ : R →ₐ[k] S)
    (x : WithConv (arcKernelHopfAlgebra k H →ₐ[k] R)) :
    kernelArc k H (AlgHom.mapValue φ x) =
      AlgHom.mapValue (PowerSeries.mapAlgHom φ) (kernelArc k H x) := by
  simp only [kernelArc, BialgHom.mapDomain_mapValue_apply,
    HopfAlgebra.positiveLoopPointsMulEquiv_naturality]

theorem kernelArc_eq {R : Type} [CommRing R] [Algebra k R]
    (x : WithConv (arcKernelHopfAlgebra k H →ₐ[k] R)) :
    kernelArc k H x = (arcKernelPointsEquiv k H (CommAlgCat.of k R) x).val :=
  rfl

/-- The map on points represented by finite-jet pullback. -/
def kernelJetPoints {R : Type} [CommRing R] [Algebra k R] (N : ℕ) :
    WithConv (arcKernelHopfAlgebra k H →ₐ[k] R) →*
      WithConv (jetKernelHopfAlgebra k H N →ₐ[k] R) :=
  (jetKernelPointsEquiv k H R N).symm.toMonoidHom.comp
    ((arcKernelJetProjection k H R N).comp
      ((MulEquiv.subgroupCongr (firstJetProjection_ker k H R).symm).toMonoidHom.comp
        (arcKernelPointsEquiv k H (CommAlgCat.of k R)).toMonoidHom))

theorem jetKernelPointsInclusion_kernelJetPoints {R : Type} [CommRing R] [Algebra k R]
    (N : ℕ) (x : WithConv (arcKernelHopfAlgebra k H →ₐ[k] R)) :
    jetKernelPointsInclusion k H R N (kernelJetPoints k H N x) =
      HopfAlgebra.jetProjection k H R (N + 1) (kernelArc k H x) := by
  change (jetKernelPointsEquiv k H R N
    ((jetKernelPointsEquiv k H R N).symm _)).val = _
  rw [MulEquiv.apply_symm_apply]
  rfl

theorem kernelJetPoints_natural {R S : Type} [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] (φ : R →ₐ[k] S) (N : ℕ)
    (x : WithConv (arcKernelHopfAlgebra k H →ₐ[k] R)) :
    kernelJetPoints k H N (AlgHom.mapValue φ x) = AlgHom.mapValue φ (kernelJetPoints k H N x) := by
  apply jetKernelPointsInclusion_injective k H S N
  rw [jetKernelPointsInclusion_naturality, jetKernelPointsInclusion_kernelJetPoints,
    jetKernelPointsInclusion_kernelJetPoints, kernelArc_natural,
    HopfAlgebra.jetProjection_naturality]

/-- The natural jet projection of the represented first congruence kernels. -/
def kernelJetPointsMap (N : ℕ) :
    HopfAlgebra.pointsFunctor (R := k) (H := arcKernelHopfAlgebra k H) ⟶
      HopfAlgebra.pointsFunctor (R := k) (H := jetKernelHopfAlgebra k H N) where
  app _ := GrpCat.ofHom (kernelJetPoints k H N)
  naturality {_R _S} f := GrpCat.ext fun x => kernelJetPoints_natural k H f.hom N x

/-- Coordinate pullback along the projection to the finite kernel. -/
def kernelJetPullback (N : ℕ) :
    jetKernelHopfAlgebra k H N →ₐc[k] arcKernelHopfAlgebra k H :=
  (CommHopfAlgCat.homOfPointsMap
    (H := _root_.CommHopfAlgCat.of k (arcKernelHopfAlgebra k H))
    (K := _root_.CommHopfAlgCat.of k (jetKernelHopfAlgebra k H N))
    (kernelJetPointsMap k H N)).hom

theorem kernelJetPullback_points (R : CommAlgCat k)
    (N : ℕ) (x : WithConv (arcKernelHopfAlgebra k H →ₐ[k] R)) :
    BialgHom.mapDomain (kernelJetPullback k H N) x = kernelJetPoints k H N x := by
  have h := congrArg (fun α => α.app R x)
    (CommHopfAlgCat.mapPointsFunctor_homOfPointsMap
      (H := _root_.CommHopfAlgCat.of k (arcKernelHopfAlgebra k H))
      (K := _root_.CommHopfAlgCat.of k (jetKernelHopfAlgebra k H N))
      (kernelJetPointsMap k H N))
  rw [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply] at h
  change toConv (x.ofConv.comp (kernelJetPullback k H N).toAlgHom) =
    kernelJetPoints k H N x at h
  rw [BialgHom.mapDomain_apply]
  exact h

/-- Successive finite cutoffs pull back compatibly to the arc kernel. -/
theorem kernelJetPullback_comp_truncation (N : ℕ) :
    (kernelJetPullback k H (N + 1)).comp (jetKernelTruncation k H N) =
      kernelJetPullback k H N := by
  let K := arcKernelHopfAlgebra k H
  let R := CommAlgCat.of k K
  let p : WithConv (K →ₐ[k] K) := toConv (AlgHom.id k K)
  have h : BialgHom.mapDomain (jetKernelTruncation k H N)
        (kernelJetPoints k H (N + 1) p) = kernelJetPoints k H N p := by
    apply jetKernelPointsInclusion_injective k H K N
    rw [jetKernelTruncation_points, jetKernelPointsInclusion_kernelJetPoints,
      jetKernelPointsInclusion_kernelJetPoints,
      HopfAlgebra.mapDomain_jetTruncation_jetProjection]
  rw [← kernelJetPullback_points k H R, ← kernelJetPullback_points k H R,
    ← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp] at h
  apply BialgHom.coe_toAlgHom_injective
  have hh := congrArg ofConv h
  simp only [BialgHom.mapDomain_apply, p, ofConv_toConv] at hh
  change (AlgHom.id k K).comp ((kernelJetPullback k H (N + 1)).comp
    (jetKernelTruncation k H N)).toAlgHom = (AlgHom.id k K).comp
      (kernelJetPullback k H N).toAlgHom at hh
  rw [AlgHom.id_comp, AlgHom.id_comp] at hh
  exact hh

theorem kernelJetPoints_surjective [Algebra.FormallySmooth k H]
    (R : Type) [CommRing R] [Algebra k R] (N : ℕ) :
    Function.Surjective (kernelJetPoints k H (R := R) N) :=
  (jetKernelPointsEquiv k H R N).symm.surjective.comp
    ((arcKernelJetProjection_surjective k H R N).comp
      ((MulEquiv.subgroupCongr (firstJetProjection_ker k H R).symm).surjective.comp
        (arcKernelPointsEquiv k H (CommAlgCat.of k R)).surjective))

/-- For smooth groups, finite congruence-kernel functions inject into arc-kernel functions. -/
theorem kernelJetPullback_injective [Algebra.FormallySmooth k H] (N : ℕ) :
    Function.Injective (kernelJetPullback k H N) := by
  let J := jetKernelHopfAlgebra k H N
  have h := kernelJetPoints_surjective k H J N
  obtain ⟨x, hx⟩ := h (toConv (AlgHom.id k J))
  apply Function.LeftInverse.injective (g := (x.ofConv : arcKernelHopfAlgebra k H → J))
  intro a
  change x.ofConv ((kernelJetPullback k H N).toAlgHom a) = a
  simpa only [BialgHom.mapDomain_apply, ofConv_toConv, AlgHom.comp_apply, AlgHom.id_apply] using
    DFunLike.congr_fun
      (congrArg ofConv ((kernelJetPullback_points k H (CommAlgCat.of k J) N x).trans hx)) a

end ExoticS4.ArcGroup.Reduction
