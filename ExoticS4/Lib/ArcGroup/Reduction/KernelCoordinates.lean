/-
Loop rotation and finite cutoffs for the coordinate ring of the arc kernel.
-/
module

public import ExoticS4.Lib.ArcGroup.Reduction.JetPullback
public import ExoticS4.Lib.ArcGroup.Reduction.RotationWeights
public import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# Arc kernel coordinates

The coefficients of the universal kernel arc generate its coordinate ring,
and a coefficient of degree at most N comes from the Nth finite kernel.
For X Lemma 7.9 (lines 4898–4909) this realizes each nonnegative rotation
weight at a finite cutoff.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti WithConv
open scoped PowerSeries

namespace ExoticS4.ArcGroup.Reduction

open Unipotent

variable (k H : Type) [CommRing k] [CommRing H] [HopfAlgebra k H]

local notation "K" => arcKernelHopfAlgebra k H

/-- Coefficients of the universal kernel arc. -/
def kernelCoefficient (i : ℕ) (h : H) : K :=
  PowerSeries.coeff i ((kernelArc k H (toConv (AlgHom.id k K))).ofConv h)

theorem kernelCoefficient_apply {R : Type} [CommRing R] [Algebra k R]
    (p : K →ₐ[k] R) (i : ℕ) (h : H) :
    p (kernelCoefficient k H i h) =
      PowerSeries.coeff i ((kernelArc k H (toConv p)).ofConv h) := by
  have hp := kernelArc_natural k H p (toConv (AlgHom.id k K))
  rw [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_id] at hp
  rw [hp, AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply,
    PowerSeries.mapAlgHom_apply, PowerSeries.coeff_map]
  rfl

/-- Coefficients of degree at most N pull back from the Nth finite kernel. -/
theorem kernelCoefficient_mem_jetRange [Algebra.FormallySmooth k H]
    (N i : ℕ) (hi : i ≤ N) (h : H) :
    kernelCoefficient k H i h ∈ (kernelJetPullback k H N).toAlgHom.range := by
  let J := jetKernelHopfAlgebra k H N
  obtain ⟨p, hp⟩ := kernelJetPoints_surjective k H J N (toConv (AlgHom.id k J))
  let f : J →ₐ[k] K := (kernelJetPullback k H N).toAlgHom
  have hproj :
      kernelJetPoints k H N (AlgHom.mapValue f p) =
        kernelJetPoints k H N (toConv (AlgHom.id k K)) := by
    rw [kernelJetPoints_natural, hp, ← kernelJetPullback_points k H (CommAlgCat.of k K)]
    rw [BialgHom.mapDomain_apply, AlgHom.mapValue_apply, ofConv_toConv,
      ofConv_toConv, AlgHom.comp_id, AlgHom.id_comp]
  have hj := congrArg (jetKernelPointsInclusion k H K N) hproj
  simp only [jetKernelPointsInclusion_kernelJetPoints] at hj
  have hjet := congrArg (fun x =>
    (HopfAlgebra.jetPointsMulEquiv k H K (N + 1) x).ofConv h) hj
  rw [HopfAlgebra.jetPointsMulEquiv_jetProjection,
    HopfAlgebra.jetPointsMulEquiv_jetProjection] at hjet
  simp only [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply,
    AlgHom.restrictScalars_apply] at hjet
  have he := PowerSeries.jet_eq_jet_iff.mp hjet i (Nat.lt_succ_of_le hi)
  have hfpoint : toConv (f.comp p.ofConv) = AlgHom.mapValue f p := by
    rw [AlgHom.mapValue_apply, ofConv_toConv]
  rw [hfpoint, kernelArc_natural, AlgHom.mapValue_apply, ofConv_toConv,
    AlgHom.comp_apply, PowerSeries.mapAlgHom_apply, PowerSeries.coeff_map] at he
  exact ⟨_, he⟩

theorem kernelArc_injective {R : Type} [CommRing R] [Algebra k R] :
    Function.Injective (kernelArc k H (R := R)) :=
  fun _ _ h => (arcKernelPointsEquiv k H (CommAlgCat.of k R)).injective (Subtype.ext h)

theorem kernelArc_mem_ker {R : Type} [CommRing R] [Algebra k R]
    (x : WithConv (K →ₐ[k] R)) :
    HopfAlgebra.positiveLoopEvalZero k H R (kernelArc k H x) = 1 :=
  (arcKernelPointsEquiv k H (CommAlgCat.of k R) x).property

/-- The universal arc coefficients generate the actual first-kernel coordinate algebra. -/
theorem adjoin_kernelCoefficient :
    Algebra.adjoin k (Set.range fun p : ℕ × H => kernelCoefficient k H p.1 p.2) = ⊤ := by
  let S := Algebra.adjoin k (Set.range fun p : ℕ × H => kernelCoefficient k H p.1 p.2)
  let p : WithConv (K →ₐ[k] K) := toConv (AlgHom.id k K)
  let U : H →ₐ[k] K⟦X⟧ := (kernelArc k H p).ofConv
  let m : S⟦X⟧ →ₐ[k] K⟦X⟧ := PowerSeries.mapAlgHom S.val
  have hm : Function.Injective m := PowerSeries.map_injective S.val.toRingHom Subtype.val_injective
  have hU (h : H) : U h ∈ m.range := by
    refine ⟨PowerSeries.mk (fun i => ⟨kernelCoefficient k H i h,
      Algebra.subset_adjoin (Set.mem_range_self (i, h))⟩), ?_⟩
    apply PowerSeries.ext
    intro i
    change PowerSeries.coeff i (PowerSeries.mapAlgHom S.val _) = _
    rw [PowerSeries.mapAlgHom_apply, PowerSeries.coeff_map, PowerSeries.coeff_mk]
    rfl
  let V : H →ₐ[k] S⟦X⟧ :=
    (AlgEquiv.ofInjective m hm).symm.toAlgHom.comp (U.codRestrict _ hU)
  have hV : m.comp V = U := AlgHom.ext fun h =>
    congrArg Subtype.val ((AlgEquiv.ofInjective m hm).apply_symm_apply ⟨U h, hU h⟩)
  have hmap : AlgHom.mapValue m (toConv V) = kernelArc k H p :=
    ofConv_injective (by simpa only [AlgHom.mapValue_apply, ofConv_toConv] using hV)
  have heval : HopfAlgebra.positiveLoopEvalZero k H S (toConv V) = 1 := by
    have he := HopfAlgebra.positiveLoopEvalZero_naturality S.val (toConv V)
    change HopfAlgebra.positiveLoopEvalZero k H K (AlgHom.mapValue m (toConv V)) = _ at he
    rw [hmap, kernelArc_mem_ker, ← map_one (AlgHom.mapValue S.val)] at he
    apply ofConv_injective
    refine AlgHom.ext fun h => Subtype.val_injective ?_
    have hh := DFunLike.congr_fun (congrArg ofConv he.symm) h
    simpa only [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply,
      Subalgebra.val_apply] using hh
  let x := (arcKernelPointsEquiv k H (CommAlgCat.of k S)).symm ⟨toConv V, heval⟩
  have hx : AlgHom.mapValue S.val x = p := by
    apply kernelArc_injective k H
    rw [kernelArc_natural, kernelArc_eq]
    change AlgHom.mapValue m (arcKernelPointsEquiv k H (CommAlgCat.of k S) x).val =
      kernelArc k H p
    rw [show arcKernelPointsEquiv k H (CommAlgCat.of k S) x = ⟨toConv V, heval⟩
      from MulEquiv.apply_symm_apply _ _]
    exact ofConv_injective (by simpa only [AlgHom.mapValue_apply, ofConv_toConv] using hV)
  apply top_unique
  intro a _
  have ha := DFunLike.congr_fun (congrArg ofConv hx) a
  rw [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply] at ha
  change S.val (x.ofConv a) = a at ha
  exact ha ▸ (x.ofConv a).property

end ExoticS4.ArcGroup.Reduction
