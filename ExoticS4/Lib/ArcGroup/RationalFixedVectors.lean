module

public import ExoticS4.Lib.ArcGroup.RationalProjectiveAction
public import Mathlib.RingTheory.Smooth.Basic
import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Basic
import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.SmoothConnected
import TauCeti.LinearAlgebra.TensorProduct.Separation
import TauCeti.RingTheory.FiniteType.PointSeparation
import TauCeti.RingTheory.Smooth.GeometricallyReduced
import TauCeti.RingTheory.WeilRestriction.Smooth

/-!
# Detecting positive-loop coactions on field-valued points

For a smooth affine group, each finite jet scheme is smooth and every jet
lifts to an arc. Its points over an algebraically closed extension therefore
separate functions on each jet scheme and hence on the positive loop group.
This yields a criterion for a vector in a rational loop representation to be
fixed by the coaction. For `PGL₂`, the constant torus then detects triviality
of the entire coaction in the setting of X §7, lines 4809–4826.
-/

@[expose] public section

noncomputable section

open TauCeti WithConv
open TauCeti.HopfAlgebra
open scoped PowerSeries TensorProduct

namespace ExoticS4.ArcGroup

variable {k H : Type*} [CommRing k] [CommRing H] [_root_.HopfAlgebra k H]

/-- Every point of a finite jet scheme lifts to a positive loop of a
formally smooth affine group. -/
theorem jetProjection_surjective_of_formallySmooth [Algebra.FormallySmooth k H]
    (A : Type*) [CommRing A] [Algebra k A] (N : ℕ) :
    Function.Surjective (jetProjection k H A N) := by
  intro p
  let f := (PowerSeries.jet A N).restrictScalars k
  have hf : Function.Surjective f := PowerSeries.jet_surjective
  let e := Ideal.quotientKerAlgEquivOfSurjective hf
  have hker : RingHom.ker (f : A⟦X⟧ →+* AdjoinRoot (Polynomial.X ^ N : Polynomial A)) = Ideal.span {(PowerSeries.X : A⟦X⟧) ^ N} :=
    PowerSeries.ker_jet
  have hlift : Function.Surjective
      ((Ideal.Quotient.mkₐ k (RingHom.ker (f : A⟦X⟧ →+* AdjoinRoot (Polynomial.X ^ N : Polynomial A)))).comp :
      (H →ₐ[k] A⟦X⟧) → _) := by
    rw [hker]
    exact mkₐ_span_X_pow_comp_surjective H A N
  let q := (jetPointsMulEquiv k H A N p).ofConv
  obtain ⟨g, hg⟩ := hlift (e.symm.toAlgHom.comp q)
  refine ⟨toConv g, (jetPointsMulEquiv k H A N).injective ?_⟩
  rw [jetPointsMulEquiv_jetProjection]
  apply WithConv.ofConv_injective
  ext h
  simp only [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply]
  simpa only [e, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
    Ideal.quotientKerAlgEquivOfSurjective_mk, AlgEquiv.coe_toAlgHom,
    AlgEquiv.apply_symm_apply] using congrArg e (DFunLike.congr_fun hg h)

section Smooth

variable {k H K : Type*} [Field k] [CommRing H] [_root_.HopfAlgebra k H] [Algebra.Smooth k H]
  [Field K] [Algebra k K] [IsAlgClosed K]

/-- Algebraically closed points separate functions on the positive loop
group of a smooth affine group. -/
theorem positiveLoop_eq_zero_of_forall_point (a : positiveLoopHopfAlgebra k H)
    (ha : ∀ p : positiveLoopHopfAlgebra k H →ₐ[k] K, p a = 0) : a = 0 := by
  induction a using Quotient.inductionOn with
  | _ y =>
    obtain ⟨N, a⟩ := y
    rw [← DirectLimit.Bialgebra.of_apply (f := BialgHom.natLERec (jetTruncation k H)) N a]
    suffices h : a = 0 by rw [h, map_zero]
    let _ : IsReduced (jetHopfAlgebra k H N) := isReduced_of_smooth k _
    apply eq_of_forall_algHom_apply_eq (k := k) (K := K)
    intro p
    obtain ⟨g, hg⟩ := jetProjection_surjective_of_formallySmooth K N (toConv p)
    rw [← mapDomain_of_positiveLoopPointsMulEquiv_symm] at hg
    have he := congrArg (fun z ↦ z.ofConv a) hg
    simpa only [BialgHom.mapDomain_apply_apply, DirectLimit.Bialgebra.of_apply, ofConv_toConv,
      ha, map_zero] using he.symm

variable {V : Type*} [AddCommGroup V] [Module k V] [Comodule k (positiveLoopHopfAlgebra k H) V]

/-- Fixed vectors of a rational representation of a smooth positive loop
group can be detected on arcs over any algebraically closed extension. -/
theorem coact_eq_tmul_one_iff_forall_rationalLoopAction (v : V) :
    Comodule.coact (C := positiveLoopHopfAlgebra k H) v = v ⊗ₜ[k] 1 ↔
      ∀ g : WithConv (H →ₐ[k] K⟦X⟧), rationalLoopAction k H V K g (1 ⊗ₜ[k] v) = 1 ⊗ₜ[k] v := by
  constructor
  · intro hv g
    simpa only [rationalLoopAction, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      Comodule.pointsRepresentation_apply] using
      Comodule.endOfPoint_tmul_of_coact_eq_tmul_one hv
        ((positiveLoopPointsMulEquiv k H K).symm g).ofConv (1 : K)
  · intro hv
    let B := positiveLoopHopfAlgebra k H
    let z := Comodule.coact (C := B) v - v ⊗ₜ[k] (1 : B)
    suffices h : z = 0 by exact sub_eq_zero.mp h
    apply (TensorProduct.comm k V B).injective
    rw [LinearEquiv.map_zero]
    apply tensor_eq_zero_of_forall_rTensor_eq_zero
      (fun p : B →ₐ[k] K ↦ p.toLinearMap) (fun a ha ↦ positiveLoop_eq_zero_of_forall_point a ha)
    intro p
    rw [← Comodule.pointCochain_comm, TensorProduct.comm_comm]
    change Comodule.pointCochain V p (Comodule.coact v - v ⊗ₜ[k] (1 : B)) = 0
    rw [map_sub, Comodule.pointCochain_tmul, map_one, sub_eq_zero]
    have hp := hv (positiveLoopPointsMulEquiv k H K (toConv p))
    simpa only [rationalLoopAction, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.symm_apply_apply, Comodule.pointsRepresentation_apply, ofConv_toConv,
      Comodule.endOfPoint_tmul, one_smul, Comodule.pointCochain_apply] using hp

end Smooth

/-- If the constant diagonal acts trivially, the rational coaction of the
positive projective loop group itself is trivial. -/
theorem projectiveLoop_coact_eq_tmul_one_of_constant_torus {k V : Type*} [Field k] [IsAlgClosed k]
    [AddCommGroup V] [Module k V]
    [Comodule k (positiveLoopHopfAlgebra k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)) V]
    (h2 : (2 : k) ≠ 0)
    (htorus : ∀ (u : kˣ) (x : k ⊗[k] V),
      rationalLoopAction k _ V k (projectiveMatrixPoint k _ (constantArcDiagonal u)) x = x)
    (v : V) : Comodule.coact (C := positiveLoopHopfAlgebra k
      (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)) v = v ⊗ₜ[k] 1 :=
  (coact_eq_tmul_one_iff_forall_rationalLoopAction (K := k) v).2 fun g ↦
    rationalProjectiveLoopAction_eq_self_of_constant_torus h2 htorus g (1 ⊗ₜ[k] v)

end ExoticS4.ArcGroup
