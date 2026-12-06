/-
An ambient collar field preserving the original framing (F l.692-713).
-/
module

public import ExoticS4.Lib.Movie.Germs
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
public import TauCeti.Geometry.Manifold.VectorField.Chart.PartialDiffeomorph
public import TauCeti.Geometry.Manifold.VectorField.ModelChart
public import TauCeti.Geometry.Manifold.MFDeriv.Localized
public import TauCeti.Geometry.Manifold.RegularValue.Open
public import TauCeti.Topology.Algebra.Module.FiniteDimension

import all Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# A joint collar field at a transverse cut

Complete the joint derivative of the framing and height to local coordinates.
Pulling back vertical translation gives a collar vector field that keeps the
full framing function constant. A convex patching argument combines this field
with the ordinary height field away from the cut sheet.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set Filter Function TauCeti
open scoped Manifold ContDiff Topology

variable {X : ClosedSmooth4} {f : X → E2} {height : X → ℝ}

/-- F l.692-713: near a joint regular point there is a smooth field with
unit negative height derivative and zero derivative of the original defining map. -/
private theorem exists_jointCutField_near {U : Set X} (hU : IsOpen U)
    {x : X} (hx : x ∈ U) (hf : ContMDiffOn (𝓡 4) 𝓘(ℝ, E2) ∞ f U)
    (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ height)
    (hj : Function.Surjective ((mfderiv (𝓡 4) 𝓘(ℝ, E2) f x).prod
      (mfderiv (𝓡 4) 𝓘(ℝ, ℝ) height x))) :
    ∃ V ∈ 𝓝 x, ∃ s : (y : X) → TangentSpace (𝓡 4) y,
      ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞ (fun y => (⟨y, s y⟩ : TangentBundle (𝓡 4) X)) V ∧
      ∀ y ∈ V, mvfderiv (𝓡 4) height y (s y) = -1 ∧ mvfderiv (𝓡 4) f y (s y) = 0 := by
  obtain ⟨A, hA⟩ := ContinuousLinearMap.exists_isInvertible_prod_of_surjective
    (F := ℝ) hj (by simp : Module.finrank ℝ ℝ + Module.finrank ℝ (E2 × ℝ) = Module.finrank ℝ E4)
  obtain ⟨g, hg, -, -, -, hgD⟩ := exists_contMDiff_hasCompactSupport_mvfderiv_eq
    (I := 𝓡 4) x 0 A (hU.mem_nhds hx)
  let coord : X → ℝ × (E2 × ℝ) := fun y => (g y, f y, height y)
  have hcoord : ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ × (E2 × ℝ)) ∞ coord U :=
    hg.contMDiffOn.prodMk_space (hf.prodMk_space hh.contMDiffOn)
  have hcoordD' (y : X) (hy : y ∈ U) (v : TangentSpace (𝓡 4) y) :
      mfderiv (𝓡 4) 𝓘(ℝ, ℝ × (E2 × ℝ)) coord y v =
        (mvfderiv (𝓡 4) g y v, mvfderiv (𝓡 4) f y v, mvfderiv (𝓡 4) height y v) := by
    have hgy := (hg y).mdifferentiableAt (by simp)
    have hfy := (hf.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)
    have hhy := (hh y).mdifferentiableAt (by simp)
    change mvfderiv (𝓡 4) (fun z => (g z, f z, height z)) y v = _
    rw [hgy.mvfderiv_prodMk_apply (hfy.prodMk_space hhy), hfy.mvfderiv_prodMk_apply hhy]
  have hcoordD : (mfderiv (𝓡 4) 𝓘(ℝ, ℝ × (E2 × ℝ)) coord x).IsInvertible :=
    let hD : mfderiv (𝓡 4) 𝓘(ℝ, ℝ × (E2 × ℝ)) coord x =
        A.prod ((mfderiv (𝓡 4) 𝓘(ℝ, E2) f x).prod (mfderiv (𝓡 4) 𝓘(ℝ, ℝ) height x)) :=
      ContinuousLinearMap.ext fun v => (hcoordD' x hx v).trans (by rw [hgD]; rfl)
    hD.symm ▸ hA
  obtain ⟨L, hL⟩ := hcoordD
  obtain ⟨Φ, hxΦ, hΦ⟩ := isLocalDiffeomorphAt_of_mfderiv_eq hcoord hU hx
    BoundarylessManifold.isInteriorPoint (by simp) hL
  let w : ℝ × (E2 × ℝ) := (0, 0, -1)
  obtain ⟨b, hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport
    (I := 𝓘(ℝ, ℝ × (E2 × ℝ))) (Φ x)).mem_iff.1
    (Φ.open_target.mem_nhds (Φ.map_source hxΦ))
  let Z := fun z => b z • w
  have hZ : ContDiff ℝ ∞ Z := (b.contMDiff.contDiff).smul contDiff_const
  obtain ⟨v, hv, -, hpush⟩ := Φ.exists_contMDiff_mfderiv_apply_eq (m := ∞) (by simp) hZ
    b.hasCompactSupport.smul_right
    ((tsupport_smul_subset_left _ _).trans hb.2)
  let V := (Φ.source ∩ U) ∩ {y | b (Φ y) = 1}
  have hV : V ∈ 𝓝 x := Filter.inter_mem
    (Filter.inter_mem (Φ.open_source.mem_nhds hxΦ) (hU.mem_nhds hx))
    ((Φ.contMDiffOn.contMDiffAt (Φ.open_source.mem_nhds hxΦ)).continuousAt.eventually
      b.eventuallyEq_one)
  refine ⟨V, hV, v, hv.contMDiffOn, fun y hy => ?_⟩
  have he : mfderiv (𝓡 4) 𝓘(ℝ, ℝ × (E2 × ℝ)) coord y =
      mfderiv (𝓡 4) 𝓘(ℝ, ℝ × (E2 × ℝ)) Φ y :=
    (Filter.eventuallyEq_of_mem (Φ.open_source.mem_nhds hy.1.1) hΦ).mfderiv_eq
  have hvec := (hcoordD' y hy.1.2 (v y)).symm.trans
    ((congrArg (fun D : E4 →L[ℝ] ℝ × (E2 × ℝ) => D (v y)) he).trans
      ((hpush y hy.1.1).trans (by change b (Φ y) • w = w; rw [hy.2, one_smul])))
  exact ⟨congrArg (fun z : ℝ × (E2 × ℝ) => z.2.2) hvec,
    congrArg (fun z : ℝ × (E2 × ℝ) => z.2.1) hvec⟩

/-- F l.692-713: build an ambient descending collar field with unit speed
on a closed regular region and with constant framing on a closed joint-regular
region. The two regions can overlap or one can contain the other. -/
theorem exists_compatibleCutField {A B U : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (hU : IsOpen U) (hAU : A ⊆ U) (hf : ContMDiffOn (𝓡 4) 𝓘(ℝ, E2) ∞ f U)
    (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ height)
    (hBreg : ∀ x ∈ B, IsRegularPoint (𝓡 4) 𝓘(ℝ, ℝ) height x)
    (hAreg : ∀ x ∈ A, Function.Surjective ((mfderiv (𝓡 4) 𝓘(ℝ, E2) f x).prod
      (mfderiv (𝓡 4) 𝓘(ℝ, ℝ) height x))) :
    ∃ s : (x : X) → TangentSpace (𝓡 4) x,
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (fun x => (⟨x, s x⟩ : TangentBundle (𝓡 4) X)) ∧
      (∀ x, mvfderiv (𝓡 4) height x (s x) ≤ 0) ∧
      (∀ x ∈ B, mvfderiv (𝓡 4) height x (s x) = -1) ∧
      ∀ x ∈ A, mvfderiv (𝓡 4) f x (s x) = 0 := by
  let t (x : X) : Set (TangentSpace (𝓡 4) x) := {v |
    mvfderiv (𝓡 4) height x v ≤ 0 ∧
    (x ∈ B → mvfderiv (𝓡 4) height x v = -1) ∧
    (x ∈ A → mvfderiv (𝓡 4) f x v = 0)}
  have hcv (x : X) : Convex ℝ (t x) := by
    intro v hv w hw a b ha hb hab
    simp only [t, mem_ofPred_eq, map_add, map_smul, smul_eq_mul] at hv hw ⊢
    exact ⟨add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hv.1)
      (mul_nonpos_of_nonneg_of_nonpos hb hw.1),
      fun hx => by simp only [hv.2.1 hx, hw.2.1 hx, mul_neg_one, ← neg_add, hab],
      fun hx => by simp only [hv.2.2 hx, hw.2.2 hx, smul_zero, add_zero]⟩
  have hloc (x : X) : ∃ D ∈ 𝓝 x, ∃ v : (y : X) → TangentSpace (𝓡 4) y,
      ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞ (fun y => (⟨y, v y⟩ : TangentBundle (𝓡 4) X)) D ∧
      ∀ y ∈ D, v y ∈ t y := by
    by_cases hxA : x ∈ A
    · obtain ⟨D, hD, v, hv, hd⟩ :=
        exists_jointCutField_near hU (hAU hxA) hf hh (hAreg x hxA)
      exact ⟨D, hD, v, hv, fun y hy =>
        let ⟨hdescent, hframe⟩ := hd y hy
        ⟨hdescent.trans_le (by norm_num), fun _ => hdescent, fun _ => hframe⟩⟩
    · by_cases hxB : x ∈ B
      · obtain ⟨D, hD, v, hv, hd⟩ := exists_mem_nhds_contMDiffOn_mvfderiv_eq_neg_one hh
          (isRegularPoint_iff_mvfderiv_ne_zero.mp (hBreg x hxB))
        exact ⟨D ∩ Aᶜ, Filter.inter_mem hD (hA.isOpen_compl.mem_nhds hxA), v,
          hv.mono inter_subset_left, fun y hy =>
            let hdescent := hd y hy.1
            ⟨hdescent.trans_le (by norm_num), fun _ => hdescent, fun ya => (hy.2 ya).elim⟩⟩
      · exact ⟨Aᶜ ∩ Bᶜ, Filter.inter_mem (hA.isOpen_compl.mem_nhds hxA)
          (hB.isOpen_compl.mem_nhds hxB), fun _ => 0,
          (Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 4) : X → Type _)).contMDiffOn,
          fun _ hy => ⟨by rw [map_zero], fun yB => (hy.2 yB).elim, fun yA => (hy.1 yA).elim⟩⟩
  obtain ⟨s, hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local (𝓡 4)
    (n := ⊤) (TangentSpace (𝓡 4)) t hcv hloc
  exact ⟨s, s.contMDiff, fun x => (hs x).1, fun x hx => (hs x).2.1 hx,
    fun x hx => (hs x).2.2 hx⟩

/-- F l.692-713: the entire compact regular face has a unit-speed field in
an open neighborhood. On a neighborhood of the actual cut sheet the same
field preserves the complete defining differential. -/
theorem exists_framedCutField (S : SurfaceData X) {hole : Set X} (hS : IsFramedSurface S hole)
    (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ height)
    (hreg : IsRegularValue (𝓡 4) 𝓘(ℝ, ℝ) height 0)
    (ht : ∀ x ∈ S.carrier, height x = 0 →
      Function.Surjective ((mfderiv (𝓡 4) 𝓘(ℝ, E2) S.f x).prod
        (mfderiv (𝓡 4) 𝓘(ℝ, ℝ) height x))) :
    ∃ s : (x : X) → TangentSpace (𝓡 4) x,
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (fun x => (⟨x, s x⟩ : TangentBundle (𝓡 4) X)) ∧
      (∀ x, mvfderiv (𝓡 4) height x (s x) ≤ 0) ∧
      (∃ V, IsOpen V ∧ height ⁻¹' {0} ⊆ V ∧ ∀ x ∈ V, mvfderiv (𝓡 4) height x (s x) = -1) ∧
      ∃ W, IsOpen W ∧ S.carrier ∩ height ⁻¹' {0} ⊆ W ∧
        ContMDiffOn (𝓡 4) 𝓘(ℝ, E2) ∞ S.f W ∧ ∀ x ∈ W, mvfderiv (𝓡 4) S.f x (s x) = 0 := by
  obtain ⟨U, hU, hSU, hlocal⟩ := hS.exists_open_germ
  let K := height ⁻¹' {0}
  let D := 𝓘(ℝ, E2).prod 𝓘(ℝ, ℝ)
  let g : X → E2 × ℝ := fun x => (S.f x, height x)
  let J := {x | IsRegularPoint (𝓡 4) D g x}
  have hf : ContMDiffOn (𝓡 4) 𝓘(ℝ, E2) ∞ S.f U :=
    fun x hx => (hlocal x hx).1.contMDiffWithinAt
  have hg : ContMDiffOn (𝓡 4) D ∞ g U := hf.prodMk hh.contMDiffOn
  have hJ (x : X) (hx : x ∈ U) : x ∈ J ↔
      Function.Surjective ((mfderiv (𝓡 4) 𝓘(ℝ, E2) S.f x).prod
        (mfderiv (𝓡 4) 𝓘(ℝ, ℝ) height x)) := by
    change IsRegularPoint (𝓡 4) D g x ↔ _
    rw [isRegularPoint_iff, mfderiv_prodMk
      (((hlocal x hx).1).mdifferentiableAt (by simp)) ((hh x).mdifferentiableAt (by simp))]
    exact Iff.rfl
  have hcover : S.carrier ∩ K ⊆ interior (U ∩ J) := fun x hx =>
    let hxU := hSU hx.1
    let hr : IsRegularPoint (𝓡 4) D g x := (hJ x hxU).2 (ht x hx.1 hx.2)
    mem_interior_iff_mem_nhds.mpr (Filter.inter_mem (hU.mem_nhds hxU)
      (hr.eventually_isRegularPoint (hg.contMDiffAt (hU.mem_nhds hxU)) (by simp)))
  have hK : IsClosed K := isClosed_singleton.preimage hh.continuous
  let : LocallyCompactSpace X := Manifold.locallyCompact_of_finiteDimensional (𝓡 4)
  obtain ⟨A, hA, hKA, hAJ⟩ :=
    exists_compact_between (hS.isClosed.inter hK).isCompact isOpen_interior hcover
  obtain ⟨B, hB, hKB, hBr⟩ := exists_compact_between hK.isCompact
    (isOpen_setOf_isRegularPoint hh (by simp)) (fun _ hx => hreg.isRegularPoint hx)
  exact let hAU : A ⊆ U := fun _ hx => (interior_subset (hAJ hx)).1
    let ⟨s, hs, hnonpos, hheight, hframe⟩ := exists_compatibleCutField hA.isClosed hB.isClosed hU
      hAU hf hh hBr (fun x hx => (hJ x (hAU hx)).1 (interior_subset (hAJ hx)).2)
    ⟨s, hs, hnonpos,
      ⟨interior B, isOpen_interior, hKB, fun x hx => hheight x (interior_subset hx)⟩,
      interior A, isOpen_interior, hKA, hf.mono (interior_subset.trans hAU),
      fun x hx => hframe x (interior_subset hx)⟩

end ExoticS4.Movie
