/-
A common ambient cut collar with the actual framing (F l.692-713).
-/
module

public import ExoticS4.Lib.Movie.CutCollarField
public import ExoticS4.Lib.Movie.FramedTube
public import TauCeti.Geometry.Manifold.Diffeomorph.Basic
public import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
public import TauCeti.Geometry.Manifold.RegularValue.Level.Basic
public import TauCeti.Geometry.Manifold.SmoothEmbedding.LocalDiffeomorph
import Mathlib.Topology.Metrizable.Urysohn

/-!
# One collar for the ambient cut and the framed sheet

The flow of the compatible field retracts a neighborhood onto the cut while
preserving the defining normal map near the cut sheet. Applying the framed
tube construction to this retraction gives height as the collar coordinate.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set Filter Metric TauCeti
open scoped Manifold ContDiff Topology

variable {X : ClosedSmooth4}

/-- A uniform two-sided flow window over a compact set. -/
private theorem exists_flowWindow (φ : Flow ℝ X) {K O : Set X}
    (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) :
    ∃ ε > 0, ∃ V, IsOpen V ∧ K ⊆ V ∧ ∀ t ∈ ball 0 ε, ∀ x ∈ V, φ t x ∈ O := by
  obtain ⟨J, V, hJ, hV, h0J, hKV, hJV⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0 : ℝ))) hK
    (hO.preimage (φ.continuous continuous_fst continuous_snd)) (fun p hp => by
      rcases p with ⟨t, x⟩
      obtain ⟨rfl, hx⟩ : t = 0 ∧ x ∈ K := ⟨hp.1, hp.2⟩
      simpa only [mem_preimage, Flow.map_zero_apply] using hKO hx)
  exact let ⟨ε, hε, hεJ⟩ := Metric.isOpen_iff.mp hJ 0 (h0J rfl)
    ⟨ε, hε, V, hV, hKV, fun t ht x hx => hJV (show (t, x) ∈ J ×ˢ V from ⟨hεJ ht, hx⟩)⟩

/-- F l.692-713: a single smooth ambient retraction onto the compact regular
cut preserves the complete defining function on a neighborhood of the cut sheet. -/
theorem exists_framedCutRetraction (S : SurfaceData X) {hole : Set X}
    (hS : IsFramedSurface S hole) (height : X → ℝ)
    (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ height)
    (hreg : IsRegularValue (𝓡 4) 𝓘(ℝ, ℝ) height 0)
    (ht : ∀ x ∈ S.carrier, height x = 0 →
      Function.Surjective ((mfderiv (𝓡 4) 𝓘(ℝ, E2) S.f x).prod
        (mfderiv (𝓡 4) 𝓘(ℝ, ℝ) height x))) :
    ∃ ρ : X → X, ContMDiff (𝓡 4) (𝓡 4) ∞ ρ ∧
      (∀ x, height x = 0 → ρ x = x) ∧
      ∃ V, IsOpen V ∧ height ⁻¹' {0} ⊆ V ∧ (∀ x ∈ V, height (ρ x) = 0) ∧
      ∃ W, IsOpen W ∧ S.carrier ∩ height ⁻¹' {0} ⊆ W ∧ W ⊆ V ∧
        EqOn (S.f ∘ ρ) S.f W := by
  obtain ⟨Y, hY, -, ⟨U, hU, hKU, hYh⟩, W₀, hW₀, hSW₀, hf, hYf⟩ :=
    exists_framedCutField S hS hh hreg ht
  have hY₁ := hY.of_le (m := 1) (by simp)
  have hcomplete := isCompleteVectorField_of_isCompact_of_eq_zero_off hY₁
    isCompact_univ (fun x hx => (hx (mem_univ x)).elim)
  let φ := globalFlow Y hY₁ hcomplete
  let ρ := fun x => φ (height x) x
  have hρ : ContMDiff (𝓡 4) (𝓡 4) ∞ ρ :=
    (contMDiff_globalFlow_uncurry hcomplete (by simp) hY).comp (hh.prodMk contMDiff_id)
  let K := height ⁻¹' {0}
  have hK : IsClosed K := isClosed_singleton.preimage hh.continuous
  obtain ⟨δ, hδ, V₀, hV₀, hKV₀, hpaths⟩ := exists_flowWindow φ hK.isCompact hU hKU
  obtain ⟨η, hη, W₁, hW₁, hKW₁, hframedPaths⟩ :=
    exists_flowWindow φ (hS.isClosed.inter hK).isCompact hW₀ hSW₀
  let V := V₀ ∩ height ⁻¹' ball 0 δ
  let W := V ∩ (W₁ ∩ height ⁻¹' ball 0 η)
  have hKV : K ⊆ V := fun x hx => ⟨hKV₀ hx, (show height x = 0 from hx).symm ▸ mem_ball_self hδ⟩
  have hV : IsOpen V := hV₀.inter (isOpen_ball.preimage hh.continuous)
  have hW : IsOpen W := hV.inter (hW₁.inter (isOpen_ball.preimage hh.continuous))
  have hKW : S.carrier ∩ K ⊆ W := fun x hx =>
    ⟨hKV hx.2, hKW₁ hx, (show height x = 0 from hx.2).symm ▸ mem_ball_self hη⟩
  have hzero x (hx : x ∈ V) : height (ρ x) = 0 := by
    have hseg : uIcc 0 (height x) ⊆ ball 0 δ :=
      segment_eq_uIcc (0 : ℝ) (height x) ▸ (convex_ball 0 δ).segment_subset (mem_ball_self hδ) hx.2
    exact (apply_globalFlow_eq_sub_of_forall_mem hY₁ hcomplete hYh
      (fun t ht' => hpaths t (hseg ht') x hx.1)).trans (sub_self _)
  have hframe x (hx : x ∈ W) : S.f (ρ x) = S.f x := by
    have hd t (ht : t ∈ ball 0 η) : HasDerivAt (fun u => S.f (φ u x)) 0 t :=
      let hy := hframedPaths t ht x hx.2.1
      hYf _ hy ▸ Manifold.hasDerivAt_comp_curve
        ((hf.contMDiffAt (hW₀.mem_nhds hy)).mdifferentiableAt (by simp))
        (isMIntegralCurve_globalFlow hY₁ hcomplete x t)
    simpa only [ρ, Flow.map_zero_apply] using
      isOpen_ball.is_const_of_deriv_eq_zero (convex_ball 0 η).isPreconnected
        (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
        (fun t ht => (hd t ht).deriv) hx.2.2 (mem_ball_self hη)
  exact ⟨ρ, hρ, fun x hx => by simp only [ρ, hx, Flow.map_zero_apply],
    V, hV, hKV, hzero, W, hW, hKW, inter_subset_left, hframe⟩

/-- F l.692-713: a smooth bicollar of the whole regular cut with a single
positive width. The collar reads the actual height everywhere on its source
and reads the actual framing at the base of the collar on an open neighborhood
of the cut sheet. The positive and negative sides use the same coordinates. -/
theorem exists_framedCutCollar (S : SurfaceData X) {hole : Set X}
    (hS : IsFramedSurface S hole) (height : X → ℝ)
    (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ height)
    (hreg : IsRegularValue (𝓡 4) 𝓘(ℝ, ℝ) height 0)
    (hcut : (height ⁻¹' {0}).Nonempty)
    (ht : ∀ x ∈ S.carrier, height x = 0 →
      Function.Surjective ((mfderiv (𝓡 4) 𝓘(ℝ, E2) S.f x).prod
        (mfderiv (𝓡 4) 𝓘(ℝ, ℝ) height x))) :
    let B := {x : X // height x = 0}
    letI := regularLevelChartedSpace (fun x _ => (hh x).of_le (by simp)) hreg
      (show Module.finrank ℝ E4 - Module.finrank ℝ ℝ = 3 by simp)
    ∃ U : TopologicalSpace.Opens X, ∃ hU : height ⁻¹' {0} ⊆ U,
      ∃ Φ : PartialDiffeomorph (𝓡 4) (𝓘(ℝ, Fin 3 → ℝ).prod 𝓘(ℝ, ℝ)) U (B × ℝ) ∞,
        (∀ x : B, (⟨x, hU x.property⟩ : U) ∈ Φ.source) ∧
        (∀ x : B, (Φ.symm (x, 0) : X) = x.val) ∧
        (∃ ε > 0, univ ×ˢ closedBall (0 : ℝ) ε ⊆ Φ.target) ∧
        (∀ p ∈ Φ.target, height (Φ.symm p : X) = p.2) ∧
        ∃ W : Set U, IsOpen W ∧
          (∀ y : U, (y : X) ∈ S.carrier → height y = 0 → y ∈ W) ∧
          W ⊆ Φ.source ∧ EqOn (fun y : U => S.f (Φ y).1) (fun y : U => S.f y) W := by
  obtain ⟨ρ, hρ, hρfix, V, hV, hKV, hVheight, W, hW, hKW, _, hWframe⟩ :=
    exists_framedCutRetraction S hS height hh hreg ht
  let B := {x : X // height x = 0}
  let hn : Module.finrank ℝ E4 - Module.finrank ℝ ℝ = 3 := by simp
  let := regularLevelChartedSpace (fun x _ => (hh x).of_le (by simp)) hreg hn
  let := isManifold_regularLevel (m := ∞) (by simp) (fun x _ => hh x) hreg hn
  let : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact E4 X
  let : TopologicalSpace.MetrizableSpace X :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable X
  let : TopologicalSpace.PseudoMetrizableSpace B :=
    TopologicalSpace.PseudoMetrizableSpace.subtype {x : X | height x = 0}
  let : CompactSpace B := isCompact_iff_compactSpace.mp
    (isClosed_singleton.preimage hh.continuous).isCompact
  let : Nonempty B := ⟨⟨hcut.choose, hcut.choose_spec⟩⟩
  let U : TopologicalSpace.Opens X := ⟨V, hV⟩
  let : TopologicalSpace.PseudoMetrizableSpace U :=
    TopologicalSpace.PseudoMetrizableSpace.subtype V
  let q : B → U := fun x => ⟨x, hKV x.property⟩
  let r : U → B := fun x => ⟨ρ x, hVheight x x.property⟩
  have hB := isSmoothEmbedding_coe_regularLevel (m := ∞) (by simp) (fun x _ => hh x) hreg hn
  have hq : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin 3 → ℝ) (𝓡 4) ∞ q :=
    hB.codRestrict U (fun x => hKV x.property)
  have hr : ContMDiff (𝓡 4) 𝓘(ℝ, Fin 3 → ℝ) ∞ r :=
    hB.contMDiff_iff_comp.2 (hρ.comp contMDiff_subtypeVal)
  obtain ⟨Φ, hsource, htarget, hΦ, hheight, hbase⟩ := exists_framedTube_of_retraction hq hr
    (fun x => Subtype.ext (hρfix x x.property)) (hh.comp contMDiff_subtypeVal)
    (fun x => x.property) (fun x => (hreg.isRegularPoint (x := (q x : X)) x.property).comp
      (isRegularPoint_subtype_val (I := 𝓡 4) (U := U) (q x)))
    (by simp)
  exact ⟨U, hKV, Φ, hsource, fun x => congrArg Subtype.val (hbase x),
    exists_uniformNormalDisc (isCompact_univ : IsCompact (univ : Set B)) Φ.open_target
      (fun x _ => htarget x),
    hheight, Φ.source ∩ Subtype.val ⁻¹' W, Φ.open_source.inter (hW.preimage continuous_subtypeVal),
    fun y hy hz => ⟨hsource ⟨y, hz⟩, hKW ⟨hy, hz⟩⟩, inter_subset_left,
    fun y hy => (congrArg (fun p : B × ℝ => S.f p.1) (hΦ y)).trans (hWframe hy.2)⟩

/-- F l.580, 692-709: reflection through a regular cut fixes its base, swaps
the two height directions, and preserves the original defining map on a
neighborhood of the cut sheet. The reflection is a smooth partial
diffeomorphism on an invariant open domain. -/
theorem exists_framedCutReflection (S : SurfaceData X) {hole : Set X}
    (hS : IsFramedSurface S hole) (height : X → ℝ)
    (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ height)
    (hreg : IsRegularValue (𝓡 4) 𝓘(ℝ, ℝ) height 0)
    (hcut : (height ⁻¹' {0}).Nonempty)
    (ht : ∀ x ∈ S.carrier, height x = 0 →
      Function.Surjective ((mfderiv (𝓡 4) 𝓘(ℝ, E2) S.f x).prod
        (mfderiv (𝓡 4) 𝓘(ℝ, ℝ) height x))) :
    ∃ U : TopologicalSpace.Opens X, height ⁻¹' {0} ⊆ U ∧
      ∃ R : PartialDiffeomorph (𝓡 4) (𝓡 4) U U ∞,
        (∀ y : U, height y = 0 → y ∈ R.source ∧ R y = y) ∧
        (∀ y ∈ R.source, R y ∈ R.source ∧ R (R y) = y ∧ height (R y : U) = -height y) ∧
        ∃ W : Set U, IsOpen W ∧
          (∀ y : U, (y : X) ∈ S.carrier → height y = 0 → y ∈ W) ∧
          W ⊆ R.source ∧ EqOn (fun y : U => S.f (R y : U)) (fun y : U => S.f y) W ∧
          ∀ y ∈ W, (y : X) ∉ hole → ((R y : U) : X) ∉ hole →
            (((R y : U) : X) ∈ S.carrier ↔ (y : X) ∈ S.carrier) := by
  let B := {x : X // height x = 0}
  let := regularLevelChartedSpace (fun x _ => (hh x).of_le (by simp)) hreg
    (show Module.finrank ℝ E4 - Module.finrank ℝ ℝ = 3 by simp)
  obtain ⟨U, hU, Φ, hsource, -, -, hheight, W, hW, hKW, hWsource, hframe⟩ :=
    exists_framedCutCollar S hS height hh hreg hcut ht
  let E := (Diffeomorph.refl 𝓘(ℝ, Fin 3 → ℝ) B ∞).prodCongr
    (ContinuousLinearEquiv.neg ℝ : ℝ ≃L[ℝ] ℝ).toDiffeomorph
  let D := Φ.source ∩ (E ∘ Φ) ⁻¹' Φ.target
  let reflection : U → U := fun y => Φ.symm (E (Φ y))
  have hD : IsOpen D :=
    (E.continuous.comp_continuousOn Φ.contMDiffOn.continuousOn).isOpen_inter_preimage
      Φ.open_source Φ.open_target
  have hread (y : U) (hy : y ∈ D) : Φ (reflection y) = E (Φ y) := Φ.right_inv hy.2
  have hE (z : B × ℝ) : E (E z) = z := Prod.ext rfl (neg_neg z.2)
  have hmaps (y : U) (hy : y ∈ D) : reflection y ∈ D :=
    ⟨Φ.symm.map_source hy.2, show E (Φ (reflection y)) ∈ Φ.target from
      (congrArg E (hread y hy)).symm ▸ (hE (Φ y)).symm ▸ Φ.map_source hy.1⟩
  have hinv (y : U) (hy : y ∈ D) : reflection (reflection y) = y := by
    change Φ.symm (E (Φ (reflection y))) = y
    rw [hread y hy, hE]
    exact Φ.left_inv hy.1
  have hSmooth : ContMDiffOn (𝓡 4) (𝓡 4) ∞ reflection D :=
    Φ.symm.contMDiffOn.comp
      (E.contMDiff.comp_contMDiffOn (Φ.contMDiffOn.mono inter_subset_left))
      inter_subset_right
  let R : PartialDiffeomorph (𝓡 4) (𝓡 4) U U ∞ :=
    { toPartialEquiv := ⟨reflection, reflection, D, D, hmaps, hmaps, hinv, hinv⟩
      open_source := hD
      open_target := hD
      contMDiffOn_toFun := hSmooth
      contMDiffOn_invFun := hSmooth }
  have hlevel (y : U) (hy : y ∈ Φ.source) : (Φ y).2 = height y :=
    (hheight _ (Φ.map_source hy)).symm.trans
      (congrArg (fun z : U => height z) (Φ.left_inv hy))
  have hfix (y : U) (hy : height y = 0) : y ∈ D ∧ reflection y = y :=
    let hs : y ∈ Φ.source := hsource ⟨y, hy⟩
    let hflat : E (Φ y) = Φ y := Prod.ext rfl
      (show -(Φ y).2 = (Φ y).2 from by rw [hlevel y hs, hy, neg_zero])
    ⟨⟨hs, show E (Φ y) ∈ Φ.target from hflat.symm ▸ Φ.map_source hs⟩,
      (congrArg (fun p : B × ℝ => Φ.symm p) hflat).trans (Φ.left_inv hs)⟩
  obtain ⟨G, hG, hSG, hGerm⟩ := hS.exists_open_germ
  let Q := W ∩ Subtype.val ⁻¹' G
  have hQ : IsOpen Q := hW.inter (hG.preimage continuous_subtypeVal)
  let V := Q ∩ (D ∩ reflection ⁻¹' Q)
  have hV : IsOpen V := hQ.inter (hSmooth.continuousOn.isOpen_inter_preimage hD hQ)
  have hkeep (y : U) (hy : y ∈ V) : S.f (reflection y) = S.f y :=
    (hframe hy.2.2.1).symm.trans
      ((congrArg (fun p : B × ℝ => S.f p.1) (hread y hy.2.1)).trans (hframe hy.1.1))
  exact ⟨U, hU, R, hfix, fun y hy =>
      ⟨hmaps y hy, hinv y hy, (hheight _ hy.2).trans (congrArg Neg.neg (hlevel y hy.1))⟩,
    V, hV, fun y hy hz =>
      let hqy : y ∈ Q := ⟨hKW y hy hz, hSG hy⟩
      ⟨hqy, (hfix y hz).1, show reflection y ∈ Q from (hfix y hz).2.symm ▸ hqy⟩,
    fun _ hy => hy.2.1, hkeep,
    fun y hy hyHole hrHole =>
      ⟨fun hr => Or.resolve_right
        ((hGerm _ hy.1.2).2 ((hkeep y hy).symm.trans (hS.f_eq_zero _ hr))) hyHole,
      fun hs => Or.resolve_right
        ((hGerm _ hy.2.2.2).2 ((hkeep y hy).trans (hS.f_eq_zero _ hs))) hrHole⟩⟩

end ExoticS4.Movie
