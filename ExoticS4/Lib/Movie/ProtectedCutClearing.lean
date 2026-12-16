/-
Clearing actual filling balls before choosing a cut at the protected boundary
level (F l.698–701).
-/
module

public import ExoticS4.Lib.Movie.PrescribedCutFamilies

/-! # Actual relative ball clearing at a prescribed level -/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set Metric Filter TauCeti
open scoped Manifold ContDiff Topology

/-- The vector-valued derivative of a real function agrees with its manifold derivative. -/
private theorem mvfderiv_apply_eq_mfderiv_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] (g : M → ℝ) (x : M)
    (v : TangentSpace I x) : mvfderiv I g x v = mfderiv I 𝓘(ℝ, ℝ) g x v := by
  rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply]


variable {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation} {c : SurfaceData X}

/-- F l.698–701: transport the labeled balls away from the prescribed level
by a motion supported off the protected collar. The continued moved sheet
then admits a relative transverse cut at that same level. Initial
transversality is required only where the cutoff vanishes. -/
theorem exists_prescribed_relativeCut_after_clearing
    (F : Filling H X o c) (height cutoff : X → ℝ)
    (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ height)
    (hc : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ cutoff) (hcut : ∀ x, 0 ≤ cutoff x)
    (a : ℝ) (ha : IsRegularValue (𝓡 4) 𝓘(ℝ, ℝ) height a)
    {O : Set X} (hO : IsOpen O) (hballs : closedInputRegion F ⊆ O)
    (hprotected : Disjoint (closure O) {x | cutoff x = 0})
    (ht : ∀ x ∈ F.surface.carrier, cutoff x = 0 → height x = a →
      Function.Surjective ((mfderiv (𝓡 4) 𝓘(ℝ, E2) F.surface.f x).prod
        (mfderiv (𝓡 4) 𝓘(ℝ, ℝ) height x)))
    {r : ℝ} (hr : 0 < r) :
    ∃ Φ : Diffeotopy (𝓡 4) ∞ X, (∀ t x, x ∉ O → Φ (t, x) = x) ∧
      let G := move F Φ
      F.Isotopic G ∧
      ∃ C : RegularContinuation G.surface (⋃ i, G.chart i '' ball 0 1),
        letI := C.chartedSpace
        ∃ u : ℝ, ‖u‖ < r ∧
          IsRegularValue (𝓡 4) 𝓘(ℝ, ℝ) (fun x => height x + cutoff x * u) a ∧
          IsRegularValue 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, ℝ)
            (fun x : C.sheet.carrier => height x - a + cutoff x * u) 0 ∧
          (∀ x ∈ closedInputRegion G, height x - a + cutoff x * u ≠ 0) ∧
          EqOn (fun x => height x + cutoff x * u) height {x | cutoff x = 0} := by
  have hh₀ := hh.sub (contMDiff_const (c := a))
  have hheight x : mfderiv (𝓡 4) 𝓘(ℝ, ℝ) (fun y => height y - a) x =
      mfderiv (𝓡 4) 𝓘(ℝ, ℝ) height x :=
    ContinuousLinearMap.ext fun v =>
      (mvfderiv_apply_eq_mfderiv_apply (fun y => height y - a) x v).symm.trans
        ((congrArg (fun l : E4 →L[ℝ] ℝ => l v) (mvfderiv_sub_const (I := 𝓡 4)
          (g := height) (c := a) (x := x))).trans (mvfderiv_apply_eq_mfderiv_apply height x v))
  have hdense := dense_compl_regular_cut (fun x => height x - a) (fun x hx => by
    rw [hheight]
    exact ha.mfderiv_ne_zero (sub_eq_zero.mp hx))
  obtain ⟨L, hfix, hclear⟩ := exists_supported_factors_balls_avoiding_in F
    (isClosed_singleton.preimage hh₀.continuous) hdense hO
    (fun i => (subset_iUnion (fun j => F.chart j '' closedBall (0 : E4) 1) i).trans hballs)
  let Φ := SupportedMotion.composite L
  let G := move F Φ
  obtain ⟨C⟩ := exists_regularContinuation G.isFramedSurface
  let := C.chartedSpace
  let := C.isManifold
  let : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact E4 X
  have havoid : ∀ x ∈ closedInputRegion G, height x - a ≠ 0 := fun x hx hz =>
    let ⟨i, hi⟩ := mem_iUnion.mp hx
    Set.disjoint_left.mp (hclear i) hi hz
  have hfixSymm x (hx : x ∉ O) : Φ.final.symm x = x :=
    Φ.final.injective ((Φ.final.apply_symm_apply x).trans
      ((Diffeotopy.final_apply Φ x).trans (hfix 1 x hx)).symm)
  have hgood (x : C.sheet.carrier) (hcx : cutoff (x : X) = 0) (hax : height x - a = 0) :
      IsRegularPoint 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, ℝ)
        (fun y : C.sheet.carrier => height y - a) x := by
    have hx : (x : X) ∉ closure O := fun h => Set.disjoint_left.mp hprotected h hcx
    have hxG : (x : X) ∈ G.surface.carrier :=
      (C.carrier_iff x).mpr ⟨x.property.1, x.property.2, fun hhole =>
        let ⟨i, ⟨y, hy, he⟩⟩ := mem_iUnion.mp hhole
        havoid x (mem_iUnion.mpr ⟨i, y, ball_subset_closedBall hy, he⟩) hax⟩
    have hxF : (x : X) ∈ F.surface.carrier := by
      change (x : X) ∈ Φ.final.toEquiv '' F.surface.carrier at hxG
      obtain ⟨y, hy, he⟩ := hxG
      have he' : y = Φ.final.symm x := Φ.final.injective
        (he.trans (Φ.final.apply_symm_apply x).symm)
      exact (he'.trans (hfixSymm x (fun h => hx (subset_closure h)))) ▸ hy
    have hf : G.surface.f =ᶠ[𝓝 (x : X)] F.surface.f :=
      (show ∀ᶠ y in 𝓝 (x : X), y ∈ (closure O)ᶜ from
        isClosed_closure.isOpen_compl.mem_nhds hx).mono fun y hy =>
        show F.surface.f (Φ.final.symm y) = F.surface.f y from
          congrArg F.surface.f (hfixSymm y (fun h => hy (subset_closure h)))
    apply (C.isRegularPoint_normal_iff (fun y => height y - a) hh₀ x).mpr
    have hf' : mfderiv (𝓡 4) 𝓘(ℝ, E2) G.surface.f (x : X) =
        mfderiv (𝓡 4) 𝓘(ℝ, E2) F.surface.f (x : X) := hf.mfderiv_eq
    rw [hf', hheight]
    exact ht x hxF hcx (sub_eq_zero.mp hax)
  let Good := {u : ℝ | IsRegularValue (𝓡 4) 𝓘(ℝ, ℝ)
    (fun x => height x + cutoff x * u) a}
  have h0 : (0 : ℝ) ∈ Good := by
    simpa only [Good, mem_ofPred_eq, mul_zero, add_zero] using ha
  obtain ⟨δ, hδ, hδGood⟩ := Metric.isOpen_iff.mp
    (isOpen_prescribedRegularParameters height cutoff hh hc a) 0 h0
  obtain ⟨u, hu, husheet, hub, -⟩ := exists_relativeRegularCut_avoiding
    (Subtype.val : C.sheet.carrier → X) (fun x => height x - a) cutoff
    (hh₀.comp C.isSmoothEmbedding.contMDiff) (hc.comp C.isSmoothEmbedding.contMDiff)
    hh₀.continuous hc.continuous (fun x => hcut x) hgood
    (isCompact_closedInputRegion G) havoid (lt_min hr hδ)
  exact ⟨Φ, hfix, isotopic_move F Φ, C, u, hu.trans_le (min_le_left _ _),
    hδGood (mem_ball_zero_iff.mpr (hu.trans_le (min_le_right _ _))), husheet, hub,
    fun x hx => by simp only [show cutoff x = 0 from hx, zero_mul, add_zero]⟩

/-- F l.698–701: clear the balls and choose a cut at the original level.
The retained collar carries the full height-product germ of the original
sheet, which gives the protected regularity required by relative selection. -/
theorem exists_prescribed_relativeCut_after_clearing_of_heightProduct
    (F : Filling H X o c) (height cutoff : X → ℝ)
    (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ height)
    (hc : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ cutoff) (hcut : ∀ x, 0 ≤ cutoff x)
    (a : ℝ) (ha : IsRegularValue (𝓡 4) 𝓘(ℝ, ℝ) height a)
    {O : Set X} (hO : IsOpen O) (hballs : closedInputRegion F ⊆ O)
    (hprotected : Disjoint (closure O) {x | cutoff x = 0})
    (hproduct : ∀ x ∈ F.surface.carrier, cutoff x = 0 → height x = a →
      HasHeightProductGerm height F.surface.carrier F.surface.f x)
    {r : ℝ} (hr : 0 < r) :
    ∃ Φ : Diffeotopy (𝓡 4) ∞ X, (∀ t x, x ∉ O → Φ (t, x) = x) ∧
      let G := move F Φ
      F.Isotopic G ∧
      ∃ C : RegularContinuation G.surface (⋃ i, G.chart i '' ball 0 1),
        letI := C.chartedSpace
        ∃ u : ℝ, ‖u‖ < r ∧
          IsRegularValue (𝓡 4) 𝓘(ℝ, ℝ) (fun x => height x + cutoff x * u) a ∧
          IsRegularValue 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, ℝ)
            (fun x : C.sheet.carrier => height x - a + cutoff x * u) 0 ∧
          (∀ x ∈ closedInputRegion G, height x - a + cutoff x * u ≠ 0) ∧
          EqOn (fun x => height x + cutoff x * u) height {x | cutoff x = 0} :=
  exists_prescribed_relativeCut_after_clearing F height cutoff hh hc hcut a ha hO hballs
    hprotected (fun x hx hc₀ ha₀ => (hproduct x hx hc₀ ha₀).joint_surjective hx
      F.isFramedSurface hh) hr

end ExoticS4.Movie
