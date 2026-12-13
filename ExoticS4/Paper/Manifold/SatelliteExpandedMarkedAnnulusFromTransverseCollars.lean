import ExoticS4.Paper.Manifold.SatelliteExpandedGraphAnnulusExactExterior
import ExoticS4.Paper.Manifold.SatelliteNearbyTransverseCollarGraphs

/-!
# Expanded marked annulus replacement from normalized transverse collars

The shifted exterior sections of two regular lifts are ordered depth
graphs in normalized coordinates. Transport the marked comparison into
those coordinates, shrink the exterior widths to the common graph
intervals, and apply exact exterior gluing
(X, lines 652–656 and 864–883).
-/

open TauCeti Function Set Filter Topology Manifold
open scoped ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.SignedDepth

private abbrev Cylinder := Circle × ℝ
private abbrev CylinderModel := (𝓡 1).prod 𝓘(ℝ)
private abbrev CylinderDiff := Cylinder ≃ₘ⟮CylinderModel, CylinderModel⟯ Cylinder
private abbrev CircleDiff := Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle
private abbrev OpenBand (a b : ℝ) : Set Cylinder := Prod.snd ⁻¹' Ioo a b

open private dx_center from ExoticS4.Paper.Manifold.SatelliteNontriangularLiftSmoothing

private theorem regularLift_descent_center {S : Set ℝ} {T : ℝ × ℝ → ℝ × ℝ}
    (hT : RegularLift S T) (h0 : (0 : ℝ) ∈ S) (w : Circle) :
    cylinderDescent T (w, 0) = (w, 0) := by
  obtain ⟨p, hp⟩ := cylinderProjection_surjective (w, 0)
  rw [← hp]
  have ht : p.2 = 0 := congrArg Prod.snd hp
  have he : T p = p := by
    rcases p with ⟨x, t⟩
    change t = 0 at ht
    subst t
    exact hT.center x
  rw [cylinderDescent_projection hT.deck p (ht.symm ▸ h0), he]

private theorem regularLift_nearby_graphs {S : Set ℝ} (hS : IsOpen S) (h0 : (0 : ℝ) ∈ S)
    {T : ℝ × ℝ → ℝ × ℝ} (hT : RegularLift S T) :
    ∃ r : ℝ, 0 < r ∧ ∃ A : Cylinder → ℝ,
      ContMDiffOn CylinderModel 𝓘(ℝ) ∞ A (OpenBand (-r) r) ∧ (∀ w, A (w, 0) = 0) ∧
      (∀ t ∈ Ioo (-r) r, ∃ e : CircleDiff, ∀ w, cylinderDescent T (w, t) = (e w, A (e w, t))) ∧
      ∀ w : Circle, StrictMonoOn (fun t ↦ A (w, t)) (Ioo (-r) r) := by
  have hX (x : ℝ) : 0 < angularPartial T (x, 0) := by
    unfold angularPartial
    rw [dx_center hT hS h0 x]
    exact zero_lt_one
  have hN (x : ℝ) : 0 < deriv (fun t : ℝ ↦ (T (x, t)).2 - (0 : ℝ)) 0 := by
    have hd := (hT.smooth.contDiffAt
      ((hS.preimage continuous_snd).mem_nhds h0)).differentiableAt (by simp) (x := (x, 0))
    have hline : HasDerivAt (fun t : ℝ ↦ (x, t)) ((0, 1) : ℝ × ℝ) 0 :=
      (hasDerivAt_const (0 : ℝ) x).prodMk (hasDerivAt_id 0)
    have hcomp := hd.hasFDerivAt.comp_hasDerivAt 0 hline
    have hdepth : HasDerivAt (fun t : ℝ ↦ (T (x, t)).2)
        ((fderiv ℝ T (x, 0)) (0, 1)).2 0 := hcomp.snd
    simpa only [sub_zero, hdepth.deriv] using hT.normal_pos x
  obtain ⟨r, hr, _, A, hA, hgraphs, hmono⟩ :=
    exists_nearby_transverseCollarLevel_graphs hS h0 hT.smooth hT.deck
      (G := fun _ ↦ 0) (differentiable_const (0 : ℝ))
      (fun x ↦ congrArg Prod.snd (hT.center x)) hX hN
  refine ⟨r, hr, A, hA, ?_, ?_, hmono⟩
  · intro w
    obtain ⟨e, _, he⟩ := hgraphs 0 ⟨neg_lt_zero.mpr hr, hr⟩
    obtain ⟨v, rfl⟩ := e.surjective w
    exact congrArg Prod.snd ((he v).symm.trans (regularLift_descent_center hT h0 v))
  · intro t ht
    obtain ⟨e, _, he⟩ := hgraphs t ht
    exact ⟨e, he⟩

private theorem range_eq_graph {f : Circle → Cylinder} {A : Circle → ℝ}
    {e : Circle → Circle} (he : Surjective e) (hf : ∀ w, f w = (e w, A (e w))) :
    range f = range (fun w : Circle ↦ (w, A w)) := by
  ext y
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨e w, (hf w).symm⟩
  · rintro ⟨w, rfl⟩
    obtain ⟨v, rfl⟩ := he w
    exact ⟨v, hf v⟩

/-- Given two regular normalized collar lifts on open neighborhoods of zero,
all sufficiently short lower and upper exterior sections have continuous,
strictly ordered graph images in the normalized cylinder.
(X, §2.2, lines 652–656; §2.4, lines 864–883). -/
theorem exists_ordered_regularLift_shifted_graph_ranges {S₀ S₁ : Set ℝ}
    (hS₀ : IsOpen S₀) (hS₁ : IsOpen S₁) (hz₀ : (0 : ℝ) ∈ S₀) (hz₁ : (0 : ℝ) ∈ S₁)
    {L U : ℝ × ℝ → ℝ × ℝ} (hL : RegularLift S₀ L) (hU : RegularLift S₁ U) :
    ∃ R₀ R₁ : ℝ, 0 < R₀ ∧ 0 < R₁ ∧
      ∀ r₀ ∈ Ioo (0 : ℝ) R₀, ∀ r₁ ∈ Ioo (0 : ℝ) R₁,
        ∃ (A B : Circle → ℝ), Continuous A ∧ Continuous B ∧ (∀ w, A w < B w) ∧
          range (fun w : Circle ↦ cylinderDescent L (w, -r₀)) =
            range (fun w : Circle ↦ (w, A w)) ∧
          range (fun w : Circle ↦ upperBoundaryDescent U (w, 1 + r₁)) =
            range (fun w : Circle ↦ (w, B w)) := by
  obtain ⟨R₀, hR₀, P, hP, hP0, hPgraph, hPmono⟩ := regularLift_nearby_graphs hS₀ hz₀ hL
  obtain ⟨R₁, hR₁, Q, hQ, hQ0, hQgraph, hQmono⟩ := regularLift_nearby_graphs hS₁ hz₁ hU
  refine ⟨R₀, R₁, hR₀, hR₁, fun r₀ hr₀ r₁ hr₁ ↦ ?_⟩
  have hl : -r₀ ∈ Ioo (-R₀) R₀ := ⟨neg_lt_neg hr₀.2, (neg_lt_zero.mpr hr₀.1).trans hR₀⟩
  have hu : r₁ ∈ Ioo (-R₁) R₁ := ⟨(neg_lt_zero.mpr hR₁).trans hr₁.1, hr₁.2⟩
  let A (w : Circle) := P (w, -r₀)
  let B (w : Circle) := Q (w, r₁) + 1
  have hcA : Continuous A :=
    hP.continuousOn.comp_continuous (continuous_id.prodMk continuous_const) (fun _ ↦ hl)
  have hcB : Continuous B :=
    (hQ.continuousOn.comp_continuous (continuous_id.prodMk continuous_const) (fun _ ↦ hu)).add
      continuous_const
  obtain ⟨e₀, he₀⟩ := hPgraph (-r₀) hl
  obtain ⟨e₁, he₁⟩ := hQgraph r₁ hu
  refine ⟨A, B, hcA, hcB, ?_, range_eq_graph e₀.surjective he₀, ?_⟩
  · intro w
    have ha := hPmono w hl ⟨neg_lt_zero.mpr hR₀, hR₀⟩ (neg_lt_zero.mpr hr₀.1)
    have hb := hQmono w ⟨neg_lt_zero.mpr hR₁, hR₁⟩ hu hr₁.1
    change P (w, -r₀) < P (w, 0) at ha
    change Q (w, 0) < Q (w, r₁) at hb
    rw [hP0] at ha
    rw [hQ0] at hb
    change P (w, -r₀) < Q (w, r₁) + 1
    linarith
  · refine range_eq_graph e₁.surjective (fun w ↦ ?_)
    have ht : (1 + r₁) - 1 = r₁ := by ring
    simp only [upperBoundaryDescent, ht, he₁, B]
    rfl

/-- Given a marked comparison represented in cylinder coordinates by an open
embedding, smooth target coordinates, and regular normalized exterior lifts
with exact exterior agreement, construct an expanded smooth replacement.
The regular lifts supply the shifted boundary graphs after shrinking the
exterior widths. The replacement retains the marking off the open band
and on the protected set, and has the filling germ throughout the closed band.
(X, §2.2, lines 652–656; §2.4, lines 864–883). -/
theorem exists_marked_expanded_annulus_of_regularLifts {X M E Hm : Type*}
    [TopologicalSpace X] [TopologicalSpace M] [T2Space M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace Hm]
    {J : ModelWithCorners ℝ E Hm} [ChartedSpace Hm M]
    (H : X ≃ₜ M) {i : Cylinder → X} (hi : IsOpenEmbedding i)
    (N : CylinderDiff) {O : Cylinder → Cylinder} {j : Cylinder → M}
    {R₀ R₁ : ℝ} (hR₀ : 0 < R₀) (hR₁ : 0 < R₁)
    (hO : IsOpenEmbedding (fun q : OpenBand (-R₀) (1 + R₁) ↦ O q.val))
    (heq : EqOn ((H : X → M) ∘ i) (j ∘ O) (OpenBand (-R₀) (1 + R₁)))
    (hj : ∀ y ∈ O '' OpenBand (-R₀) (1 + R₁), IsLocalDiffeomorphAt CylinderModel J ∞ j y)
    {S₀ S₁ : Set ℝ} (hS₀ : IsOpen S₀) (hS₁ : IsOpen S₁)
    (hz₀ : (0 : ℝ) ∈ S₀) (hz₁ : (0 : ℝ) ∈ S₁)
    {L U : ℝ × ℝ → ℝ × ℝ} (hL : RegularLift S₀ L) (hU : RegularLift S₁ U)
    (hOld₀ : EqOn O (N ∘ cylinderDescent L) (OpenBand (-R₀) 0))
    (hOld₁ : EqOn O (N ∘ upperBoundaryDescent U) (OpenBand 1 (1 + R₁)))
    {fixed : Set X} (hfixed : Disjoint fixed (i '' OpenBand (-R₀) (1 + R₁))) :
    ∃ (K : X ≃ₜ M) (F : Cylinder → Cylinder) (r₀ r₁ : ℝ) (A B : Circle → ℝ),
      r₀ ∈ Ioo (0 : ℝ) R₀ ∧ r₁ ∈ Ioo (0 : ℝ) R₁ ∧
      (∀ w : Circle, F (w, 0) = N (w, 0) ∧ F (w, 1) = N (w, 1)) ∧
      F '' ClosedCylinderBand (-r₀) (1 + r₁) = N '' closedGraphAnnulus A B ∧
      O '' ClosedCylinderBand (-r₀) (1 + r₁) = N '' closedGraphAnnulus A B ∧
      EqOn ((K : X → M) ∘ i) (j ∘ F) (ClosedCylinderBand (-r₀) (1 + r₁)) ∧
      EqOn K H (i '' OpenBand (-r₀) (1 + r₁))ᶜ ∧ EqOn K H fixed ∧
      (∀ w : Circle, ((H : X → M) ∘ i) =ᶠ[𝓝 (w, -r₀)] j ∘ F) ∧
      (∀ w : Circle, ((H : X → M) ∘ i) =ᶠ[𝓝 (w, 1 + r₁)] j ∘ F) ∧
      ∀ q ∈ ClosedCylinderBand (-r₀) (1 + r₁),
        ((K : X → M) ∘ i) =ᶠ[𝓝 q] j ∘ F ∧
          IsLocalDiffeomorphAt CylinderModel J ∞ ((K : X → M) ∘ i) q := by
  obtain ⟨s₀, s₁, hs₀, hs₁, hgraphs⟩ :=
    exists_ordered_regularLift_shifted_graph_ranges hS₀ hS₁ hz₀ hz₁ hL hU
  let u₀ := min R₀ s₀
  let u₁ := min R₁ s₁
  have hu₀ : 0 < u₀ := lt_min hR₀ hs₀
  have hu₁ : 0 < u₁ := lt_min hR₁ hs₁
  have hle₀ : u₀ ≤ R₀ := min_le_left _ _
  have hle₁ : u₁ ≤ R₁ := min_le_left _ _
  let V := OpenBand (-u₀) (1 + u₁)
  let W := OpenBand (-R₀) (1 + R₁)
  have hVW : V ⊆ W := fun _ hx ↦
    ⟨(neg_le_neg hle₀).trans_lt hx.1, hx.2.trans_le (add_le_add_right hle₁ 1)⟩
  let O' : Cylinder → Cylinder := N.symm ∘ O
  let j' : Cylinder → M := j ∘ N
  let I := Diffeomorph.refl CylinderModel Cylinder ∞
  have hO' : IsOpenEmbedding (fun q : V ↦ O' q.val) :=
    N.symm.toHomeomorph.isOpenEmbedding.comp (hO.comp
      (IsOpenEmbedding.inclusion hVW ((isOpen_Ioo.preimage continuous_snd).preimage
        continuous_subtypeVal)))
  have heq' : EqOn ((H : X → M) ∘ i) (j' ∘ O') V := by
    intro q hq
    change H (i q) = j (N (N.symm (O q)))
    rw [N.apply_symm_apply]
    exact heq (hVW hq)
  have hj' : ∀ y ∈ O' '' V, IsLocalDiffeomorphAt CylinderModel J ∞ j' y := by
    rintro _ ⟨q, hq, rfl⟩
    have hmem : N (O' q) ∈ O '' W := by
      change N (N.symm (O q)) ∈ O '' W
      rw [N.apply_symm_apply]
      exact mem_image_of_mem O (hVW hq)
    exact (N.isLocalDiffeomorph _).comp (hg := hj _ hmem)
  have hOld₀' : EqOn O' (I ∘ cylinderDescent L) (OpenBand (-u₀) 0) := by
    intro q hq
    change N.symm (O q) = cylinderDescent L q
    rw [hOld₀ ⟨(neg_le_neg hle₀).trans_lt hq.1, hq.2⟩]
    exact N.symm_apply_apply _
  have hOld₁' : EqOn O' (I ∘ upperBoundaryDescent U) (OpenBand 1 (1 + u₁)) := by
    intro q hq
    change N.symm (O q) = upperBoundaryDescent U q
    rw [hOld₁ ⟨hq.1, hq.2.trans_le (add_le_add_right hle₁ 1)⟩]
    exact N.symm_apply_apply _
  have hgraphs' (r₀ : ℝ) (hr₀ : r₀ ∈ Ioo 0 u₀) (r₁ : ℝ) (hr₁ : r₁ ∈ Ioo 0 u₁) :=
    hgraphs r₀ ⟨hr₀.1, hr₀.2.trans_le (min_le_right _ _)⟩
      r₁ ⟨hr₁.1, hr₁.2.trans_le (min_le_right _ _)⟩
  obtain ⟨K, D, r₀, r₁, A, B, hr₀, hr₁, hcenter, hDimage, hOimage, hband, hout, hfix,
      hnear₀, hnear₁, hlocal⟩ :=
    exists_marked_expanded_graph_annulus_replacement H hi I hu₀ hu₁ hO' heq' hj'
      hS₀ hS₁ hz₀ hz₁ hL hU hOld₀' hOld₁' hgraphs'
      (hfixed.mono_right (image_mono hVW))
  let F : Cylinder → Cylinder := N ∘ D
  let R := ClosedCylinderBand (-r₀) (1 + r₁)
  have hFimage : F '' R = N '' closedGraphAnnulus A B := by
    calc
      F '' R = N '' (D '' R) := (image_image N D R).symm
      _ = _ := congrArg (fun s : Set Cylinder ↦ N '' s) hDimage
  have hOldImage : O '' R = N '' closedGraphAnnulus A B := by
    calc
      O '' R = (N ∘ O') '' R :=
        (show EqOn (N ∘ O') O R from fun q _ ↦ N.apply_symm_apply (O q)).image_eq.symm
      _ = N '' (O' '' R) := (image_image N O' R).symm
      _ = _ := congrArg (fun s : Set Cylinder ↦ N '' s) hOimage
  refine ⟨K, F, r₀, r₁, A, B, ⟨hr₀.1, hr₀.2.trans_le hle₀⟩, ⟨hr₁.1, hr₁.2.trans_le hle₁⟩,
    ?_, hFimage, hOldImage, hband, hout, hfix, hnear₀, hnear₁, hlocal⟩
  intro w
  exact ⟨congrArg N (hcenter w).1, congrArg N (hcenter w).2⟩

/-- Given a marked comparison represented in cylinder coordinates by an open
embedding and two smooth transverse collars with disjoint ordered degree-one
central graphs and exact exterior agreement, construct an expanded marked
annulus replacement. Smooth target coordinates and positive transverse
derivatives are hypotheses. Normalization supplies regular lifts and their
shifted graph sections.
(X, §2.2, lines 652–656; §2.4, lines 864–883). -/
theorem exists_marked_expanded_annulus_from_transverse_collars {X M E Hm : Type*}
    [TopologicalSpace X] [TopologicalSpace M] [T2Space M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace Hm]
    {J : ModelWithCorners ℝ E Hm} [ChartedSpace Hm M]
    (H : X ≃ₜ M) {i : Cylinder → X} (hi : IsOpenEmbedding i)
    {O : Cylinder → Cylinder} {j : Cylinder → M}
    {R₀ R₁ : ℝ} (hR₀ : 0 < R₀) (hR₁ : 0 < R₁)
    (hO : IsOpenEmbedding (fun q : OpenBand (-R₀) (1 + R₁) ↦ O q.val))
    (heq : EqOn ((H : X → M) ∘ i) (j ∘ O) (OpenBand (-R₀) (1 + R₁)))
    (hj : ∀ y ∈ O '' OpenBand (-R₀) (1 + R₁), IsLocalDiffeomorphAt CylinderModel J ∞ j y)
    {C₀ C₁ : Cylinder → Cylinder} (e₀ e₁ : CircleDiff)
    (hC₀ : ∀ w : Circle, IsLocalDiffeomorphAt CylinderModel CylinderModel ∞ C₀ (w, 0))
    (hC₁ : ∀ w : Circle, IsLocalDiffeomorphAt CylinderModel CylinderModel ∞ C₁ (w, 0))
    (he₀ : ∀ w : Circle, (C₀ (w, 0)).1 = e₀ w)
    (he₁ : ∀ w : Circle, (C₁ (w, 0)).1 = e₁ w)
    (hdeg₀ : e₀.toHomeomorph.toContinuousMap.circleDegree = 1)
    (hdeg₁ : e₁.toHomeomorph.toContinuousMap.circleDegree = 1)
    (hdis : Disjoint (range (fun w : Circle ↦ C₀ (w, 0))) (range (fun w : Circle ↦ C₁ (w, 0))))
    (horder : ∃ w, transverseCenterDepth C₀ e₀ w < transverseCenterDepth C₁ e₁ w)
    (hpos₀ : ∀ w, 0 < deriv (collarRelativeDepth (transverseCenterDepth C₀ e₀) C₀ w) 0)
    (hpos₁ : ∀ w, 0 < deriv (collarRelativeDepth (transverseCenterDepth C₁ e₁) C₁ w) 0)
    (hOld₀ : EqOn O C₀ (OpenBand (-R₀) 0))
    (hOld₁ : EqOn O (fun q ↦ C₁ (q.1, q.2 - 1)) (OpenBand 1 (1 + R₁)))
    {fixed : Set X} (hfixed : Disjoint fixed (i '' OpenBand (-R₀) (1 + R₁))) :
    ∃ (K : X ≃ₜ M) (F : Cylinder → Cylinder) (r₀ r₁ : ℝ) (N : CylinderDiff)
      (A B : Circle → ℝ),
      r₀ ∈ Ioo (0 : ℝ) R₀ ∧ r₁ ∈ Ioo (0 : ℝ) R₁ ∧
      (∀ w : Circle, F (w, 0) = C₀ (w, 0) ∧ F (w, 1) = C₁ (w, 0)) ∧
      F '' ClosedCylinderBand (-r₀) (1 + r₁) = N '' closedGraphAnnulus A B ∧
      O '' ClosedCylinderBand (-r₀) (1 + r₁) = N '' closedGraphAnnulus A B ∧
      EqOn ((K : X → M) ∘ i) (j ∘ F) (ClosedCylinderBand (-r₀) (1 + r₁)) ∧
      EqOn K H (i '' OpenBand (-r₀) (1 + r₁))ᶜ ∧ EqOn K H fixed ∧
      (∀ w : Circle, ((H : X → M) ∘ i) =ᶠ[𝓝 (w, -r₀)] j ∘ F) ∧
      (∀ w : Circle, ((H : X → M) ∘ i) =ᶠ[𝓝 (w, 1 + r₁)] j ∘ F) ∧
      ∀ q ∈ ClosedCylinderBand (-r₀) (1 + r₁),
        ((K : X → M) ∘ i) =ᶠ[𝓝 q] j ∘ F ∧
          IsLocalDiffeomorphAt CylinderModel J ∞ ((K : X → M) ∘ i) q := by
  obtain ⟨N, s₀, s₁, L, U, hs₀, hs₀R, hs₁, hs₁R, hL, hU, hN, hLeq, hUeq, _⟩ :=
    exists_regularLift_transverseCollarNormalization e₀ e₁ hC₀ hC₁ he₀ he₁ hdeg₀ hdeg₁
      hdis horder hpos₀ hpos₁ hR₀ hR₁
  let V := OpenBand (-s₀) (1 + s₁)
  let W := OpenBand (-R₀) (1 + R₁)
  have hVW : V ⊆ W := fun _ hq ↦
    ⟨(neg_lt_neg hs₀R).trans hq.1, hq.2.trans (add_lt_add_right hs₁R 1)⟩
  have hO' : IsOpenEmbedding (fun q : V ↦ O q.val) :=
    hO.comp (IsOpenEmbedding.inclusion hVW
      ((isOpen_Ioo.preimage continuous_snd).preimage continuous_subtypeVal))
  have hOld₀' : EqOn O (N ∘ cylinderDescent L) (OpenBand (-s₀) 0) := by
    intro q hq
    exact (hOld₀ ⟨(neg_lt_neg hs₀R).trans hq.1, hq.2⟩).trans
      (hLeq ⟨hq.1, hq.2.trans hs₀⟩).symm
  have hOld₁' : EqOn O (N ∘ upperBoundaryDescent U) (OpenBand 1 (1 + s₁)) := by
    intro q hq
    have hu : q.2 - 1 ∈ Ioo (-s₁) s₁ :=
      ⟨by linarith [hq.1], by linarith [hq.2]⟩
    exact (hOld₁ ⟨hq.1, hq.2.trans (add_lt_add_right hs₁R 1)⟩).trans (hUeq q hu).symm
  obtain ⟨K, F, r₀, r₁, A, B, hr₀, hr₁, hcenter, hFimage, hOimage, hband, hout, hfix,
      hnear₀, hnear₁, hlocal⟩ :=
    exists_marked_expanded_annulus_of_regularLifts H hi N hs₀ hs₁ hO' (heq.mono hVW)
      (fun y hy ↦ hj y (image_mono hVW hy)) isOpen_Ioo isOpen_Ioo
      ⟨neg_lt_zero.mpr hs₀, hs₀⟩ ⟨neg_lt_zero.mpr hs₁, hs₁⟩ hL hU hOld₀' hOld₁'
      (hfixed.mono_right (image_mono hVW))
  exact ⟨K, F, r₀, r₁, N, A, B, ⟨hr₀.1, hr₀.2.trans hs₀R⟩, ⟨hr₁.1, hr₁.2.trans hs₁R⟩,
    fun w ↦ ⟨(hcenter w).1.trans (hN w).1, (hcenter w).2.trans (hN w).2⟩,
    hFimage, hOimage, hband, hout, hfix, hnear₀, hnear₁, hlocal⟩

end ExoticS4.KnotBar.SignedDepth
