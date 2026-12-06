/-
Constructing supported ambient factors from relative disc placements (F l.587-601).
-/
module

public import ExoticS4.Lib.Movie.BallCharts
public import ExoticS4.Lib.Lasagna.Ball
public import TauCeti.Geometry.Manifold.SmoothIsotopy.Orientation

/-!
# Supported factors constructed by relative disc extension

A compactly supported motion inside an oriented global disc has support in an
actual oriented ball chart. The relative disc theorem therefore constructs
`SupportedMotion` values for local input-disc placements, rather than requiring
their ambient motions and support certificates as inputs.

This does not yet fragment an arbitrary diffeotopy of a closed four-manifold.
-/

@[expose] public section

noncomputable section

namespace ExoticS4.Movie

open Set Metric Filter Function Topology TauCeti.Manifold.Orientation
open scoped Manifold ContDiff Topology

variable {X : ClosedSmooth4} {o : X.Orientation}

/-- Every oriented global disc has a consistent orientation throughout its source. -/
theorem orientationPreserving_global_disc
    (f : TauCeti.SmoothEmbedding (𝓡 4) (𝓡 4) ∞ E4 X)
    (hf : IsOrientationPreservingAt stdOrientation o f 0) (y : E4) :
    IsOrientationPreservingAt stdOrientation o f y := by
  exact (isPreconnected_univ.isOrientationPreservingAt_iff
    (fun z _ => (f.contMDiff.of_le (by simp)) z)
    (fun z _ => (f.isLocalDiffeomorph rfl (by simp) z).isInvertible_mfderiv (by simp))
    stdOrientation o (mem_univ (0 : E4)) (mem_univ y)).mp hf

/-- A compact subset of an oriented global disc lies in an actual oriented ball
whose closed collar is contained in that disc. -/
theorem exists_ballChart_cover_compact
    (f : TauCeti.SmoothEmbedding (𝓡 4) (𝓡 4) ∞ E4 X)
    (hf : IsOrientationPreservingAt stdOrientation o f 0)
    {K : Set X} (hK : IsCompact K) (hKf : K ⊆ range f) :
    ∃ β : E4 → X, IsBallChart o β ∧ K ⊆ β '' ball (0 : E4) 1 ∧
      range β ⊆ range f := by
  have hpre : IsCompact (f ⁻¹' K) := f.isEmbedding.isCompact_iff.mpr
    (by simpa only [image_preimage_eq_of_subset hKf] using hK)
  obtain ⟨R, hR⟩ := hpre.isBounded.subset_ball (0 : E4)
  have hr : 0 < max R 1 := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨f ∘ scaleDiffeo (max R 1) hr,
    ⟨univ, isOpen_univ, subset_univ _,
      (f.isEmbedding.injective.comp (scaleDiffeo (max R 1) hr).injective).injOn,
      fun y _ => ⟨(scaleDiffeo (max R 1) hr).isLocalDiffeomorph y |>.comp
        (hg := (f.isLocalDiffeomorph rfl (by simp)) _),
        (orientationPreserving_global_disc f hf _).comp
          (isOrientationPreservingAt_scaleDiffeo _ hr y)⟩⟩,
    ?_, range_comp_subset_range _ _⟩
  intro x hx
  obtain ⟨y, rfl⟩ := hKf hx
  refine ⟨(scaleDiffeo (max R 1) hr).symm y, ?_, by simp only [comp_apply,
    Diffeomorph.apply_symm_apply]⟩
  simpa [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr.le,
    inv_mul_lt_iff₀ hr] using
      (mem_ball_zero_iff.mp (hR hx)).trans_le (le_max_left R 1)

/-- F l.589, 597-601: construct a ball-supported ambient factor realizing a
compact part of a local disc placement. Its entire chart lies in the source disc. -/
theorem exists_supportedMotion_of_disc_placement
    (f g : TauCeti.SmoothEmbedding (𝓡 4) (𝓡 4) ∞ E4 X)
    (hg : range g ⊆ range f)
    (hfo : IsOrientationPreservingAt stdOrientation o f 0)
    (hgo : IsOrientationPreservingAt stdOrientation o g 0)
    {A : Set E4} (hA : IsCompact A) :
    ∃ a : SupportedMotion X o, range a.chart ⊆ range f ∧
      EqOn (a.motion.final ∘ f) g A := by
  obtain ⟨Φ, K, hK, hKf, hfix, heq⟩ :=
    TauCeti.SmoothEmbedding.exists_diffeotopy_eqOn_of_isOrientationPreservingAt_of_range_subset
      ((f.isLocalDiffeomorph rfl (by simp)).isOpen_range)
      (isPreconnected_range f.contMDiff.continuous) f g subset_rfl hg
      stdOrientation o hfo hgo hA
  obtain ⟨β, hβ, hKβ, hβf⟩ := exists_ballChart_cover_compact f hfo hK hKf
  exact ⟨⟨β, hβ, Φ, fun t x hx => hfix t x (fun hxK => hx (hKβ hxK))⟩,
    hβf, heq⟩

/-- The factor fixes every point outside any set containing its chart. -/
theorem SupportedMotion.fix_of_chart_subset (a : SupportedMotion X o) {W : Set X}
    (ha : range a.chart ⊆ W) (t) (x : X) (hx : x ∉ W) : a.motion (t, x) = x :=
  a.supported t x (fun hxball => hx (ha (image_subset_range _ _ hxball)))

/-- Assemble independent local factors into an actual finite ordered list. Both
ends of each local comparison lie in its own support region. -/
theorem exists_supported_factors_eqOn {ι : Type*} (s : Finset ι) {W : ι → Set X}
    (hW : (s : Set ι).PairwiseDisjoint W) {f g : ι → E4 → X} {A : Set E4}
    (hf : ∀ i ∈ s, MapsTo (f i) A (W i)) (hg : ∀ i ∈ s, MapsTo (g i) A (W i))
    (hlocal : ∀ i ∈ s, ∃ a : SupportedMotion X o,
      range a.chart ⊆ W i ∧ EqOn (a.motion.final ∘ f i) (g i) A) :
    ∃ L : List (SupportedMotion X o),
      (∀ t x, (∀ i ∈ s, x ∉ W i) → SupportedMotion.composite L (t, x) = x) ∧
      ∀ i ∈ s, EqOn ((SupportedMotion.composite L).final ∘ f i) (g i) A := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨[], fun _ _ _ => TauCeti.Diffeotopy.refl_apply _, by simp⟩
  | @insert j s hjs ih =>
    obtain ⟨L, hfix, hmatch⟩ := ih (hW.subset (by simp))
      (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hg i (Finset.mem_insert_of_mem hi))
      (fun i hi => hlocal i (Finset.mem_insert_of_mem hi))
    obtain ⟨a, haW, ha⟩ := hlocal j (Finset.mem_insert_self _ _)
    have hWj (i) (hi : i ∈ s) : Disjoint (W i) (W j) :=
      hW (Finset.mem_insert_of_mem hi) (Finset.mem_insert_self _ _)
        (ne_of_mem_of_not_mem hi hjs)
    refine ⟨a :: L, ?_, ?_⟩
    · intro t x hx
      simpa only [SupportedMotion.composite, TauCeti.Diffeotopy.trans_apply,
        a.fix_of_chart_subset haW t x (hx j (Finset.mem_insert_self _ _))] using
          hfix t x (fun i hi => hx i (Finset.mem_insert_of_mem hi))
    · intro i hi x hx
      simp only [SupportedMotion.composite, TauCeti.Diffeotopy.final_trans,
        Diffeomorph.coe_trans, comp_apply]
      rcases Finset.mem_insert.mp hi with rfl | hi
      · rw [← comp_apply (f := a.motion.final), ha hx, TauCeti.Diffeotopy.final_apply]
        exact hfix 1 (g i x) (fun k hk hmem =>
          (hWj k hk).ne_of_mem hmem (hg i (Finset.mem_insert_self _ _) hx) rfl)
      · rw [TauCeti.Diffeotopy.final_apply a.motion,
          a.fix_of_chart_subset haW 1 _ (fun hmem =>
            (hWj i hi).ne_of_mem (hf i (Finset.mem_insert_of_mem hi) hx) hmem rfl)]
        exact hmatch i hi hx

/-- F l.587-598, 700-701: construct a finite list of actual supported ambient
factors clearing every labelled input ball. No ambient factors or disc configurations
are hypotheses. The motion is stationary outside the prescribed open region
containing the original closed balls. -/
theorem exists_supported_factors_balls_avoiding_in {H : FramedLink → Type} {c : SurfaceData X}
    (F : Filling H X o c) {Z O : Set X} (hZ : IsClosed Z) (hdense : Dense Zᶜ)
    (hO : IsOpen O) (hBO : ∀ i, F.chart i '' closedBall (0 : E4) 1 ⊆ O) :
    ∃ L : List (SupportedMotion X o),
      (∀ t x, x ∉ O → SupportedMotion.composite L (t, x) = x) ∧ ∀ i,
      Disjoint ((move F (SupportedMotion.composite L)).chart i '' closedBall (0 : E4) 1) Z := by
  obtain ⟨f, g, A, hfd, -, hfo, hgo, hA, hcover, hgf, havoid, hfO⟩ :=
    exists_disc_placements_avoiding_in F hZ hdense hO hBO
  obtain ⟨L, hfix, hL⟩ := exists_supported_factors_eqOn (o := o) Finset.univ
    (hfd.set_pairwise _) (f := fun i => ⇑(f i)) (g := fun i => ⇑(g i))
    (fun _ _ y _ => mem_range_self y)
    (fun i _ y _ => hgf i (mem_range_self y))
    (fun i _ => exists_supportedMotion_of_disc_placement (f i) (g i)
      (hgf i) (hfo i) (hgo i) hA)
  refine ⟨L, fun t x hx => hfix t x (fun i _ h => hx (hfO i h)),
    fun i => (havoid i).mono_left ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨z, hz, hzy⟩ := hcover i ⟨y, hy, rfl⟩
  exact ⟨z, (hL i (Finset.mem_univ _) hz).symm.trans
    (congrArg (SupportedMotion.composite L).final hzy)⟩

/-- F l.587-598, 700-701: construct a finite list of actual supported ambient
factors clearing every labelled input ball. No ambient factors or disc configurations
are hypotheses. The forbidden set may be any closed set with dense complement. -/
theorem exists_supported_factors_balls_avoiding {H : FramedLink → Type} {c : SurfaceData X}
    (F : Filling H X o c) {Z : Set X} (hZ : IsClosed Z) (hdense : Dense Zᶜ) :
    ∃ L : List (SupportedMotion X o), ∀ i,
      Disjoint ((move F (SupportedMotion.composite L)).chart i '' closedBall (0 : E4) 1) Z := by
  obtain ⟨L, -, hL⟩ := exists_supported_factors_balls_avoiding_in F hZ hdense isOpen_univ
    (fun _ => subset_univ _)
  exact ⟨L, hL⟩

/-- The constructed finite factors clear the balls of an actual filling, preserving
its links, dependent labels, collars and framed germ at every transport step. -/
theorem exists_isotopic_locally_generated_balls_avoiding
    {H : FramedLink → Type} {c : SurfaceData X}
    (F : Filling H X o c) {Z : Set X} (hZ : IsClosed Z) (hdense : Dense Zᶜ) :
    ∃ G : Filling H X o c, F.Isotopic G ∧
      Relation.EqvGen BallSupportedChange F G ∧
      ∀ i, Disjoint (G.chart i '' closedBall (0 : E4) 1) Z := by
  obtain ⟨L, hL⟩ := exists_supported_factors_balls_avoiding F hZ hdense
  exact ⟨move F (SupportedMotion.composite L), isotopic_move F _,
    by simpa only [SupportedMotion.transport_eq_move] using SupportedMotion.eqvGen_transport L F,
    hL⟩

end ExoticS4.Movie




