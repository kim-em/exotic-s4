module

public import ExoticS4.Lib.Movie.FlagShellEndpoints
import ExoticS4.Lib.Lasagna.Compress

/-! # Comparing prescribed readings at a nested restriction

F l.585–601. Two nested reading balls need different boundary exteriors.
The left reading is first taken back to the common raw filling. The right
normalization then gives the other prescribed representative. This physical
path fits in the larger reading ball and has a stationary open collar about
its gluing sphere.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Filter Metric Set TauCeti
open scoped Manifold ContDiff Topology

namespace BallReadingContext

variable {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
  {c : SurfaceData X} {S : Syntax.{0, v} (Filling H X o c)}
  {b₀ b₁ : BallReadingContext S} {F : Filling H X o c} {p q : S.Presentation}

/-- The larger collar outside the closed smaller ball. A nested restriction
leaves this whole region fixed (F l.589–598). -/
def nestedExterior (b₀ b₁ : BallReadingContext S) : Set X :=
  (b₁.collars : Set X) \ b₀.chart.val '' closedBall (0 : E4) 1

/-- Strict inclusion of the smaller closed ball in the larger interior leaves
a common open exterior at the larger gluing sphere (F l.589–598). -/
theorem nestedExterior_open_and_contains_sphere
    (inside : b₀.chart.val '' closedBall (0 : E4) 1 ⊆ b₁.chart.val '' ball 0 1) :
    IsOpen (b₀.nestedExterior b₁) ∧
      b₁.chart.val '' sphere (0 : E4) 1 ⊆ b₀.nestedExterior b₁ := by
  have closed := ((isCompact_closedBall (0 : E4) 1).image_of_continuousOn
    b₀.chart.property.continuousOn).isClosed
  obtain ⟨_, _, hBall, hInj, _⟩ := b₁.chart.property
  refine ⟨b₁.collars.isOpen.sdiff closed, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨b₁.boundary_in_collars ⟨z, hz, rfl⟩, fun h => ?_⟩
  obtain ⟨y, hy, heq⟩ := inside h
  have hyz := hInj (hBall (ball_subset_closedBall hy)) (hBall (sphere_subset_closedBall hz)) heq
  exact (mem_ball.mp hy).ne (mem_sphere.mp (hyz.symm ▸ hz))

/-- In nested balls, the coordinate changes of any contained labelled input
compose on a neighbourhood of its entire closed ball. Both factorizations
use the original input index and parametrization (F l.585–598). -/
theorem exists_nested_input_factors
    (inside : b₀.chart.val '' closedBall (0 : E4) 1 ⊆ b₁.chart.val '' ball 0 1)
    (G : Filling H X o c) (i : Fin G.n)
    (within : G.chart i '' closedBall (0 : E4) 1 ⊆ b₀.chart.val '' ball 0 1) :
    ∃ (α γ δ : E4 → E4), IsBallChart stdOrientation α ∧ IsBallChart stdOrientation γ ∧
      IsBallChart stdOrientation δ ∧
      b₀.chart.val =ᶠ[𝓝ˢ (closedBall (0 : E4) 1)] b₁.chart.val ∘ α ∧
      G.chart i =ᶠ[𝓝ˢ (closedBall (0 : E4) 1)] b₀.chart.val ∘ γ ∧
      G.chart i =ᶠ[𝓝ˢ (closedBall (0 : E4) 1)] b₁.chart.val ∘ δ ∧
      δ =ᶠ[𝓝ˢ (closedBall (0 : E4) 1)] α ∘ γ := by
  obtain ⟨α, hα, αInside, αEq⟩ :=
    b₁.chart.property.exists_factor b₀.chart.property le_rfl inside
  obtain ⟨γ, hγ, γInside, γEq⟩ :=
    b₀.chart.property.exists_factor (G.isBallChart i) le_rfl within
  obtain ⟨δ, hδ, δInside, δEq⟩ := b₁.chart.property.exists_factor (G.isBallChart i) le_rfl
    (within.trans ((image_mono ball_subset_closedBall).trans inside))
  refine ⟨α, γ, δ, hα, hγ, hδ, αEq, γEq, δEq, ?_⟩
  have middle := αEq.and (ballChart_eventually_mem hα isOpen_ball αInside)
  obtain ⟨_, _, hBγ, _, hLocγ⟩ := hγ
  have throughMiddle : ∀ᶠ y in 𝓝ˢ (closedBall (0 : E4) 1),
      b₀.chart.val (γ y) = b₁.chart.val (α (γ y)) ∧ α (γ y) ∈ ball 0 1 :=
    eventually_nhdsSet_iff_forall.mpr fun y hy =>
      ((hLocγ y (hBγ hy)).1.contMDiffAt.continuousAt).eventually
        (eventually_nhdsSet_iff_forall.mp middle _ (ball_subset_closedBall (γInside ⟨y, hy, rfl⟩)))
  obtain ⟨_, _, hB₁, hInj₁, _⟩ := b₁.chart.property
  filter_upwards [δEq, γEq, throughMiddle, ballChart_eventually_mem hδ isOpen_ball δInside]
    with y hyδ hyγ hαγ hy
  exact hInj₁ (hB₁ (ball_subset_closedBall hy)) (hB₁ (ball_subset_closedBall hαγ.2))
    (hyδ.symm.trans (hyγ.trans hαγ.1))

/-- The two given readings, their actual ordinary representatives and the
collared path in the larger ball carrying the full defining and labelled
input-chart germs (F l.585–601). -/
structure NestedReadingMotion (b₀ b₁ : BallReadingContext S)
    (F : Filling H X o c) (p q : S.Presentation) where
  /-- The representative read by the prescribed smaller-ball presentation. -/
  leftFilling : Filling H X o c
  /-- The representative read by the prescribed larger-ball presentation. -/
  rightFilling : Filling H X o c
  /-- The ordinary slice in the original smaller coordinates. -/
  leftSlice : OrdinaryBallSlice b₀.chart.val leftFilling
  /-- The ordinary slice in the original larger coordinates. -/
  rightSlice : OrdinaryBallSlice b₁.chart.val rightFilling
  leftNormalization : RelativeBallIsotopic b₀.chart.val b₀.collars F leftFilling
  rightNormalization : RelativeBallIsotopic b₁.chart.val b₁.collars F rightFilling
  leftReading : b₀.reads p leftFilling leftSlice
  rightReading : b₁.reads q rightFilling rightSlice
  /-- The ambient path through the shared filling. -/
  motion : Diffeotopy (𝓡 4) ∞ X
  /-- The dependent input correspondence induced by the two normalizations. -/
  labels : Fin leftFilling.n ≃ Fin rightFilling.n
  realizes : RealizesMotion leftFilling rightFilling motion labels
  collared : motion.IsCollared
  support : ∀ t x, x ∉ b₁.chart.val '' ball (0 : E4) 1 → motion (t, x) = x
  fixed : ∀ t x, x ∈ b₀.nestedExterior b₁ → motion (t, x) = x

/-- Construct the path from the two prescribed normalizations. The smaller
motion fixes the common exterior because its support is inside the smaller
ball; the larger motion fixes it by its own collar condition (F l.585–598). -/
theorem exists_nestedReadingMotion
    (inside : b₀.chart.val '' closedBall (0 : E4) 1 ⊆ b₁.chart.val '' ball 0 1)
    (hp : b₀.representsRel p F) (hq : b₁.representsRel q F) :
    Nonempty (NestedReadingMotion b₀ b₁ F p q) := by
  obtain ⟨G₀, n₀, g₀, r₀⟩ := hp.2
  obtain ⟨G₁, n₁, g₁, r₁⟩ := hq.2
  let U := b₀.nestedExterior b₁
  have interiors : b₀.chart.val '' ball (0 : E4) 1 ⊆ b₁.chart.val '' ball 0 1 :=
    (image_mono ball_subset_closedBall).trans inside
  have n₀' : RelativeBallIsotopic b₁.chart.val U F G₀ := by
    obtain ⟨Φ, e, hΦ, support, _⟩ := n₀
    exact ⟨Φ, e, hΦ, fun t x hx => support t x (fun h => hx (interiors h)),
      fun t x hx => support t x (fun h => hx.2 (image_mono ball_subset_closedBall h))⟩
  have n₁' : RelativeBallIsotopic b₁.chart.val U F G₁ :=
    n₁.of_ball_subset Subset.rfl sdiff_subset
  have stationary : RelativeBallIsotopic b₁.chart.val U F F :=
    RelativeBallIsotopic.of_sameGerm (Equiv.refl _) (fun _ => rfl) (fun _ => .rfl)
      (SurfaceData.SameGerm.refl _)
  obtain ⟨Φ, e, hΦ, collared, support, fixed⟩ := n₀'.splice_endpoints stationary n₁'
  exact ⟨⟨G₀, G₁, g₀, g₁, n₀, n₁, r₀, r₁, Φ, e, hΦ, collared, support, fixed⟩⟩

namespace NestedReadingMotion

/-- On the larger open exterior the actual shell retains the entire
ordered defining germ at every time (F l.589–598). -/
theorem exterior_germ (N : NestedReadingMotion b₀ b₁ F p q)
    (inside : b₀.chart.val '' closedBall (0 : E4) 1 ⊆ b₁.chart.val '' ball 0 1) (s : ℝ) :
    let U := b₀.nestedExterior b₁
    ((shellFilling N.leftFilling N.motion s).surface.restrictRegion U).SameGerm
      (N.leftFilling.surface.restrictRegion U) :=
  shellFilling_sameGerm_exterior _ _ (nestedExterior_open_and_contains_sphere inside).1 N.fixed s

/-- The terminal band and the prescribed right representative have
matching framed and input-chart germs under the same label correspondence.
This identification is stationary at the physical seam (F l.589–598). -/
theorem terminal_germs (N : NestedReadingMotion b₀ b₁ F p q) {s : ℝ} (hs : 3 / 4 ≤ s) :
    RealizesMotion (shellFilling N.leftFilling N.motion s) N.rightFilling
      (Diffeotopy.refl (𝓡 4) ∞ X) N.labels := by
  let endpoint (G : {G : Filling H X o c // G.n = N.leftFilling.n}) : Prop :=
    RealizesMotion G.val N.rightFilling (Diffeotopy.refl (𝓡 4) ∞ X)
      ((finCongr G.property).trans N.labels)
  have he : (⟨shellFilling N.leftFilling N.motion s, rfl⟩ :
      {G : Filling H X o c // G.n = N.leftFilling.n}) = ⟨move N.leftFilling N.motion, rfl⟩ :=
    Subtype.ext (shellFilling_eq_terminal _ _ hs)
  have h : endpoint ⟨move N.leftFilling N.motion, rfl⟩ := by
    change RealizesMotion (move N.leftFilling N.motion) N.rightFilling
      (Diffeotopy.refl (𝓡 4) ∞ X) ((finCongr (rfl : N.leftFilling.n = _)).trans N.labels)
    simpa only [finCongr_refl, Equiv.refl_trans] using N.realizes.from_move
  have h' : endpoint ⟨shellFilling N.leftFilling N.motion s, rfl⟩ := he.symm ▸ h
  change RealizesMotion (shellFilling N.leftFilling N.motion s) N.rightFilling
    (Diffeotopy.refl (𝓡 4) ∞ X) ((finCongr (rfl : N.leftFilling.n = _)).trans N.labels) at h'
  simpa only [finCongr_refl, Equiv.refl_trans] using h'

/-- Compare prescribed readings from different ball images along this
actual nested motion. The shell reader supplies decorated strips and its
end readings are realized at the same ordinary representatives as the
prescribed presentations (F l.585–601). -/
theorem compare
    {hi : b₀.admissible F} {hj : b₁.admissible F}
    (p₀ : b₀.syntaxIn.Presentation) (p₁ : b₁.syntaxIn.Presentation)
    (hp : b₀.syntaxIn.represents p₀ ⟨F, hi⟩) (hq : b₁.syntaxIn.represents p₁ ⟨F, hj⟩)
    (T₀ : BallMovieTargets S b₀.admissible b₀.adapted b₀.representsRel b₀.localStep
      b₀.chart b₀.collars)
    (T₁ : BallMovieTargets S b₁.admissible b₁.adapted b₁.representsRel b₁.localStep
      b₁.chart b₁.collars)
    (N : NestedReadingMotion b₀ b₁ F p₀.val p₁.val)
    {M : Type} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
    {A : FlagFamily M} {catalogue : FlagModelCatalogue}
    (D : DecoratedShellReading S A catalogue (shellFilling N.leftFilling N.motion))
    (left : ∀ h, let m := (D.read 0 h).val
      b₀.adapted m ∧ S.represents m F ∧ b₀.reads m N.leftFilling N.leftSlice)
    (right : ∀ h, let m := (D.read 1 h).val
      b₁.adapted m ∧ S.represents m F ∧ b₁.reads m N.rightFilling N.rightSlice) :
    Relation.EqvGen S.step p₀.val p₁.val :=
  let ⟨cover⟩ := exists_finite_model_cover D.generic D.models
  let ⟨adapts₀, raw₀, reads₀⟩ := left cover.left_nonexceptional
  let ⟨adapts₁, raw₁, reads₁⟩ := right cover.right_nonexceptional
  have l : b₀.syntaxIn.represents ⟨(D.read 0 cover.left_nonexceptional).val, adapts₀⟩ ⟨F, hi⟩ :=
    ⟨raw₀, hp.2.1, N.leftFilling, N.leftNormalization, N.leftSlice, reads₀⟩
  have r : b₁.syntaxIn.represents ⟨(D.read 1 cover.right_nonexceptional).val, adapts₁⟩ ⟨F, hj⟩ :=
    ⟨raw₁, hq.2.1, N.rightFilling, N.rightNormalization, N.rightSlice, reads₁⟩
  .trans _ _ _ (b₀.compare_same_filling T₀ hp l)
    (.trans _ _ _ (D.compare cover) (b₁.compare_same_filling T₁ r hq))

end NestedReadingMotion
end BallReadingContext
end ExoticS4.Movie
