module

public import ExoticS4.Lib.Movie.DecoratedShellReading
public import ExoticS4.Lib.Movie.FlagShellCore
public import ExoticS4.Lib.Movie.SubstitutionCuts
import ExoticS4.Lib.Lasagna.Compress

/-!
# Exterior and input germs of the flag-change shell

F l.585–601. The larger reading chart contains the transition. A common
padded exterior remains stationary. Inner input charts are read in their
original smaller coordinates, composed with the inverse frame in the
larger chart. The transported filling retains the original dependent labels.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set Filter Metric TauCeti
open scoped Manifold ContDiff Topology

variable {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
  {c : SurfaceData X} {S : Syntax.{0, v} (Filling H X o c)}

/-- The image of a closed input ball in an open region gives an ambient
neighbourhood of the entire closed unit ball in its source chart
(F l.589–598). -/
theorem ballChart_eventually_mem {Z : Type} [TopologicalSpace Z]
    [ChartedSpace E4 Z] [IsManifold (𝓡 4) ∞ Z]
    {orientation : TauCeti.Manifold.Orientation (𝓡 4) Z (Fin 4)}
    {χ : E4 → Z} (hχ : IsBallChart orientation χ)
    {U : Set Z} (hU : IsOpen U) (hχU : χ '' closedBall 0 1 ⊆ U) :
    ∀ᶠ y in 𝓝ˢ (closedBall (0 : E4) 1), χ y ∈ U := by
  obtain ⟨W, _, hBW, _, hloc⟩ := hχ
  exact eventually_nhdsSet_iff_forall.mpr fun y hy =>
    ((hloc y (hBW hy)).1.contMDiffAt.continuousAt).eventually
      (hU.mem_nhds (hχU ⟨y, hy, rfl⟩))

/-- The whole initial band carries the original filling, with its original
charts and tags (F l.589–598). -/
theorem shellFilling_eq_initial (F : Filling H X o c) (Φ : Diffeotopy (𝓡 4) ∞ X)
    {s : ℝ} (hs : s ≤ 1 / 4) : shellFilling F Φ s = F := by
  have hclock : (⟨collaredSmoothTransition s, collaredSmoothTransition_mem s⟩ : unitInterval) = 0 :=
    Subtype.ext (collaredSmoothTransition_eq_zero_of_le hs)
  simpa only [shellFilling, hclock, Diffeotopy.timeSlice_zero, move, Diffeotopy.final_refl]
    using move_refl F

/-- The whole terminal band carries the exact ambient image, with all input
charts and tags transported by the endpoint map (F l.589–598). -/
theorem shellFilling_eq_terminal (F : Filling H X o c) (Φ : Diffeotopy (𝓡 4) ∞ X)
    {s : ℝ} (hs : 3 / 4 ≤ s) : shellFilling F Φ s = move F Φ := by
  have hclock : (⟨collaredSmoothTransition s, collaredSmoothTransition_mem s⟩ : unitInterval) = 1 :=
    Subtype.ext (collaredSmoothTransition_eq_one_of_ge hs)
  simp only [shellFilling, move, hclock, Diffeotopy.final_def]

/-- A stationary region keeps the complete ordered normal equation and the
carrier at every time of the collared clock (F l.589–598). -/
theorem shellFilling_agrees_on_fixed (F : Filling H X o c)
    (Φ : Diffeotopy (𝓡 4) ∞ X) {U : Set X}
    (fixed : ∀ t x, x ∈ U → Φ (t, x) = x) (s : ℝ) :
    AgreeOn (shellFilling F Φ s).surface F.surface U := by
  let t : unitInterval := ⟨collaredSmoothTransition s, collaredSmoothTransition_mem s⟩
  intro x hx
  have he : (Φ.timeSlice t).symm x = x :=
    (Φ.timeSlice t).symm_apply_eq.mpr
      ((Φ.timeSlice_apply t x).trans (fixed t x hx)).symm
  change (x ∈ (Φ.timeSlice t).toEquiv '' F.surface.carrier ↔ x ∈ F.surface.carrier) ∧
    F.surface.f ((Φ.timeSlice t).symm x) = F.surface.f x
  exact ⟨(Set.mem_image_equiv (f := (Φ.timeSlice t).toEquiv)).trans
    (iff_of_eq (congrArg (· ∈ F.surface.carrier) he)), congrArg F.surface.f he⟩

/-- In the open stationary exterior the two restricted sheets have exactly
the same defining germ, including points off the carrier (F l.589–598). -/
theorem shellFilling_sameGerm_exterior (F : Filling H X o c)
    (Φ : Diffeotopy (𝓡 4) ∞ X) {U : Set X} (hU : IsOpen U)
    (fixed : ∀ t x, x ∈ U → Φ (t, x) = x) (s : ℝ) :
    ((shellFilling F Φ s).surface.restrictRegion U).SameGerm
      (F.surface.restrictRegion U) :=
  let h := shellFilling_agrees_on_fixed F Φ fixed s
  ⟨Set.ext fun x => ⟨fun hx => ⟨(h x hx.2).1.mp hx.1, hx.2⟩,
      fun hx => ⟨(h x hx.2).1.mpr hx.1, hx.2⟩⟩,
    (show ∀ᶠ x in 𝓝ˢ ((shellFilling F Φ s).surface.restrictRegion U).carrier, x ∈ U from
      hU.mem_nhdsSet.mpr inter_subset_right).mono fun x hx => (h x hx).2⟩

/-- Excluded input balls retain their original chart on a neighbourhood
of the whole closed ball, and their original dependent tag
(F l.589–598). -/
theorem shellFilling_chart_germ_exterior (F : Filling H X o c)
    (Φ : Diffeotopy (𝓡 4) ∞ X) {U : Set X} (hU : IsOpen U)
    (fixed : ∀ t x, x ∈ U → Φ (t, x) = x) (i : Fin F.n)
    (hi : F.chart i '' closedBall 0 1 ⊆ U) (s : ℝ) :
    (shellFilling F Φ s).tag i = F.tag i ∧
      (shellFilling F Φ s).chart i =ᶠ[𝓝ˢ (closedBall (0 : E4) 1)] F.chart i :=
  ⟨shellFilling_tag F Φ s i, (ballChart_eventually_mem (F.isBallChart i) hU hi).mono
    fun y hy => (shellFilling_chart F Φ s i y).trans
      ((Φ.timeSlice_apply _ _).trans (fixed _ _ hy))⟩

namespace BallReadingContext

/-- The same collection of jointly ordinary product patches is valid
throughout a shell supported away from the closed collar and every retained
tube (F l.589–598). -/
theorem hasProductCollars_shellFilling (b : BallReadingContext S)
    {F : Filling H X o c} (prod : b.HasProductCollars F)
    (Φ : Diffeotopy (𝓡 4) ∞ X) {U : Set X}
    (fixed : ∀ t x, x ∈ U → Φ (t, x) = x)
    (hcollar : closure (b.collars : Set X) ⊆ U)
    (htubes : ∀ P ∈ b.productPatches, b.chart.val '' P.tube ⊆ U) (s : ℝ) :
    b.HasProductCollars (shellFilling F Φ s) :=
  let h := shellFilling_agrees_on_fixed F Φ fixed s
  ⟨fun z hz hC hzF => prod.1 z hz hC ((h _ (hcollar hC)).1.mp hzF),
    fun P hP z hz =>
      let ha := h (b.chart.val z) (htubes P hP ⟨z, hz, rfl⟩)
      let hp := prod.2 P hP z hz
      ⟨ha.1.trans hp.1, ha.2.trans hp.2⟩⟩

end BallReadingContext

/-- An input contained in the larger reading chart has one original factor
chart throughout the shell. Applying the actual coordinate motion to that
factor gives the complete transported chart germ, including when the input
meets the transition region (F l.589–598). -/
theorem exists_shellFilling_chart_germ_in_chart {β : E4 → X} (hβ : IsBallChart o β)
    (F : Filling H X o c) (Φ : Diffeotopy (𝓡 4) ∞ X) {ρ : ℝ} (hρ : ρ ≤ 1)
    (motion : ℝ → E4 → E4)
    (hmatch : ∀ (t : unitInterval) z, z ∈ ball 0 ρ → Φ (t, β z) = β (motion t z))
    (i : Fin F.n) (hi : F.chart i '' closedBall 0 1 ⊆ β '' ball 0 ρ) :
    ∃ γ : E4 → E4, IsBallChart stdOrientation γ ∧
      γ '' closedBall 0 1 ⊆ ball 0 ρ ∧
      ∀ s : ℝ, (shellFilling F Φ s).tag i = F.tag i ∧
        (shellFilling F Φ s).chart i =ᶠ[𝓝ˢ (closedBall (0 : E4) 1)]
          fun y => β (motion (collaredSmoothTransition s) (γ y)) := by
  obtain ⟨γ, hγ, hγρ, hfactor⟩ := hβ.exists_factor (F.isBallChart i) hρ hi
  refine ⟨γ, hγ, hγρ, fun s => ⟨shellFilling_tag F Φ s i, ?_⟩⟩
  filter_upwards [hfactor, ballChart_eventually_mem hγ isOpen_ball hγρ] with y hy hmem
  rw [shellFilling_chart, hy, Diffeotopy.timeSlice_apply]
  exact hmatch _ _ hmem

namespace ReadingRotation

/-- The coordinate formula of the enlarged shell transports the original
factor chart through the full transition, with its dependent label
(F l.589–598). -/
theorem exists_shellFilling_chart_germ (R : ReadingRotation)
    {β : E4 → X} (hβ : IsBallChart o β) (F : Filling H X o c)
    (Φ : Diffeotopy (𝓡 4) ∞ X) {a b : ℝ}
    (hmatch : ∀ (t : unitInterval) z, z ∈ closedBall 0 1 →
      Φ (t, β z) = β (R.slice a b t z))
    (i : Fin F.n) (hi : F.chart i '' closedBall 0 1 ⊆ β '' ball 0 1) :
    ∃ γ : E4 → E4, IsBallChart stdOrientation γ ∧
      γ '' closedBall 0 1 ⊆ ball 0 1 ∧
      ∀ s : ℝ, (shellFilling F Φ s).tag i = F.tag i ∧
        (shellFilling F Φ s).chart i =ᶠ[𝓝ˢ (closedBall (0 : E4) 1)]
          fun y => β (R.slice a b (collaredSmoothTransition s) (γ y)) :=
  exists_shellFilling_chart_germ_in_chart hβ F Φ le_rfl (fun t z => R.slice a b t z)
    (fun t z hz => hmatch t z (ball_subset_closedBall hz)) i hi

/-- A ball wholly in the rigid interior has one factor chart in the larger
ball. At every time its physical input chart is the same factor followed
by the inverse frame in the larger chart. Both full chart germs and the
original dependent tag are retained (F l.589–598). -/
theorem exists_shellFilling_chart_germ_inner (R : ReadingRotation)
    {β : E4 → X} (hβ : IsBallChart o β) (F : Filling H X o c)
    (Φ : Diffeotopy (𝓡 4) ∞ X) {a ρ : ℝ} (hρ : ρ ≤ 1) (hρa : ρ ^ 2 ≤ a)
    (inner : ∀ t (z : E4), ‖z‖ ^ 2 ≤ a → Φ (t, β z) = β ((R.frame t).symm z))
    (i : Fin F.n) (hi : F.chart i '' closedBall 0 1 ⊆ β '' ball 0 ρ) :
    ∃ γ : E4 → E4, IsBallChart stdOrientation γ ∧
      γ '' closedBall 0 1 ⊆ ball 0 ρ ∧
      ∀ s : ℝ, (shellFilling F Φ s).tag i = F.tag i ∧
        (shellFilling F Φ s).chart i =ᶠ[𝓝ˢ (closedBall (0 : E4) 1)]
          fun y => β ((R.frame (collaredSmoothTransition s)).symm (γ y)) :=
  exists_shellFilling_chart_germ_in_chart hβ F Φ hρ (fun t => (R.frame t).symm)
    (fun t z hz =>
      have hn : ‖z‖ ≤ ρ := (mem_ball_zero_iff.mp hz).le
      have hsq : ‖z‖ ^ 2 ≤ a :=
        ((sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hn)).mpr hn).trans hρa
      inner t z hsq) i hi

end ReadingRotation

/-- The complement of the outer cutoff in the enlarged chart is open and
gives one stationary exterior for all its actual shell slices (F l.589–598).
In particular the large ball's gluing sphere lies in that exterior. -/
theorem shellFilling_exterior {β : E4 → X} (hβ : IsBallChart o β) {b : ℝ} (hb : b < 1)
    (F : Filling H X o c) (Φ : Diffeotopy (𝓡 4) ∞ X)
    (fixed : ∀ t x, x ∉ β '' closedBall 0 (Real.sqrt b) → Φ (t, x) = x) :
    let U := (β '' closedBall (0 : E4) (Real.sqrt b))ᶜ
    IsOpen U ∧ β '' sphere (0 : E4) 1 ⊆ U ∧
      ∀ s : ℝ, ((shellFilling F Φ s).surface.restrictRegion U).SameGerm
        (F.surface.restrictRegion U) := by
  dsimp only
  have hr : Real.sqrt b < 1 := (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1)).mpr (by simpa using hb)
  have hsub : closedBall (0 : E4) (Real.sqrt b) ⊆ closedBall 0 1 :=
    closedBall_subset_closedBall hr.le
  have hclosed := ((isCompact_closedBall (0 : E4) (Real.sqrt b)).image_of_continuousOn
    (hβ.continuousOn.mono hsub)).isClosed
  obtain ⟨W, _, hW, hinj, _⟩ := hβ
  refine ⟨hclosed.isOpen_compl, ?_, shellFilling_sameGerm_exterior F Φ hclosed.isOpen_compl fixed⟩
  rintro y ⟨z, hz, rfl⟩ ⟨w, hw, heq⟩
  have hzw := hinj (hW (hsub hw)) (hW (sphere_subset_closedBall hz)) heq
  exact hr.not_ge ((mem_sphere_zero_iff_norm.mp hz) ▸ mem_closedBall_zero_iff.mp (hzw ▸ hw))

end ExoticS4.Movie
