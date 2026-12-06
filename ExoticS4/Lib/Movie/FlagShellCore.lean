module

public import ExoticS4.Lib.Movie.FlagChange
import ExoticS4.Lib.Movie.BallChartMotion

/-!
# A common source for the flag-change annulus

F l.589–601. Use the larger comparison ball for the source of the movie. Both
cutoffs lie inside its unit sphere. Every cut is read on a subset of one
compact core, including the points actually moving in the transition annulus.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set Function Metric TauCeti
open scoped Manifold ContDiff Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation} {c : SurfaceData X}

/-- The part of the same source core read in a chosen coordinate window.
Windows can be inner balls, annuli, or bands between height cuts (F l.589–601). -/
def FlagFamily.readingWindow (A : FlagFamily M) (s : ℝ) (W : Set E4) : Set M :=
  A.core ∩ A.embed s ⁻¹' (ballFlagCoordinates '' W)

/-- The coordinate point of the actual embedding decides membership in a window. -/
theorem FlagFamily.mem_readingWindow {A : FlagFamily M} {s : ℝ} {W : Set E4} {p : M} :
    p ∈ A.readingWindow s W ↔ p ∈ A.core ∧ ballFlagEquiv.symm (A.embed s p) ∈ W :=
  and_congr_right (fun _ => ⟨fun ⟨z, hz, he⟩ =>
    ((congrArg ballFlagEquiv.symm he.symm).trans (ballFlagEquiv.symm_apply_apply z)).symm ▸ hz,
    fun h => ⟨_, h, ballFlagEquiv.apply_symm_apply _⟩⟩)

/-- Closed windows retain compact source pieces, including both cuts. -/
theorem FlagFamily.compact_readingWindow (A : FlagFamily M) (s : ℝ) {W : Set E4}
    (hW : IsClosed W) : IsCompact (A.readingWindow s W) :=
  A.compact_core.inter_right
    ((ballFlagEquiv.toHomeomorph.isClosedMap W hW).preimage (A.embedding s).continuous)

namespace ReadingRotation

variable (R : ReadingRotation)

/-- The cutoff changes the axes at a point while preserving its radius,
including at intermediate radii of the annulus. -/
theorem norm_slice (a b s : ℝ) (x : E4) : ‖R.slice a b s x‖ = ‖x‖ :=
  (R.frame (clock a b s x)).symm.norm_map x

/-- For a stationary input sheet every radial band uses exactly the same
source points throughout the comparison, including its two boundary spheres. -/
theorem collaredFamily_radial_window (a b : ℝ) (A : FlagFamily M)
    (hA : ∀ t, A.embed t = A.embed 0) (s : ℝ) (radii : Set ℝ) :
    (R.collaredFamily a b A).readingWindow s {z | ‖z‖ ∈ radii} =
      A.readingWindow 0 {z | ‖z‖ ∈ radii} := by
  let t := collaredSmoothTransition s
  ext p
  have he : ballFlagEquiv.symm ((R.collaredFamily a b A).embed s p) =
      R.slice a b t (ballFlagEquiv.symm (A.embed t p)) := ballFlagEquiv.symm_apply_apply _
  simp only [FlagFamily.mem_readingWindow, mem_ofPred_eq, he, R.norm_slice, hA t]
  rfl

/-- Ambient motion for a comparison ball already large enough to house the
whole shell (F l.589–598). Beyond the outer cutoff it is the identity. -/
theorem exists_motion_inside_readingBall {β : E4 → X} (hβ : IsBallChart o β)
    {a b : ℝ} (hab : a < b) (hb : b < 1) :
    ∃ Φ : Diffeotopy (𝓡 4) ∞ X,
      (∀ t z, z ∈ closedBall 0 1 → Φ (t, β z) = β (R.slice a b t z)) ∧
      ∀ t x, x ∉ β '' closedBall 0 (Real.sqrt b) → Φ (t, x) = x := by
  obtain ⟨U, hU, hBU, hinj, hloc⟩ := hβ
  have hrad : Real.sqrt b ≤ 1 := Real.sqrt_le_one.mpr hb.le
  have fix (t : unitInterval) (z : E4) (hz : z ∉ closedBall 0 (Real.sqrt b)) :
      R.motion a b (t, z) = z := by
    apply R.slice_outer hab
    have hr : Real.sqrt b ≤ ‖z‖ :=
      le_of_not_ge (fun h => hz (mem_closedBall_zero_iff.mpr h))
    exact (Real.sqrt_le_iff.mp hr).2
  obtain ⟨Φ, he, hf⟩ := exists_motion_in_ballChart (U := ⟨U, hU⟩) hinj
    (fun z hz => (hloc z hz).1) (R.motion a b)
    (isCompact_closedBall 0 (Real.sqrt b)) ((closedBall_subset_closedBall hrad).trans hBU) fix
  exact ⟨Φ, fun t z hz => he t z (hBU hz), hf⟩

/-- Exact carrier over any window of the continued core under the real shell
motion. This identity includes the transition region even when no interior
or exterior rigid formula applies there (F l.589–601). -/
theorem family_readingWindow (a b : ℝ) (A : FlagFamily M) (s : ℝ) {S : SurfaceData E4}
    (hA : A.embed s '' A.core = ballFlagCoordinates '' S.carrier) (W : Set E4) :
    (R.family a b A).embed s '' (R.family a b A).readingWindow s W =
      ballFlagCoordinates '' ((S.map (R.slice a b s).toEquiv).carrier ∩ W) := by
  let B := R.family a b A
  have point (p : M) : B.embed s p =
      ballFlagCoordinates (R.slice a b s (ballFlagEquiv.symm (A.embed s p))) := rfl
  have core : B.embed s '' B.core =
      ballFlagCoordinates '' (S.map (R.slice a b s).toEquiv).carrier := by
    apply Subset.antisymm
    · rintro _ ⟨p, hp, rfl⟩
      obtain ⟨z, hz, he⟩ := hA.subset ⟨p, hp, rfl⟩
      have inv := (congrArg ballFlagEquiv.symm he.symm).trans (ballFlagEquiv.symm_apply_apply z)
      exact ⟨_, ⟨z, hz, rfl⟩,
        (congrArg (ballFlagCoordinates ∘ R.slice a b s) inv.symm).trans (point p).symm⟩
    · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      obtain ⟨p, hp, he⟩ := hA.superset ⟨z, hz, rfl⟩
      exact ⟨p, hp, (point p).trans (congrArg (ballFlagCoordinates ∘ R.slice a b s)
        ((congrArg ballFlagEquiv.symm he).trans (ballFlagEquiv.symm_apply_apply z)))⟩
  change B.embed s '' (B.core ∩ B.embed s ⁻¹' (ballFlagCoordinates '' W)) = _
  rw [image_inter_preimage, core, image_inter (f := ballFlagCoordinates) ballFlagEquiv.injective]

/-- For a slice of the ambient motion, the coordinate shell carries exactly
the physical surface in the enlarged closed ball, with its full ordered
normal equation there (F l.589–598). -/
theorem realises_shell_surface {β : E4 → X} (F : Filling H X o c) {a b : ℝ}
    (Φ : Diffeotopy (𝓡 4) ∞ X) (t : unitInterval)
    (hΦ : ∀ z ∈ closedBall 0 1, Φ (t, β z) = β (R.slice a b t z)) :
    let S := (readingSurface β F).map (R.slice a b t).toEquiv
    let G := F.surface.map (Φ.timeSlice t).toEquiv
    S.carrier = closedBall 0 1 ∩ β ⁻¹' G.carrier ∧
      ∀ z ∈ closedBall 0 1, S.f z = G.f (β z) := by
  let D := R.slice a b t
  have mem (z : E4) : D z ∈ closedBall 0 1 ↔ z ∈ closedBall 0 1 := by
    simp only [mem_closedBall_zero_iff, D, R.norm_slice]
  have invmem (z : E4) (hz : z ∈ closedBall 0 1) : D.symm z ∈ closedBall 0 1 :=
    (mem _).mp ((congrArg (· ∈ closedBall (0 : E4) 1) (D.apply_symm_apply z)).mpr hz)
  have along (z : E4) (hz : z ∈ closedBall 0 1) :
      (Φ.timeSlice t).symm (β z) = β (D.symm z) :=
    (Φ.timeSlice t).injective (((Φ.timeSlice t).apply_symm_apply _).trans
      ((congrArg β (D.apply_symm_apply z)).symm.trans
        (((Φ.timeSlice_apply t _).trans (hΦ _ (invmem z hz))).symm)))
  constructor
  · ext z
    constructor
    · rintro ⟨y, ⟨hy, hf⟩, rfl⟩
      exact ⟨(mem y).mpr hy, β y, hf, (Φ.timeSlice_apply t _).trans (hΦ y hy)⟩
    · rintro ⟨hz, x, hx, he⟩
      have inv := (congrArg (Φ.timeSlice t).symm he.symm).trans ((Φ.timeSlice t).symm_apply_apply x)
      exact ⟨D.symm z, ⟨invmem z hz,
        (congrArg (· ∈ F.surface.carrier) ((along z hz).symm.trans inv)).mpr hx⟩,
        D.apply_symm_apply z⟩
  · intro z hz
    exact congrArg F.surface.f (along z hz).symm

/-- Starting from an actual filling in an enlarged oriented chart, choose
one compact source containing the full moving annulus. At all comparison
times its restriction to every window is exactly the corresponding part of
the physically transported surface. The ambient motion fixes the exterior
of the outer cutoff. Analytic classification still concerns this whole core. -/
theorem exists_shell_reading_core {β : E4 → X} (hβ : IsBallChart o β)
    (F : Filling H X o c) {a b : ℝ} (hab : a < b) (hb : b < 1) :
    ∃ Φ : Diffeotopy (𝓡 4) ∞ X,
      (∀ t z, z ∈ closedBall 0 1 → Φ (t, β z) = β (R.slice a b t z)) ∧
      (∀ t z, ‖z‖ ^ 2 ≤ a → Φ (t, β z) = β ((R.frame t).symm z)) ∧
      (∀ t x, x ∉ β '' closedBall 0 (Real.sqrt b) → Φ (t, x) = x) ∧
      ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace FlagSourcePlane M)
        (_ : IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M) (A : FlagFamily M),
        (∀ s, A.embed s = A.embed 0) ∧
        A.embed 0 '' A.core = ballFlagCoordinates '' (readingSurface β F).carrier ∧
        ∀ s : ℝ,
          let t : unitInterval := ⟨collaredSmoothTransition s, collaredSmoothTransition_mem s⟩
          let B := R.collaredFamily a b A
          let G := F.surface.map (Φ.timeSlice t).toEquiv
          (∀ W : Set E4, B.embed s '' B.readingWindow s W =
            ballFlagCoordinates '' ((closedBall 0 1 ∩ β ⁻¹' G.carrier) ∩ W)) ∧
          ∀ z ∈ closedBall 0 1, ((readingSurface β F).map (R.slice a b t).toEquiv).f z =
            G.f (β z) := by
  obtain ⟨Φ, hΦ, hfix⟩ := R.exists_motion_inside_readingBall hβ hab hb
  obtain ⟨M, top, charts, manifold, A, hA, hcore⟩ := exists_stationary_readingFlag hβ F
  have inner (t : unitInterval) (z : E4) (hz : ‖z‖ ^ 2 ≤ a) :
      Φ (t, β z) = β ((R.frame t).symm z) :=
    (hΦ t z (mem_closedBall_zero_iff.mpr
      ((sq_le_one_iff₀ (norm_nonneg z)).mp (hz.trans (hab.le.trans hb.le))))).trans
        (congrArg β (R.slice_inner hab t hz))
  refine ⟨Φ, hΦ, inner, hfix, M, top, charts, manifold, A, hA, hcore, fun s => ?_⟩
  let t : unitInterval := ⟨collaredSmoothTransition s, collaredSmoothTransition_mem s⟩
  have hs := R.realises_shell_surface F Φ t (hΦ t)
  refine ⟨fun W => ?_, hs.2⟩
  exact (R.family_readingWindow a b A t ((congrArg (· '' A.core) (hA t)).trans hcore) W).trans
    (congrArg (fun K : Set E4 => ballFlagCoordinates '' (K ∩ W)) hs.1)

end ReadingRotation
end ExoticS4.Movie
