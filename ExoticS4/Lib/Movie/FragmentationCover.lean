/-
Finite coordinate cores subordinate to prescribed neighbourhoods (F l.587-601).
-/
module

public import ExoticS4.Lib.Movie.FiniteFragmentation

/-!
# A finite covering by oriented discs and compact cutoffs

Each disc can be confined to a prescribed open neighbourhood. Compactness of the
closed ambient manifold supplies finitely many plateau cores covering every point.
-/

@[expose] public section
noncomputable section
namespace ExoticS4.Movie
open Set Metric Function
open scoped Manifold ContDiff Topology
variable {X : ClosedSmooth4} {o : X.Orientation}

/-- A point is the centre of an oriented global disc inside any specified open neighbourhood. -/
theorem exists_oriented_disc_centered_mem {V : Set X} (hV : IsOpen V) {x : X} (hx : x ∈ V) :
    ∃ f : TauCeti.SmoothEmbedding (𝓡 4) (𝓡 4) ∞ E4 X,
      f 0 = x ∧ range f ⊆ V ∧
      TauCeti.Manifold.Orientation.IsOrientationPreservingAt stdOrientation o f 0 := by
  obtain ⟨e, he0, he, hle, heo⟩ :=
    TauCeti.Manifold.Orientation.exists_isOpenEmbedding_isLocalDiffeomorph_isOrientationPreservingAt
      stdOrientation o x
  obtain ⟨r, hr, hrV⟩ := Euclidean.nhds_basis_ball.mem_iff.mp
    (hle.contMDiff.continuous.continuousAt.preimage_mem_nhds
      (hV.mem_nhds (he0 ▸ hx)))
  let f := TauCeti.SmoothEmbedding.ofIsSmoothEmbedding e
    ⟨TauCeti.isImmersion_isLocalDiffeomorphAt_comp (f := id) hle Manifold.IsImmersion.id,
      he.isEmbedding⟩
  refine ⟨f.compRadialContraction le_rfl (sq_nonneg r⁻¹),
    by simpa [f] using he0, ?_,
    f.isOrientationPreservingAt_compRadialContraction le_rfl _ (by simpa [f] using heo 0)⟩
  rintro _ ⟨y, rfl⟩
  simpa [f] using hrV (TauCeti.radialContraction_mem_ball (0 : E4) y hr)

/-- Construct the finite core/cutoff cover used by spatial fragmentation.
Each entire disc, and hence each eventual factor chart, lies in its prescribed neighbourhood. -/
theorem exists_fragmentation_cover (W : X → Set X) (hW : ∀ x, IsOpen (W x))
    (hxW : ∀ x, x ∈ W x) :
    ∃ (s : Finset X)
      (f : s → TauCeti.SmoothEmbedding (𝓡 4) (𝓡 4) ∞ E4 X) (χ : s → E4 → ℝ),
      (∀ i, range (f i) ⊆ W i) ∧
      (∀ i, TauCeti.Manifold.Orientation.IsOrientationPreservingAt stdOrientation o (f i) 0) ∧
      (∀ i, ContDiff ℝ ∞ (χ i)) ∧ (∀ i, HasCompactSupport (χ i)) ∧
      ∀ x : X, ∃ i y, χ i y = 1 ∧ f i y = x := by
  choose e he0 heW heo using fun x => exists_oriented_disc_centered_mem (o := o) (hW x) (hxW x)
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun x : X => e x '' ball (0 : E4) 1)
    (fun x => (e x).isLocalDiffeomorph rfl (by simp) |>.isOpenMap _ isOpen_ball)
    (fun x _ => mem_iUnion.mpr ⟨x, 0, mem_ball_self zero_lt_one, he0 x⟩)
  let b : ContDiffBump (0 : E4) := ⟨1, 2, by norm_num, by norm_num⟩
  refine ⟨s, fun i => e i, fun _ => b, fun i => heW i, fun i => heo i,
    fun _ => b.contDiff, fun _ => b.hasCompactSupport, ?_⟩
  intro x
  obtain ⟨i, hi, y, hy, hxy⟩ := mem_iUnion₂.mp (hs (mem_univ x))
  exact ⟨⟨i, hi⟩, y, b.one_of_mem_closedBall (ball_subset_closedBall hy), hxy⟩

end ExoticS4.Movie
