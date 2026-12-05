/-
Moving labelled filling balls by the relative ambient disc theorem (F l.588-598, 700-701).
-/
module

public import ExoticS4.Lib.Movie.Motion
public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.DiscConfiguration

/-!
# Disc placements act on the entire filling

A specified pair of finite oriented disc configurations in a preconnected open set
is compared by TauCeti's relative ambient disc theorem. Transporting the entire
filling by the resulting motion retains every link, dependent label and framing germ.
The original input ball need only lie in the compact part of its source embedding;
its chart need not equal that embedding.

This is the placement-to-filling adapter. Constructing the source and target disc
configurations from the existing collared ball charts and a regular cut is a separate
obligation; no existence of those configurations is assumed globally here.
-/

@[expose] public section

noncomputable section

namespace ExoticS4.Movie

open Set Metric Function
open scoped Manifold ContDiff Topology

variable {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
  {c : SurfaceData X}

/-- F l.588-598, 700-701: specified oriented disc placements avoiding `Z` clear
all labelled balls, transporting the entire filling, with compact support in `U`.
This is relative to the complement of `U` throughout the motion. -/
theorem exists_motion_balls_avoid_of_disc_placements (F : Filling H X o c)
    {U Z : Set X} (hU : IsOpen U) (hUc : IsPreconnected U)
    (f g : Fin F.n → TauCeti.SmoothEmbedding (𝓡 4) (𝓡 4) ∞ E4 X)
    (hfd : Pairwise (Disjoint on fun i => range (f i)))
    (hgd : Pairwise (Disjoint on fun i => range (g i)))
    (hfU : ∀ i, range (f i) ⊆ U) (hgU : ∀ i, range (g i) ⊆ U)
    (hfo : ∀ i, TauCeti.Manifold.Orientation.IsOrientationPreservingAt
      stdOrientation o (f i) 0)
    (hgo : ∀ i, TauCeti.Manifold.Orientation.IsOrientationPreservingAt
      stdOrientation o (g i) 0)
    {A : Set E4} (hA : IsCompact A)
    (hcover : ∀ i, F.chart i '' closedBall (0 : E4) 1 ⊆ f i '' A)
    (havoid : ∀ i, Disjoint (range (g i)) Z) :
    ∃ (Φ : TauCeti.Diffeotopy (𝓡 4) ∞ X) (K : Set X),
      IsCompact K ∧ K ⊆ U ∧ (∀ t, ∀ x ∉ K, Φ (t, x) = x) ∧
        ∀ i, Disjoint ((move F Φ).chart i '' closedBall (0 : E4) 1) Z := by
  obtain ⟨Φ, K, hK, hKU, hfix, hΦ⟩ :=
    TauCeti.SmoothEmbedding.exists_diffeotopy_eqOn_of_pairwise_disjoint
      (by norm_num [← Module.finrank_eq_rank, finrank_euclideanSpace_fin] :
        1 < Module.rank ℝ E4) hU hUc f g hfd hgd hfU hgU
      stdOrientation o hfo hgo hA
  refine ⟨Φ, K, hK, hKU, hfix, fun i => (havoid i).mono_left ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨z, hz, hzy⟩ := hcover i ⟨y, hy, rfl⟩
  exact ⟨z, (hΦ i hz).symm.trans (congrArg Φ.final hzy)⟩

/-- F l.588-598, 700-701: the relative ambient disc theorem acts on actual fillings,
with the original input links, dependent labels and full framing transported by `move`.
Existence of the supplied placements remains an explicit hypothesis. -/
theorem exists_isotopic_balls_avoid_of_disc_placements (F : Filling H X o c)
    {U Z : Set X} (hU : IsOpen U) (hUc : IsPreconnected U)
    (f g : Fin F.n → TauCeti.SmoothEmbedding (𝓡 4) (𝓡 4) ∞ E4 X)
    (hfd : Pairwise (Disjoint on fun i => range (f i)))
    (hgd : Pairwise (Disjoint on fun i => range (g i)))
    (hfU : ∀ i, range (f i) ⊆ U) (hgU : ∀ i, range (g i) ⊆ U)
    (hfo : ∀ i, TauCeti.Manifold.Orientation.IsOrientationPreservingAt
      stdOrientation o (f i) 0)
    (hgo : ∀ i, TauCeti.Manifold.Orientation.IsOrientationPreservingAt
      stdOrientation o (g i) 0)
    {A : Set E4} (hA : IsCompact A)
    (hcover : ∀ i, F.chart i '' closedBall (0 : E4) 1 ⊆ f i '' A)
    (havoid : ∀ i, Disjoint (range (g i)) Z) :
    ∃ G : Filling H X o c, F.Isotopic G ∧
      ∀ i, Disjoint (G.chart i '' closedBall (0 : E4) 1) Z := by
  obtain ⟨Φ, -, -, -, -, hclear⟩ :=
    exists_motion_balls_avoid_of_disc_placements F hU hUc f g hfd hgd hfU hgU
      hfo hgo hA hcover havoid
  exact ⟨move F Φ, isotopic_move F Φ, hclear⟩

end ExoticS4.Movie
