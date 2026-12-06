/-
Locality of actual ball substitutions away from cuts (F l.601-605, 700-701).
-/
module

public import ExoticS4.Lib.Movie.Germs

/-!
# Substitution retains the full germ at every disjoint cut

These statements apply to the existing `Filling.IsSubst` relation, retaining its
input-chart germs and dependent labels. They do not assert existence of a glued
filling for arbitrary substitution data. The result is independent of the shape of
the cut: parallel levels, relative cut graphs and unions of hierarchy faces are all
allowed. No movie marking or evaluation is assumed.
-/

@[expose] public section

namespace ExoticS4

open Set Metric Filter
open scoped Manifold ContDiff Topology

namespace SurfaceData

variable {W : Type}

/-- Restrict the carrier to a region while keeping the complete defining map.
This is data for a cut piece, not an assertion of a boundaryless surface structure. -/
def restrictRegion (S : SurfaceData W) (region : Set W) : SurfaceData W :=
  ⟨S.carrier ∩ region, S.f⟩

end SurfaceData

namespace Filling.IsSubst

variable {W : Type} [TopologicalSpace W] [ChartedSpace E4 W]
  [IsManifold (𝓡 4) ∞ W] {H : FramedLink → Type}
  {o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)} {c : SurfaceData W}
  {F F' : Filling H W o c} {i : Fin F.n} {G : BallFilling H (F.link i)}

/-- F l.601, 700-701: substitution changes no carrier point on any region disjoint
from the substituted closed ball, including a whole hierarchy of cutting faces. -/
theorem carrier_inter_eq (h : F.IsSubst i G F') {region : Set W}
    (hd : Disjoint (F.chart i '' closedBall (0 : E4) 1) region) :
    F'.surface.carrier ∩ region = F.surface.carrier ∩ region := by
  obtain ⟨_, _, _, hc, _, _⟩ := h
  rw [hc, union_inter_distrib_right,
    Set.disjoint_iff_inter_eq_empty.mp (hd.mono_left (image_mono inter_subset_right)),
    union_empty]

/-- F l.700-701: substitution off a cut preserves its complete defining germ,
not merely its cut link as an unframed subset. -/
theorem sameGerm_restrictRegion (h : F.IsSubst i G F') {region : Set W}
    (hd : Disjoint (F.chart i '' closedBall (0 : E4) 1) region) :
    (F.surface.restrictRegion region).SameGerm (F'.surface.restrictRegion region) := by
  exact ⟨(h.carrier_inter_eq hd).symm,
    (show F'.surface.f =ᶠ[𝓝ˢ F.surface.carrier] F.surface.f from
      h.choose_spec.2.2.2.1).symm.filter_mono (nhdsSet_mono inter_subset_left)⟩

/-- F l.700-701: a genuine unit-ball substitution cannot introduce a ball meeting
a cut that misses every original closed input ball. Both old and inserted chart
germs are used, so labels are never evaluated on split balls. -/
theorem balls_disjoint (h : F.IsSubst i G F') (hG : G.IsInUnitBall)
    {cut : Set W} (hclear : ∀ j, Disjoint (F.chart j '' closedBall (0 : E4) 1) cut) :
    ∀ j, Disjoint (F'.chart j '' closedBall (0 : E4) 1) cut := by
  obtain ⟨e, hold, hnew, _, _, _⟩ := h
  refine (e.symm.surjective.forall
    (p := fun j => Disjoint (F'.chart j '' closedBall (0 : E4) 1) cut)).mpr ?_
  rintro (j | j)
  · exact (hclear j.val).mono_left
      (show F'.chart (e.symm (.inl j)) '' closedBall (0 : E4) 1 ⊆
        F.chart j.val '' closedBall (0 : E4) 1 from
        image_subset_iff.mpr fun y hy =>
          ⟨y, hy, ((hold j).2.self_of_nhdsSet y hy).symm⟩)
  · exact (hclear i).mono_left
      (show F'.chart (e.symm (.inr j)) '' closedBall (0 : E4) 1 ⊆
        F.chart i '' closedBall (0 : E4) 1 from
        image_subset_iff.mpr fun y hy =>
          ⟨G.chart j y, ball_subset_closedBall ((hG.1 j) ⟨y, hy, rfl⟩),
            ((hnew j).2.self_of_nhdsSet y hy).symm⟩)

end Filling.IsSubst

end ExoticS4
