module

public import ExoticS4.Lib.Lasagna.Sphere
public import ExoticS4.Lib.Movie.BallMovieAtlas
public import ExoticS4.Lib.Movie.InputDefining

/-!
# Common balls for changing a reading

F l.585–601. A common enlargement of two full reading domains can fail on
the standard four-sphere. In any connected closed ambient manifold, oriented
reading balls are joined by finite chains of strict inclusions in either
direction. Realizing the restrictions of a decorated movie along these
inclusions is an additional geometric obligation.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Filter Set Metric Relation
open scoped ContDiff Manifold Topology

variable {X : ClosedSmooth4} {o : X.Orientation}

/-- The controlled open part of a parametrized reading ball (F l.585–598). -/
def readingInterior {Y : Type*} (β : E4 → Y) : Set Y := β '' ball 0 1

/-- A smaller reading has room for padding through its entire gluing sphere
inside the larger reading (F l.589–598). -/
def ReadingBallInside {Y : Type*} (β γ : E4 → Y) : Prop :=
  β '' closedBall 0 1 ⊆ readingInterior γ

/-- The reading interior is open even when the chart is only controlled on
a neighbourhood of the closed ball (F l.585–598). -/
theorem isOpen_readingInterior {β : E4 → X} (hβ : IsBallChart o β) :
    IsOpen (readingInterior β) :=
  let ⟨Φ, hdom, hagree⟩ := exists_inputPartialDiffeomorph hβ
  let hsub := (ball_subset_closedBall (x := (0 : E4)) (ε := 1)).trans hdom
  (congrArg IsOpen (Set.image_congr (hagree.mono hsub))).mp
    (Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source isOpen_ball hsub)

/-- One can place the entire closed chart inside any open neighbourhood of a
specified point while retaining that point in its interior (F l.589–598). -/
theorem exists_readingBall_within (o : X.Orientation) {U : Set X}
    (hU : IsOpen U) {x : X} (hx : x ∈ U) :
    ∃ β : E4 → X, IsBallChart o β ∧ x ∈ readingInterior β ∧ range β ⊆ U :=
  let ⟨f, hcenter, hinside, hpos⟩ := exists_oriented_disc_centered_mem (o := o) hU hx
  let ⟨β, hβ, hcover, hsmall⟩ := exists_ballChart_cover_compact f hpos
    (isCompact_singleton (x := x))
    (singleton_subset_iff.mpr ⟨0, hcenter⟩)
  ⟨β, hβ, hcover (mem_singleton x), hsmall.trans hinside⟩

/-- F l.585–601. On the standard sphere a compact physical reading window fits
strictly inside an oriented ball exactly when it misses a point. -/
theorem exists_readingBall_sphere_iff
    (o : TauCeti.Manifold.Orientation (𝓡 4) S4 (Fin 4)) {K : Set S4} (hK : IsCompact K) :
    (∃ β : E4 → S4, IsBallChart o β ∧ K ⊆ readingInterior β) ↔ ∃ p, p ∉ K :=
  ⟨fun ⟨β, hβ, hsub⟩ =>
    let ⟨p, hp⟩ := (ne_univ_iff_exists_notMem _).mp hβ.image_closedBall_ne_univ
    ⟨p, fun h => hp ((image_mono ball_subset_closedBall) (hsub h))⟩,
   fun ⟨p, hp⟩ =>
    let ⟨β, hβ, hsub⟩ := exists_isBallChart_sphere o hK hp
    ⟨β, hβ, hsub.trans (image_mono (ball_subset_ball (by norm_num)))⟩⟩

/-- F l.589–598. Two legal chart interiors can cover the standard four-sphere.
Even their closed unit balls then have no common oriented enlargement. -/
theorem exists_readingBalls_without_common_enlargement
    (o : TauCeti.Manifold.Orientation (𝓡 4) S4 (Fin 4)) :
    ∃ β γ : E4 → S4, IsBallChart o β ∧ IsBallChart o γ ∧
      readingInterior β ∪ readingInterior γ = univ ∧
      ¬ ∃ δ, IsBallChart o δ ∧ ReadingBallInside β δ ∧ ReadingBallInside γ δ :=
  let p : S4 := Classical.choice standardS4.connected.toNonempty
  let ⟨U, _, hU, hV, hp, hn, hdis⟩ := t2_separation (ne_neg_of_mem_unit_sphere ℝ p)
  let ⟨β, hβ, hleft⟩ := (exists_readingBall_sphere_iff o hU.isClosed_compl.isCompact).mpr
    ⟨p, fun h => h hp⟩
  let ⟨γ, hγ, hright⟩ := (exists_readingBall_sphere_iff o hV.isClosed_compl.isCompact).mpr
    ⟨-p, fun h => h hn⟩
  have cover (x : S4) : x ∈ readingInterior β ∪ readingInterior γ :=
    (Classical.em (x ∈ U)).elim
      (fun hx => Or.inr (hright (fun hv => Set.disjoint_left.mp hdis hx hv)))
      (fun hx => Or.inl (hleft hx))
  ⟨β, γ, hβ, hγ, eq_univ_of_forall cover, fun ⟨_, hδ, hl, hr⟩ =>
    hδ.image_closedBall_ne_univ (eq_univ_of_forall fun x =>
      image_mono ball_subset_closedBall ((cover x).elim
        (fun hx => hl (image_mono ball_subset_closedBall hx))
        (fun hx => hr (image_mono ball_subset_closedBall hx))))⟩

private theorem readingInterior_nonempty {Y : Type*} (β : E4 → Y) :
    (readingInterior β).Nonempty :=
  ⟨β 0, 0, mem_ball_self zero_lt_one, rfl⟩

/-- F l.585–601. The oriented chart domains themselves are connected by finite
zigzags of padded restrictions, including for domains without any common
enlargement. This theorem concerns the balls, before reading a filling. -/
theorem readingBalls_connected_by_restriction
    (β γ : {f : E4 → X // IsBallChart o f}) :
    EqvGen (fun a b : {f : E4 → X // IsBallChart o f} =>
      ReadingBallInside a.val b.val) β γ :=
  let I := {f : E4 → X // IsBallChart o f}
  let U := fun b : I => readingInterior b.val
  have cover : (⋃ b, U b) = univ := eq_univ_of_forall fun x =>
    let ⟨f, hf, hx, _⟩ := exists_readingBall_within o isOpen_univ (mem_univ x)
    mem_iUnion_of_mem (⟨f, hf⟩ : I) hx
  have chain := (cover ▸ isPreconnected_univ : IsPreconnected (⋃ b, U b)).transGen_of_iUnion
    (fun b => isOpen_readingInterior b.property) β γ
    (readingInterior_nonempty _) (readingInterior_nonempty _)
  have edge (a b : I) (h : (U a ∩ U b).Nonempty) :
      EqvGen (fun c d : I => ReadingBallInside c.val d.val) a b :=
    let ⟨_, hx⟩ := h
    let ⟨f, hf, _, hsub⟩ := exists_readingBall_within o
      ((isOpen_readingInterior a.property).inter (isOpen_readingInterior b.property)) hx
    let inside := (image_subset_range f (closedBall (0 : E4) 1)).trans hsub
    .trans _ (⟨f, hf⟩ : I) _ (.symm _ _ (.rel _ _ (inside.trans inter_subset_left)))
      (.rel _ _ (inside.trans inter_subset_right))
  Relation.transGen_minimal edge β γ chain

end ExoticS4.Movie
