/- Isolating neighborhoods of actual crossing branches (F l.582–586). -/
module

public import ExoticS4.Lib.Movie.SmoothCrossingSigns

/-!
# Isolating the physical crossing branches

Compactness of the whole source excludes all other strands from sufficiently
small neighborhoods of a crossing. The source neighborhoods are disjoint and
the projection is injective on each. Self-crossings retain two distinct source
neighborhoods on the same component circle.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.SmoothSphericalCrossings

open Set Function Filter TauCeti SmoothLinkProjectionGenericity
open scoped ContDiff Manifold Topology

/-- The planar projection is continuous on the whole disjoint union of the
original component circles (F l.582–586). -/
theorem continuous_projectedPoint (L : FramedLink) (p : LinkPole L) :
    Continuous (projectedPoint L p) :=
  continuous_sigma fun i => (contMDiff_projectedPoint L p i).continuous

/-- The actual immersed projection is locally injective on its source,
including at either preimage of a self-crossing (F l.582–586). -/
theorem isLocallyInjective_projectedPoint (L : FramedLink) (p : LinkPole L) :
    IsLocallyInjective (projectedPoint L p) :=
  isLocallyInjective_circleFamily (fun i z => projectedPoint L p ⟨i, z⟩)
    (contMDiff_projectedPoint L p) (fun i t =>
      (deriv_comp_circleExp_ne_zero_and_range_mfderiv
        (((regular L p).1 i).mfderiv_injective (by simp) _)).1)

/-- Any two prescribed open neighborhoods of the crossing sheets contain
all source points above a sufficiently small planar crossing ball
(F l.582–586). -/
theorem exists_ball_preimage_subset {L : FramedLink} {p : LinkPole L}
    (c : Crossing L p) {U V : Set (Parameter L)} (hU : IsOpen U) (hV : IsOpen V)
    (ho : overSheet c ∈ U) (hu : underSheet c ∈ V) :
    ∃ r : ℝ, 0 < r ∧
      (projectedPoint L p) ⁻¹' Metric.ball (projectedPoint L p (overSheet c)) r ⊆ U ∪ V := by
  have he := (continuous_projectedPoint L p).isClosedMap.eventually_nhds_fiber
    (p := fun x => x ∈ U ∪ V) (projectedPoint L p (overSheet c))
  have hnear := he fun x hx => (hU.union hV).mem_nhds
    ((no_third_sheet L p (over_ne_under c) (projected_over_eq_under c).symm hx).elim
      (fun h => h ▸ Or.inl ho) (fun h => h ▸ Or.inr hu))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hnear
  exact ⟨r, hr, fun x hx => hball hx x rfl⟩

/-- Each physical crossing has two disjoint open source neighborhoods on
which the actual projection is injective, and a positive planar ball whose
entire link preimage is covered by them (F l.582–586). -/
theorem exists_isolated_crossing_branches {L : FramedLink} {p : LinkPole L}
    (c : Crossing L p) :
    ∃ (U V : Set (Parameter L)) (r : ℝ),
      IsOpen U ∧ IsOpen V ∧ overSheet c ∈ U ∧ underSheet c ∈ V ∧
      Disjoint U V ∧ InjOn (projectedPoint L p) U ∧ InjOn (projectedPoint L p) V ∧
      0 < r ∧
      (projectedPoint L p) ⁻¹' Metric.ball (projectedPoint L p (overSheet c)) r ⊆ U ∪ V := by
  obtain ⟨U, V, hU, hV, ho, hu, hd⟩ := t2_separation (over_ne_under c)
  obtain ⟨A, hA, hoa, hia⟩ := isLocallyInjective_projectedPoint L p (overSheet c)
  obtain ⟨B, hB, hub, hib⟩ := isLocallyInjective_projectedPoint L p (underSheet c)
  obtain ⟨r, hr, hc⟩ := exists_ball_preimage_subset c (hU.inter hA) (hV.inter hB)
    ⟨ho, hoa⟩ ⟨hu, hub⟩
  exact ⟨U ∩ A, V ∩ B, r, hU.inter hA, hV.inter hB, ⟨ho, hoa⟩, ⟨hu, hub⟩,
    hd.mono inter_subset_left inter_subset_left, hia.mono inter_subset_right,
    hib.mono inter_subset_right, hr, hc⟩

/-- All physical crossing centers admit pairwise disjoint open planar
neighborhoods; finiteness and uniqueness are proved for this same projection
(F l.582–586). -/
theorem exists_disjoint_crossing_neighborhoods (L : FramedLink) (p : LinkPole L) :
    ∃ W : Crossing L p → Set (ℝ × ℝ),
      (∀ c, projectedPoint L p (overSheet c) ∈ W c ∧ IsOpen (W c)) ∧
      Pairwise (fun c d => Disjoint (W c) (W d)) := by
  obtain ⟨W, hW, hd⟩ :=
    (Set.finite_range (fun c : Crossing L p => projectedPoint L p (overSheet c))).t2_separation
  exact ⟨fun c => W (projectedPoint L p (overSheet c)), fun c => hW _,
    fun c d hcd => hd (mem_range_self c) (mem_range_self d)
      (fun h => hcd (crossing_projection_injective L p h))⟩

/-- Choose pairwise disjoint closed crossing neighborhoods, each covered in the
entire original source by two disjoint open sets on which projection is
injective. No auxiliary crossing or source-separation hypothesis is used
(F l.582–586). -/
theorem exists_disjoint_closed_crossing_neighborhoods (L : FramedLink) (p : LinkPole L) :
    ∃ r : Crossing L p → ℝ,
      (∀ c, 0 < r c ∧ ∃ U V : Set (Parameter L),
        IsOpen U ∧ IsOpen V ∧ overSheet c ∈ U ∧ underSheet c ∈ V ∧
        Disjoint U V ∧ InjOn (projectedPoint L p) U ∧ InjOn (projectedPoint L p) V ∧
        (projectedPoint L p) ⁻¹'
          Metric.closedBall (projectedPoint L p (overSheet c)) (r c) ⊆ U ∪ V) ∧
      Pairwise (fun c d => Disjoint
        (Metric.closedBall (projectedPoint L p (overSheet c)) (r c))
        (Metric.closedBall (projectedPoint L p (overSheet d)) (r d))) := by
  obtain ⟨W, hW, hdisj⟩ := exists_disjoint_crossing_neighborhoods L p
  choose U V a hU hV ho hu hd hiU hiV ha hcover using
    (fun c : Crossing L p => exists_isolated_crossing_branches c)
  choose b hb hsub using (fun c : Crossing L p =>
    Metric.mem_nhds_iff.mp ((hW c).2.mem_nhds (hW c).1))
  have hlt (c : Crossing L p) : min (a c) (b c) / 2 < min (a c) (b c) :=
    half_lt_self (lt_min (ha c) (hb c))
  exact ⟨fun c => min (a c) (b c) / 2, fun c =>
    ⟨half_pos (lt_min (ha c) (hb c)), U c, V c, hU c, hV c, ho c, hu c, hd c,
      hiU c, hiV c, fun x hx => hcover c
        (Metric.closedBall_subset_ball ((hlt c).trans_le (min_le_left _ _)) hx)⟩,
    fun c d hcd => (hdisj hcd).mono
      ((Metric.closedBall_subset_ball ((hlt c).trans_le (min_le_right _ _))).trans (hsub c))
      ((Metric.closedBall_subset_ball ((hlt d).trans_le (min_le_right _ _))).trans (hsub d))⟩

/-- Away from the actual crossing neighborhoods the whole projected link is
injective, so complementary strands have no additional intersections
(F l.582–586). -/
theorem injOn_outside_crossing_neighborhoods (L : FramedLink) (p : LinkPole L)
    (r : Crossing L p → ℝ) (hr : ∀ c, 0 < r c) :
    InjOn (projectedPoint L p) {x | ∀ c : Crossing L p,
      projectedPoint L p x ∉
        Metric.closedBall (projectedPoint L p (overSheet c)) (r c)} := by
  intro x hx y _hy hxy
  by_contra hne
  obtain ⟨c, hc⟩ := exists_crossing L p hne hxy
  have heq : projectedPoint L p x = projectedPoint L p (overSheet c) :=
    hc.elim (fun h => congrArg (projectedPoint L p) h.1.symm)
      (fun h => hxy.trans (congrArg (projectedPoint L p) h.1.symm))
  exact hx c (heq.symm ▸ Metric.mem_closedBall_self (le_of_lt (hr c)))

end ExoticS4.Movie.SmoothSphericalCrossings
