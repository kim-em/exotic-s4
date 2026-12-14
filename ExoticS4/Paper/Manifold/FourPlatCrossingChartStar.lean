import ExoticS4.Paper.Manifold.FourPlatCrossingArcs
import ExoticS4.Paper.Manifold.FourPlatCrossingOverlapGroups
import ExoticS4.Paper.Manifold.FourPlatCrossingSideGroups

/-!
# The marked two-open cover of the plotted link complement

The two components of the intersection give precisely one stable letter
relative to the outside component. The given semicircles specify the
stable letter up to the stated change of basepoint (X l.947–955 and 1034–1039).
-/

open Set Metric
open OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen unitInterval

noncomputable section

namespace ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap

private abbrev overlapDomain (inside : Bool) : Set ℂ :=
  if inside then ball (-1 : ℂ) 1 else (closedBall (-1 : ℂ) 1)ᶜ

private abbrev overlapComponent (inside : Bool) : Set ChartLinkComplement :=
  {x | x ∈ crossingOverlap ∧ x.val.1 ∈ overlapDomain inside}

private def overlapMark : (inside : Bool) → overlapComponent inside
  | false => outsideMark
  | true => insideMark

private theorem overlapComponent_left (inside : Bool) : overlapComponent inside ⊆ crossingUpper :=
  fun _ hx => Or.inr hx.1

private theorem overlapComponent_right (inside : Bool) : overlapComponent inside ⊆ crossingLower :=
  fun _ hx => Or.inr hx.1

private theorem overlapComponent_open (inside : Bool) : IsOpen (overlapComponent inside) := by
  have ho : IsOpen crossingOverlap :=
    crossing_inter ▸ isOpen_crossingUpper.inter isOpen_crossingLower
  have hd : IsOpen (overlapDomain inside) := by
    cases inside
    · exact isClosed_closedBall.isOpen_compl
    · exact isOpen_ball
  exact ho.inter (hd.preimage (continuous_fst.comp continuous_subtypeVal))

private theorem overlapComponent_connected (inside : Bool) :
    PathConnectedSpace (overlapComponent inside) := by
  cases inside
  · exact outside_overlap_pathConnected
  · exact inside_overlap_pathConnected

private theorem coverSide_connected (b : Bool) : PathConnectedSpace (coverSide b) := by
  let := (roundStar b).connected
  let e := (heightHalfRound b).symm
  let : PathConnectedSpace (heightHalf b) := e.surjective.pathConnectedSpace e.continuous
  exact (heightHalfEquiv b).pathConnectedSpace

private theorem overlapComponents_disjoint :
    Disjoint (overlapComponent true) (overlapComponent false) := by
  refine Set.disjoint_left.mpr fun x hi ho => ?_
  exact ho.2 (ball_subset_closedBall hi.2)

private def upperMark (j : Bool) : crossingUpper :=
  Set.inclusion (overlapComponent_left j) (overlapMark j)

private def lowerMark (j : Bool) : crossingLower :=
  Set.inclusion (overlapComponent_right j) (overlapMark j)

private def upperMarkedPath : (j : Bool) → Path (upperMark false) (upperMark j)
  | false => Path.refl _
  | true => restrictPath crossingUpperArc.symm crossingUpper
      (fun t => crossingUpperArc_mem (unitInterval.symm t))

private def lowerMarkedPath : (j : Bool) → Path (lowerMark false) (lowerMark j)
  | false => Path.refl _
  | true => restrictPath crossingLowerArc crossingLower crossingLowerArc_mem

/-- The original two-open crossing cover with its two actual overlap markings.
The preferred component lies outside the crossing disk (X l.947–955). -/
def crossingChartStar : StarCover Unit Bool ChartLinkComplement where
  U := crossingUpper
  V _ := crossingLower
  E _ := overlapComponent
  center := upperMark false
  sideBasepoint _ := lowerMark false
  overlapBasepoint _ := overlapMark
  overlap_subset_left _ := overlapComponent_left
  overlap_subset_right _ := overlapComponent_right
  common := fun {x _} hx hy => by
    have ho : x ∈ crossingOverlap := crossing_inter ▸ ⟨hx, hy⟩
    have hn : ‖x.val.1 + 1‖ ≠ 1 := ho.2
    rcases lt_or_gt_of_ne hn with hl | hr
    · exact ⟨true, ho, by
        change x.val.1 ∈ ball (-1 : ℂ) 1
        rwa [mem_ball, dist_eq_norm, sub_neg_eq_add]⟩
    · exact ⟨false, ho, by
        change x.val.1 ∈ (closedBall (-1 : ℂ) 1)ᶜ
        rw [mem_compl_iff, mem_closedBall, dist_eq_norm, sub_neg_eq_add]
        exact not_le.mpr hr⟩
  cover x := by
    have h : x ∈ crossingUpper ∪ crossingLower := crossing_cover.symm ▸ mem_univ x
    exact h.imp_right fun hx => ⟨(), hx⟩
  disjoint_sides := fun _ _ h => (h (Subsingleton.elim _ _)).elim
  disjoint_overlaps _ i j h := by
    cases i <;> cases j
    · exact (h rfl).elim
    · exact overlapComponents_disjoint.symm
    · exact overlapComponents_disjoint
    · exact (h rfl).elim
  openU := isOpen_crossingUpper
  openV _ := isOpen_crossingLower
  openE _ := overlapComponent_open
  connU := coverSide_connected true
  connV _ := coverSide_connected false
  connE _ := overlapComponent_connected
  preferred := false
  leftPath _ j := Path.Homotopic.Quotient.mk (upperMarkedPath j)
  rightPath _ j := Path.Homotopic.Quotient.mk (lowerMarkedPath j)

/-- The stable letter traverses the actual normal meridian with inverse orientation,
based at the outside point of the crossing disk (X l.947–955 and 1034–1039). -/
theorem crossingChartStar_stableLetter :
    toPathClass (crossingChartStar.stableLetter () true) =
      Path.Homotopic.Quotient.mk (crossingLowerArc.trans crossingUpperArc).symm := by
  change (Path.Homotopic.Quotient.mk crossingUpperArc.symm ▷
      (Path.Homotopic.Quotient.mk crossingLowerArc).symm) ▷
        (Path.Homotopic.Quotient.refl (crossingMark false) ▷
          (Path.Homotopic.Quotient.refl (crossingMark false)).symm).symm = _
  simp only [rev_refl, Path.Homotopic.Quotient.trans_refl,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm, rev_trans]

end ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap
