import ExoticS4.Lib.HomotopySphere.VanKampen.ClosedHandles

/-!
# Reference paths for a closed handle decomposition

The comparison needed for face-zero basing at X 1493–1496 is a statement
in the fundamental groupoid. Central tails may be chosen independently at
two endpoints; returning along a central reference path gives the specified
disk-dual stable letter. This does not realize a triangulated sphere.
-/

open Set Topology
open scoped unitInterval ContinuousMap OAI.AlgebraicTopology.VanKampen

noncomputable section
namespace OAI.AlgebraicTopology.VanKampen.ClosedHandles

variable {ι D X : Type*} [TopologicalSpace D] [TopologicalSpace X]
  (A : ClosedHandles ι D X) [Finite ι] [CompactSpace D] [T2Space X]
  [ContractibleSpace D] [ContractibleSpace A.core] (x₀ : A.core) (d : D)

/-- The endpoint of a crossing, viewed in the central region
(X 1493–1496). -/
def crossingEnd (i : ι) (b : Bool) : (A.starCover x₀ d).U :=
  Set.inclusion (A.overlap_subset_center i b) (A.overlapPoint d i b)

/-- A crossing with arbitrary central tails from two endpoints
(X 1493–1496). The path in the handle is specified independently. -/
def crossingWithTails (y : (A.starCover x₀ d).U) (i : ι)
    (a : Arrow (A.starCover x₀ d).center (A.crossingEnd x₀ d i false))
    (b : Arrow y (A.crossingEnd x₀ d i true))
    (c : Arrow
      (Set.inclusion (A.overlap_subset_side i false) (A.overlapPoint d i false))
      (Set.inclusion (A.overlap_subset_side i true) (A.overlapPoint d i true))) :
    Arrow x₀.val y.val :=
  a.map (into (A.starCover x₀ d).U) ▷ c.map (into ((A.starCover x₀ d).V i)) ▷
    (b.map (into (A.starCover x₀ d).U)).symm

set_option backward.isDefEq.respectTransparency false in
/-- Returning along any central reference path gives the same disk-dual
stable letter, independently of both tails and the chosen handle path
(X 1493–1496). -/
theorem crossingWithTails_reference (y : (A.starCover x₀ d).U) (i : ι)
    (a : Arrow (A.starCover x₀ d).center (A.crossingEnd x₀ d i false))
    (b : Arrow y (A.crossingEnd x₀ d i true))
    (c : Arrow
      (Set.inclusion (A.overlap_subset_side i false) (A.overlapPoint d i false))
      (Set.inclusion (A.overlap_subset_side i true) (A.overlapPoint d i true)))
    (r : Arrow (A.starCover x₀ d).center y) :
    toLoop (A.crossingWithTails x₀ d y i a b c ▷
      (r.map (into (A.starCover x₀ d).U)).symm) =
        (A.starCover x₀ d).stableLetter i false := by
  let : ContractibleSpace (A.starCover x₀ d).U := A.contractible_center
  let : ContractibleSpace (A.side i) := A.contractible_intervalImage i le_rfl le_rfl zero_lt_one
  have ha : a = (A.starCover x₀ d).leftPath i false := Subsingleton.elim _ _
  have hb : b = r.symm ▷ (A.starCover x₀ d).leftPath i true := Subsingleton.elim _ _
  have hc : c = Path.Homotopic.Quotient.mk (A.crossingPath d i) := Subsingleton.elim _ _
  simpa [crossingWithTails, ha, hb, hc, Path.Homotopic.Quotient.trans_assoc] using
    (A.stableLetter_eq_crossing x₀ d i).symm

end OAI.AlgebraicTopology.VanKampen.ClosedHandles

namespace OAI.AlgebraicTopology.VanKampen

/-- The loop formed from two paths with common endpoints is the ordered
product of their classes relative to any reference path (X 1493–1496). -/
theorem referencePath_difference {X : Type*} [TopologicalSpace X] {x y : X}
    (p q r : Arrow x y) :
    toLoop (p ▷ q.symm) = toLoop (p ▷ r.symm) * (toLoop (q ▷ r.symm))⁻¹ := by
  apply toPathClass_injective
  simp [Path.Homotopic.Quotient.trans_assoc]

end OAI.AlgebraicTopology.VanKampen
