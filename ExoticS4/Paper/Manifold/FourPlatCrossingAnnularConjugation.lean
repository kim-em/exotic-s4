import ExoticS4.Paper.Manifold.FourPlatCrossingAnnularTurnWord

/-!
# Change of basing along the actual untwisted annular access

The untwisted radial access differs from the original one by two negative
circuits of the actual inner edge. The exact word of that edge turns the
change of access into conjugation in the upper group and gives equality in
the lower group.
-/

open TauCeti Set Topology Complex
open OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen unitInterval

noncomputable section

namespace ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap

private abbrev roundOuter (b : Bool) (h : Height) (hh : cutoff ≤ directed b h.val) :=
  roundSliceLevel b h hh (sliceAnnularPoint h (0,1))

private abbrev roundInner (b : Bool) (h : Height) (hh : cutoff ≤ directed b h.val) :=
  roundSliceLevel b h hh (sliceAnnularPoint h (1,1))

/-- The original radial access in the round half. -/
def roundRadialIncoming (b : Bool) (h : Height) (hh : cutoff ≤ directed b h.val) :
    Path (roundOuter b h hh) (roundInner b h hh) :=
  (sliceAnnularIncoming h).map (roundSliceLevel b h hh).continuous

/-- The actual untwisted image of the radial access, between the same endpoints. -/
def roundRadialOutgoing (b : Bool) (h : Height) (hh : cutoff ≤ directed b h.val) :
    Path (roundOuter b h hh) (roundInner b h hh) :=
  (sliceAnnularOutgoing h).map (roundSliceLevel b h hh).continuous

private theorem roundIncoming_mem (b : Bool) (h : Height) (hh : cutoff ≤ directed b h.val)
    (t : I) : roundRadialIncoming b h hh t ∈ roundCover b true := by
  have hw : (roundRadialIncoming b h hh t).val.1 = Real.sqrt (sliceAnnulusRadiusSq h t) := by
    change (sliceAnnularIncoming h t).val.im = _
    rw [sliceAnnularIncoming_coordinates]
    simp
  change 0 < (roundRadialIncoming b h hh t).val.1 + roundGap (roundRadialIncoming b h hh t).val.2
  rw [hw]
  exact add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (sliceAnnulusRadiusSq_pos h t)) (abs_nonneg _)

/-- The outside endpoint of the access, as a point of the positive transverse piece. -/
def roundOuterBase (b : Bool) (h : Height) (hh : cutoff ≤ directed b h.val) :
    roundCover b true :=
  ⟨roundOuter b h hh,by
    rw [← (roundRadialIncoming b h hh).source]
    exact roundIncoming_mem b h hh 0⟩

private def incomingAbove (b : Bool) (h : Height) (hh : cutoff ≤ directed b h.val) :
    Path (roundOuterBase b h hh) (roundAnnularBase b h hh) :=
  restrictPath (roundRadialIncoming b h hh) (roundCover b true) (roundIncoming_mem b h hh)

private theorem roundRadialOutgoing_class (b : Bool) (h : Height)
    (hh : cutoff ≤ directed b h.val) :
    Path.Homotopic.Quotient.mk (roundRadialOutgoing b h hh) =
      Path.Homotopic.Quotient.mk (roundRadialIncoming b h hh) ▷
        (Path.Homotopic.Quotient.mk (roundAnnularCircle b h hh)).symm ▷
        (Path.Homotopic.Quotient.mk (roundAnnularCircle b h hh)).symm := by
  have hmap := (sliceAnnularOutgoing_homotopic h).map (roundSliceLevel b h hh)
  simp only [Path.map_trans,← Path.map_symm] at hmap
  simpa only [roundRadialOutgoing,roundRadialIncoming,roundAnnularCircle,
    Path.Homotopic.Quotient.mk_symm,Path.Homotopic.Quotient.mk_trans] using
    (Path.Homotopic.Quotient.eq.mpr hmap).symm

/-- Base a loop through the original or the physically untwisted radial access. -/
def roundBasedViaRadial (b twisted : Bool) (h : Height) (hh : cutoff ≤ directed b h.val)
    (l : Arrow (roundStar b).center (roundOuterBase b h hh))
    (z : Arrow (roundInner b h hh) (roundInner b h hh)) :
    Loops (roundHalf b) (roundHalfMark b 2) :=
  let α := l.map (into (roundCover b true)) ▷
    Path.Homotopic.Quotient.mk (if twisted then roundRadialOutgoing b h hh
      else roundRadialIncoming b h hh)
  toLoop (α ▷ z ▷ α.symm)

private theorem radial_rebase_algebra {X : Type} [TopologicalSpace X] {a c : X}
    (p : Arrow a c) (u z : Arrow c c) :
    toLoop ((p ▷ u.symm ▷ u.symm) ▷ z ▷ (p ▷ u.symm ▷ u.symm).symm) =
      (toLoop (p ▷ u ▷ p.symm))⁻¹ * (toLoop (p ▷ u ▷ p.symm))⁻¹ *
        toLoop (p ▷ z ▷ p.symm) * toLoop (p ▷ u ▷ p.symm) * toLoop (p ▷ u ▷ p.symm) := by
  apply toPathClass_injective
  simp [Path.Homotopic.Quotient.trans_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The upper group conjugates by two negative inner turns. The lower group leaves the based loop
unchanged because the inner turn dies there. -/
theorem roundBasedViaRadial_change (b : Bool) (h : Height) (hh : cutoff ≤ directed b h.val)
    (l : Arrow (roundStar b).center (roundOuterBase b h hh))
    (z : Arrow (roundInner b h hh) (roundInner b h hh)) :
    roundBasedViaRadial b true h hh l z =
      if b then
        let u : Loops (roundHalf b) (roundHalfMark b 2) :=
          (roundStar b).stableLetter () 0 * ((roundStar b).stableLetter () 1)⁻¹
        u⁻¹ * u⁻¹ * roundBasedViaRadial b false h hh l z * u * u
      else roundBasedViaRadial b false h hh l z := by
  let p : Arrow (roundHalfMark b 2) (roundInner b h hh) :=
    l.map (into (roundCover b true)) ▷ Path.Homotopic.Quotient.mk
    (roundRadialIncoming b h hh)
  let u := Path.Homotopic.Quotient.mk (roundAnnularCircle b h hh)
  let w : Loops (roundHalf b) (roundHalfMark b 2) := toLoop (p ▷ u ▷ p.symm)
  have he : l.map (into (roundCover b true)) ▷
      Path.Homotopic.Quotient.mk (roundRadialOutgoing b h hh) = p ▷ u.symm ▷ u.symm := by
    rw [roundRadialOutgoing_class,Path.Homotopic.Quotient.trans_assoc]
  have hp : (Path.Homotopic.Quotient.mk (incomingAbove b h hh)).map (into (roundCover b true)) =
      Path.Homotopic.Quotient.mk (roundRadialIncoming b h hh) := by
    rw [← Path.Homotopic.Quotient.mk_map]
    rfl
  have hw : w = roundAnnularTurn b h hh (l ▷ Path.Homotopic.Quotient.mk
      (incomingAbove b h hh)) := by
    unfold w roundAnnularTurn
    rw [map_trans,hp]
  have hword := (hw.trans (roundAnnularTurn_words b h hh _))
  have hchange : roundBasedViaRadial b true h hh l z =
      w⁻¹ * w⁻¹ * roundBasedViaRadial b false h hh l z * w * w := by
    change toLoop ((l.map (into (roundCover b true)) ▷
      Path.Homotopic.Quotient.mk (roundRadialOutgoing b h hh)) ▷ z ▷
      (l.map (into (roundCover b true)) ▷ Path.Homotopic.Quotient.mk
        (roundRadialOutgoing b h hh)).symm) = _
    rw [he]
    exact radial_rebase_algebra p u z
  rw [hchange,hword]
  cases b <;> simp

end ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap
