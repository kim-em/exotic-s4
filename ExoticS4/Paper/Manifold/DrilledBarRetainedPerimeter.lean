import ExoticS4.Paper.Manifold.DrilledBarExternalStrip
import ExoticS4.Paper.DetectionComparison

/-! # The bar 03 perimeter in the retained positive-longitude convention
(X l.873–884, 1117–1122, 1195–1204). -/

open scoped commutatorElement
namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.DrilledTube

variable (p : ℕ) (hp : Odd p)

/-- Reverse the physical perimeter and precede its access by the preferred
longitude. This chooses the positive-longitude representative of X l.878–883. -/
noncomputable def positivePerimeter : Path (endBase p hp 0) (endBase p hp 0) :=
  let tail := (peripheralLoop p hp (closingLoop longitudeWinding)).trans (externalPerimeterTail p hp)
  (tail.trans (externalPerimeter p hp longitudeWinding 1).symm).trans tail.symm

/-- The corrected access and orientation give the positive commutator as a
based equality, before applying any representation (X l.878–883). -/
theorem positivePerimeter_class :
    pathClass (positivePerimeter p hp) =
      ⁅endWord p hp 0 innerMeridianOne, pathClass (peripheralLoop p hp (closingLoop longitudeWinding))⁆ := by
  rw [positivePerimeter, ← PathGroup.conjPath_pathClass, PathGroup.conjPath_trans,
    pathClass_symm, map_inv, externalPerimeter_commutator, PathGroup.conjPath_loop_apply]
  simp [commutatorElement_def, mul_assoc]

variable {p p₂ : ℕ} {hp : Odd p} (S : KnotBarSphere p p₂)

/-- After calibrating only the self meridian and the preferred longitude of
a placement, the displayed physical path is based-homotopic to the marked
external cuff of this very bar. The marked group comparison fixes its
positive longitude convention (X l.876–884, 1117–1122). -/
theorem retained_perimeter_homotopic (M : SphereGroupMarking S)
    (f : C(physicalExterior p hp, (S.placedBar 0).marked.space.carrier))
    (tail : Path (S.placedBar 0).marked.space.basepoint (f (endBase p hp 0)))
    (ha : placedReading S f tail (endWord p hp 0 innerMeridianOne) = S.bars.selfA 0)
    (hl : placedReading S f tail (pathClass (peripheralLoop p hp (closingLoop longitudeWinding))) =
      S.bars.long 0) :
    ((S.placedBar 0).marked.space.basedCuff 2).Homotopic
      ((tail.trans ((positivePerimeter p hp).map f.continuous)).trans tail.symm) := by
  let B := (S.placedBar 0).marked
  have he : S.bars.ext 0 = ⁅S.bars.selfA 0, S.bars.long 0⁆ :=
    calc
      _ = M.bars.group 0 ((satelliteBarGroups p p₂ M.odd₁ M.odd₂).ext 0) := (M.bars.external_eq 0).symm
      _ = _ := by
        change M.bars.group 0 ⁅(satelliteBarGroups p p₂ M.odd₁ M.odd₂).selfA 0,
          (satelliteBarGroups p p₂ M.odd₁ M.odd₂).long 0⁆ = _
        rw [map_commutatorElement, M.bars.selfA_eq, M.bars.longitude_eq]
  apply pathClass_eq_iff.mp
  apply B.groupEquiv.injective
  rw [← PathGroup.conjPath_pathClass, ← PathGroup.map_pathClass]
  change B.groupEquiv (B.space.cuffClass 2) = placedReading S f tail (pathClass (positivePerimeter p hp))
  rw [B.external_eq, positivePerimeter_class, map_commutatorElement, ha, hl, he]

end ExoticS4.KnotBar.Satellite.MarkedSatellite.DrilledTube
