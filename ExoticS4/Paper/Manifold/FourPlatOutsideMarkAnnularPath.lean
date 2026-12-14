import ExoticS4.Paper.Manifold.FourPlatOutsideMarkPath
import ExoticS4.Paper.Manifold.FourPlatCrossingAnnularBasePreimage

/-!
# The outside marking joined to the outer annular endpoint of each round half

In each round half `b`, the image of the outside marking `crossingMark false` under the zero-slice
transport is joined to the outer endpoint `roundOuterBase` of the radial access at the cutoff
height (X, lines 947–955 and 1034–1039). The path is the image under `zeroToRoundHalf b` of a path
in the common zero plane which stays in the open upper half-plane and strictly outside the crossing
circle `‖w + 1‖ = 1`. The zero-plane path ends at `annularBaseZero b`, the unique preimage of
`roundOuterBase`.
-/

open TauCeti

noncomputable section

namespace ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap

/-- Projecting the height-zero overlap point over `annularBaseZero b` to the zero plane returns
`annularBaseZero b` (X, lines 947–955 and 1034–1039). -/
theorem overlapProjectionZero_zeroOutsidePoint_annularBaseZero (b : Bool) :
    overlapProjectionZero (zeroOutsidePoint (annularBaseZero b).val
      (annularBaseZero_upper_outside b).1 (annularBaseZero_upper_outside b).2) =
      annularBaseZero b :=
  Subtype.ext (overlapProjectionZero_zeroOutsidePoint _ _ _)

/-- From the projected original outside marking to the zero-plane preimage of the outer
annular endpoint, through the upper exterior (X, lines 947–955 and 1034–1039). -/
theorem exists_outsideMarkAnnularZeroPath (b : Bool) :
    ∃ p : Path (overlapProjectionZero outsideCrossingMark) (annularBaseZero b),
      ∀ t, 0 < (p t).val.im ∧ 1 < ‖(p t).val + 1‖ := by
  obtain ⟨p, hp⟩ := exists_zeroOutsideMarkPath (annularBaseZero_upper_outside b).1
    (annularBaseZero_upper_outside b).2
  exact ⟨p.cast rfl (overlapProjectionZero_zeroOutsidePoint_annularBaseZero b).symm, hp⟩

/-- The selected upper exterior path in the common zero plane
(X, lines 947–955 and 1034–1039). -/
def outsideMarkAnnularZeroPath (b : Bool) :
    Path (overlapProjectionZero outsideCrossingMark) (annularBaseZero b) :=
  Classical.choose (exists_outsideMarkAnnularZeroPath b)

/-- The selected zero-plane access has positive imaginary coordinate (X, lines 947–955). -/
theorem outsideMarkAnnularZeroPath_im_pos (b : Bool) (t : unitInterval) :
    0 < (outsideMarkAnnularZeroPath b t).val.im :=
  (Classical.choose_spec (exists_outsideMarkAnnularZeroPath b) t).1

/-- The selected zero-plane access stays outside the crossing disk (X, lines 947–955). -/
theorem outsideMarkAnnularZeroPath_outside (b : Bool) (t : unitInterval) :
    1 < ‖(outsideMarkAnnularZeroPath b t).val + 1‖ :=
  (Classical.choose_spec (exists_outsideMarkAnnularZeroPath b) t).2

/-- The selected path from the cutoff image of the original outside marking to the outer
annular endpoint in the round half (X, lines 947–955 and 1034–1039). -/
def outsideMarkAnnularRoundPath (b : Bool) :
    Path (zeroToRoundHalf b (overlapProjectionZero outsideCrossingMark))
      (roundOuterBase b (cutoffHeight b) (cutoffHeight_le b)).val :=
  ((outsideMarkAnnularZeroPath b).map (zeroToRoundHalf b).continuous).cast rfl
    (zeroToRoundHalf_annularBaseZero b).symm

/-- In the round half, the outside marking joins the outer radial endpoint through images of points
in the open upper half-plane outside the crossing disk (X, lines 947–955 and 1034–1039). -/
theorem exists_roundHalfOutsideMarkPath_roundOuterBase (b : Bool) :
    ∃ q : Path (zeroToRoundHalf b (overlapProjectionZero outsideCrossingMark))
        (roundOuterBase b (cutoffHeight b) (cutoffHeight_le b)).val,
      ∀ t, ∃ z : ZeroSlice, q t = zeroToRoundHalf b z ∧ 0 < z.val.im ∧ 1 < ‖z.val + 1‖ :=
  ⟨outsideMarkAnnularRoundPath b, fun t ↦ ⟨outsideMarkAnnularZeroPath b t, rfl,
    outsideMarkAnnularZeroPath_im_pos b t, outsideMarkAnnularZeroPath_outside b t⟩⟩

end ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap
