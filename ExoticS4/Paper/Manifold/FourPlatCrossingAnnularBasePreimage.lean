import ExoticS4.Paper.Manifold.FourPlatCrossingAnnularConjugation
import ExoticS4.Paper.Manifold.FourPlatCrossingSliceTransport

/-!
# The zero-plane preimage of the outer annular endpoint

At the cutoff height, the radial access starts on the positive imaginary axis at the outer edge of
the supporting annulus. The angular untwisting fixes this point. Applying the band straightening
to it gives the unique point of the common zero plane that maps to `roundOuterBase`. The
straightening is radial about the center `-1` of the crossing circle, so the preimage lies in the
open upper half-plane and satisfies `1 < ‖w + 1‖` (X, lines 947–955 and 1034–1039).
-/

open TauCeti Set Topology Complex
open scoped unitInterval

noncomputable section

namespace ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap

/-- The cutoff height lies in the chosen height half (X, lines 947–955). -/
theorem cutoffHeight_le (b : Bool) : cutoff ≤ directed b (cutoffHeight b).val := by
  cases b <;> norm_num [cutoffHeight, directed, cutoff]

/-- The outer endpoint of the radial access has plane coordinate `y * I`, where
`y ^ 2 = sliceAnnulusRadiusSq h 0` (X, lines 947–955 and 1034–1039). -/
theorem sliceAnnularPoint_outer_val (h : Height) :
    (sliceAnnularPoint h (0, 1)).val = (Real.sqrt (sliceAnnulusRadiusSq h 0) : ℂ) * Complex.I := by
  rw [← (sliceAnnularIncoming h).source, sliceAnnularIncoming_coordinates]

/-- The angular untwisting fixes the outer endpoint of the radial access
(X, lines 947–955 and 1034–1039). -/
theorem slicePlanarAuto_annularOuter (h : Height) :
    slicePlanarAuto h (sliceAnnularPoint h (0, 1)) = sliceAnnularPoint h (0, 1) := by
  apply Subtype.ext
  change slicePlanarHomeo h.val (sliceAnnularPoint h (0, 1)).val = (sliceAnnularPoint h (0, 1)).val
  rw [slicePlanarHomeo_apply]
  refine congrArg Prod.fst (planarize_slice_fixed _ h.val (Or.inr (le_of_eq ?_)))
  rw [sliceAnnularPoint_outer_val, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_I,
    mul_one, ← sq, Real.sq_sqrt (sliceAnnulusRadiusSq_pos h 0).le]
  unfold sliceAnnulusRadiusSq
  simp

/-- The zero-plane point over the outer annular endpoint at the cutoff height of the half `b`
(X, lines 947–955 and 1034–1039). -/
def annularBaseZero (b : Bool) : ZeroSlice :=
  bandSliceToZero (cutoffHeight b) (sliceAnnularPoint (cutoffHeight b) (0, 1))

/-- The zero-plane preimage has the plane coordinate obtained by straightening the outer endpoint
on the imaginary axis (X, lines 947–955 and 1034–1039). -/
theorem annularBaseZero_val (b : Bool) :
    (annularBaseZero b).val = (bandStraighten (cutoffHeight b,
      (Real.sqrt (sliceAnnulusRadiusSq (cutoffHeight b) 0) : ℂ) * Complex.I)).2 := by
  change (bandStraighten (cutoffHeight b, (sliceAnnularPoint (cutoffHeight b) (0, 1)).val)).2 = _
  rw [sliceAnnularPoint_outer_val]

/-- The preimage lies in the open upper half-plane, strictly outside the crossing circle
(X, lines 947–955 and 1034–1039). -/
theorem annularBaseZero_upper_outside (b : Bool) :
    0 < (annularBaseZero b).val.im ∧ 1 < ‖(annularBaseZero b).val + 1‖ := by
  rw [annularBaseZero_val]
  set y := Real.sqrt (sliceAnnulusRadiusSq (cutoffHeight b) 0)
  have hy : 0 < y := Real.sqrt_pos.mpr (sliceAnnulusRadiusSq_pos _ 0)
  refine bandStraighten_upper_outside _ (by simpa using hy) ?_
  have hn : ‖(y : ℂ) * Complex.I + 1‖ ^ 2 = 1 + y ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  by_contra! hle
  nlinarith [norm_nonneg ((y : ℂ) * Complex.I + 1), pow_pos hy 2]

private theorem roundSliceLevel_injective (b : Bool) (h : Height)
    (hh : cutoff ≤ directed b h.val) : Function.Injective (roundSliceLevel b h hh) := by
  intro u v he
  have him : u.val.im = v.val.im := congrArg (fun x : roundHalf b ↦ x.val.1) he
  have hre : u.val.re = v.val.re := congrArg (fun x : roundHalf b ↦ x.val.2.1) he
  exact Subtype.ext (Complex.ext hre him)

/-- The map from the common zero plane to a round half is injective (X, lines 947–955). -/
theorem zeroToRoundHalf_injective (b : Bool) : Function.Injective (zeroToRoundHalf b) :=
  (roundSliceLevel_injective b (cutoffHeight b) (cutoffHeight_le b)).comp
    ((slicePlanarAuto (cutoffHeight b)).injective.comp
      (bandSliceToZero (cutoffHeight b)).symm.injective)

/-- The image of `annularBaseZero b` is the outer endpoint of the radial access at the cutoff
height (X, lines 947–955 and 1034–1039). -/
theorem zeroToRoundHalf_annularBaseZero (b : Bool) :
    zeroToRoundHalf b (annularBaseZero b) =
      (roundOuterBase b (cutoffHeight b) (cutoffHeight_le b)).val := by
  change roundSliceLevel b (cutoffHeight b) (cutoffHeight_le b) (slicePlanarAuto (cutoffHeight b)
      ((bandSliceToZero (cutoffHeight b)).symm (annularBaseZero b))) =
    roundSliceLevel b (cutoffHeight b) (cutoffHeight_le b)
      (sliceAnnularPoint (cutoffHeight b) (0, 1))
  rw [annularBaseZero, Homeomorph.symm_apply_apply, slicePlanarAuto_annularOuter]

/-- `annularBaseZero b` is the only zero-plane point over the outer annular endpoint
(X, lines 947–955 and 1034–1039). -/
theorem zeroToRoundHalf_eq_roundOuterBase_iff (b : Bool) (z : ZeroSlice) :
    zeroToRoundHalf b z = (roundOuterBase b (cutoffHeight b) (cutoffHeight_le b)).val ↔
      z = annularBaseZero b := by
  rw [← zeroToRoundHalf_annularBaseZero]
  exact (zeroToRoundHalf_injective b).eq_iff

end ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap
