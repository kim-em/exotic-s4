import ExoticS4.Paper.Manifold.FourPlatCrossingChartStar

/-!
# The crossing stable letter based at the cap

Moving the basepoint from the outside marking to the inside marking along
the upper semicircle gives the inverse of the normal circle. The plotted
chart and the cap basing give its exact peripheral class
(X, lines 947–955 and 1034–1039).
-/

open OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen

noncomputable section

namespace ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap

/-- After conjugating along the upper semicircle, the stable letter gives the inverse
normal meridian based at the inside marking (X, lines 947–955 and 1034–1039). -/
theorem crossingChartStar_stableLetter_inside :
    PathGroup.conjPath crossingUpperArc (crossingChartStar.stableLetter () true) =
      (pathClass (crossingUpperArc.trans crossingLowerArc))⁻¹ := by
  have he : crossingChartStar.stableLetter () true =
      pathClass (crossingLowerArc.trans crossingUpperArc).symm :=
    toPathClass_injective _ crossingChartStar_stableLetter
  rw [he, PathGroup.conjPath_pathClass]
  apply toPathClass_injective
  change Path.Homotopic.Quotient.mk
      ((crossingUpperArc.trans (crossingLowerArc.trans crossingUpperArc).symm).trans
        crossingUpperArc.symm) =
    (Path.Homotopic.Quotient.mk (crossingUpperArc.trans crossingLowerArc)).symm
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm, rev_trans,
    right_cancelled]

/-- At the cap twist base, the nonpreferred crossing stable letter is the inverse
of the positive cap meridian in traversal order (X, lines 947–955 and 1034–1039). -/
theorem crossingChartStar_stableLetter_capMeridian :
    PathGroup.conjPath twistToCrossingParallel
      (PathGroup.mapOfEq chartIntoSphereComplement crossingInsideMark_sphere
        (PathGroup.conjPath crossingUpperArc (crossingChartStar.stableLetter () true))) =
      capCrossingMeridian⁻¹ := by
  rw [crossingChartStar_stableLetter_inside, map_inv, map_inv, crossingArcs_capMeridian]

end ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap
