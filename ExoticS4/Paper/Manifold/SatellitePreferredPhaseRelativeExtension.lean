import ExoticS4.Paper.Manifold.SatelliteBoundaryRadialRescaledComparison
import ExoticS4.Paper.Manifold.GenusTwoSwapSelfCuffs
import ExoticS4.Paper.Manifold.SatellitePerimeterPhaseDegree
import ExoticS4.Paper.Manifold.SatelliteExternalRelativeCircleRephase

/-!
# The preferred exterior phase on the exchanged satellite marking

Paper X, §2.2, lines 648–655, and §2.4, lines 867–874, specify the annuli
of the marked boundary and the corresponding circles on the satellite bar.
The exchanged marking reverses both exterior collar coordinates.
Composing the reversed preferred phase
with circle inversion gives degree one, so it extends by the identity off
the prescribed exterior collar.
-/

open TauCeti Set Topology Manifold
open scoped unitInterval ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite
open CornerRounding CutPants DrilledTube StandardMarking BarAtlas

namespace CornerRounding.PreferredSmoothCuff

variable {p : ℕ} {hp : Odd p} (D : PreferredSmoothCuff p hp)

/-- Phase change in the original exterior coordinate for the exchanged marking. -/
def swappedPreferredPhase : Circle ≃ₜ Circle :=
  (Homeomorph.inv Circle).trans D.reversedStandardPhase

/-- Given a preferred smooth cuff, the additional circle inversion makes its phase change on the
exchanged marking have degree one, as required for relative extension. (Paper X, §2.2, lines
652–656 and §2.4, lines 864–883). -/
theorem swappedPreferredPhase_degree :
    D.swappedPreferredPhase.toContinuousMap.circleDegree =
      1 := by
  change (D.reversedStandardPhase.toContinuousMap.comp
    (Homeomorph.inv Circle).toContinuousMap).circleDegree = _
  rw [ContinuousMap.circleDegree_comp, ContinuousMap.circleDegree_inv,
    D.reversedStandardPhase_degree_neg_one]
  ring

variable (R : ℝ) (hR : 0 < R)
  (H : MarkedSurface ≃ₜ (𝓡∂ 3).boundary (Bar p hp))

/-- The corrected comparison on the exchanged standard marking, with support
chosen in the original exterior collar. -/
def swappedPreferredBoundary :
    orientedGenusTwoMarking.swapSelfCuffs.carrier ≃ₜ (𝓡∂ 3).boundary (Bar p hp) :=
  (exteriorCircleRephase D.swappedPreferredPhase D.swappedPreferredPhase_degree R hR).trans H

/-- Given a preferred smooth cuff, a reference homeomorphism and a positive support radius, the
comparison on the full exchanged exterior cylinder evaluates the original phase at the inverse
circle parameter and negates signed height. (Paper X, §2.2, lines 652–656 and §2.4, lines
864–883). -/
theorem swappedPreferredBoundary_cylinder (w : Circle) (t : ℝ) :
    D.swappedPreferredBoundary R hR H (orientedGenusTwoMarking.swapSelfCuffs.cuffCollar 2 (w,t)) =
      H (cuffInclusion 2 (exteriorRephaseSlice D.swappedPreferredPhase
        D.swappedPreferredPhase_degree R hR (-t) w⁻¹,-t)) := by
  exact congrArg H (exteriorCircleRephase_cylinder _ _ _ _ (w⁻¹,-t))

/-- Given a preferred smooth cuff, a reference boundary homeomorphism satisfying its standard
exterior cuff formula, and a positive support radius, the comparison traverses the preferred
smooth cuff with the reversed parameter. (Paper X, §2.2, lines 652–656 and §2.4, lines 864–883).
-/
theorem swappedPreferredBoundary_external
    (hH : ∀ w, physicalBar p hp (H (markedCuff 2 w)).val =
      (threeCuffs p hp longitudeWinding 1 2 (modelCuffPhase p hp longitudeWinding 2 w)).val)
    (w : Circle) :
    D.swappedPreferredBoundary R hR H (orientedGenusTwoMarking.swapSelfCuffs.cuff 2 w) =
      D.toContinuousMap w⁻¹ := by
  change H (exteriorCircleRephase _ _ R hR (markedCuff 2 w⁻¹)) = _
  rw [exteriorCircleRephase_center]
  change H (markedCuff 2 (D.reversedStandardPhase (w⁻¹)⁻¹)) = _
  rw [inv_inv]
  exact D.reversedStandardPhase_apply H hH w

/-- Given a preferred smooth cuff, a reference homeomorphism and a positive support radius, the
comparison preserves both full self cylinders with their original parameters and exchanged
labels. (Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem swappedPreferredBoundary_self (i : Fin 2) (q : Circle × ℝ) :
    D.swappedPreferredBoundary R hR H
      (orientedGenusTwoMarking.swapSelfCuffs.cuffCollar i.castSucc q) =
      H (cuffInclusion (1-i).castSucc q) := by
  fin_cases i
  · exact congrArg H (exteriorCircleRephase_self _ _ R hR 1 q)
  · exact congrArg H (exteriorCircleRephase_self _ _ R hR 0 q)

/-- Given a preferred smooth cuff, a positive support radius and a reference homeomorphism
satisfying the three cuff formulas, the comparison has inverse circle phase at each exchanged
self cuff. (Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem swappedPreferredBoundary_self_phase
    (hH : ∀ (j : Fin 3) w, physicalBar p hp (H (markedCuff j w)).val =
      (threeCuffs p hp longitudeWinding 1 j (modelCuffPhase p hp longitudeWinding j w)).val)
    (i : Fin 2) (w : Circle) :
    physicalBar p hp (D.swappedPreferredBoundary R hR H
      (orientedGenusTwoMarking.swapSelfCuffs.cuff i.castSucc w)).val =
      (threeCuffs p hp longitudeWinding 1 (1-i).castSucc w⁻¹).val := by
  rw [← orientedGenusTwoMarking.swapSelfCuffs.cuffCollar_zero i.castSucc w]
  rw [swappedPreferredBoundary_self]
  have hi : (1-i).castSucc ≠ (2 : Fin 3) := Fin.castSucc_ne_last _
  simpa [modelCuffPhase,hi,markedCuff] using hH (1-i).castSucc w

/-- Given a preferred smooth cuff, a reference homeomorphism and a positive support radius, the
comparison equals the reference away from the compact exterior support. (Paper X, §2.2, lines
652–656 and §2.4, lines 864–883). -/
theorem swappedPreferredBoundary_outside {x : MarkedSurface}
    (hx : x ∉ cuffInclusion 2 '' (univ ×ˢ Icc (-(R / 2)) (R / 2))) :
    D.swappedPreferredBoundary R hR H x = H x :=
  congrArg H (exteriorCircleRephase_outside _ _ _ _ hx)

include hR in
/-- Given a preferred smooth cuff and a positive support radius, construct a rescaled reference
boundary homeomorphism and its relative modification realizing the three cuff equations on the
exchanged marking. (Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem exists_swappedPreferredBoundary :
    ∃ (H₀ : MarkedSurface ≃ₜ (𝓡∂ 3).boundary (Bar p hp))
      (K : orientedGenusTwoMarking.swapSelfCuffs.carrier ≃ₜ (𝓡∂ 3).boundary (Bar p hp)),
      (∀ w, K (orientedGenusTwoMarking.swapSelfCuffs.cuff 2 w) = D.toContinuousMap w⁻¹) ∧
      (∀ (i : Fin 2) w,
        physicalBar p hp (K (orientedGenusTwoMarking.swapSelfCuffs.cuff i.castSucc w)).val =
          (threeCuffs p hp longitudeWinding 1 (1-i).castSucc w⁻¹).val) ∧
      (∀ (i : Fin 2) q, K (orientedGenusTwoMarking.swapSelfCuffs.cuffCollar i.castSucc q) =
        H₀ (cuffInclusion (1-i).castSucc q)) ∧
      ∀ x ∉ cuffInclusion 2 '' (univ ×ˢ Icc (-(R / 2)) (R / 2)), K x = H₀ x := by
  obtain ⟨_,_,h⟩ := exists_intrinsicRadialRescaledStandardBoundary p hp longitudeWinding
  obtain ⟨H₀,_,hc,_⟩ := h 1
  exact ⟨H₀,D.swappedPreferredBoundary R hR H₀,D.swappedPreferredBoundary_external R hR H₀ (hc 2),
    D.swappedPreferredBoundary_self_phase R hR H₀ hc,D.swappedPreferredBoundary_self R hR H₀,
    fun _ hx ↦ D.swappedPreferredBoundary_outside R hR H₀ hx⟩

end CornerRounding.PreferredSmoothCuff
end ExoticS4.KnotBar.Satellite.MarkedSatellite
