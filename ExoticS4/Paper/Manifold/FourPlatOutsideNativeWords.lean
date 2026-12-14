import ExoticS4.Paper.Manifold.FourPlatCrossingOutsideMarkUpperWord
import ExoticS4.Paper.Manifold.FourPlatOutsideNativeBasing

/-!
# Both native inclusion maps on the marked outside basis

The two native side inclusions use the same positive disk circuit and
the two original positive-strand meridians at the outside marking.
The images below are in the native stable letters and use the preferred
positive transverse basing (X, lines 947–955 and 1034–1039).
-/

open TauCeti Set Metric
open OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen

noncomputable section

namespace ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap

private def outsidePreferredCircleAccess (b : Bool) :
    Arrow (roundStar b).center (cutoffCrossingCircleBase b) := by
  letI : PathConnectedSpace (roundCover b true) := (roundStar b).connU
  exact Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath _ _)

private def outsidePreferredAnnularAccess (b : Bool) :
    Arrow (roundStar b).center (outsideCutoffAnnularBase b) := by
  letI : PathConnectedSpace (roundCover b true) := (roundStar b).connU
  exact Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath _ _)

/-- The native outside inclusion, with its source at the original outside mark and its
target at the preferred positive transverse point (X, lines 947–955 and 1034–1039). -/
def outsideNativeInclusion (b : Bool) :
    Loops (Side ((closedBall (-1 : ℂ) 1)ᶜ)) outsideMark →*
      Loops (coverSide b) (nativeSideMark b) :=
  mapBasedLoops ((overlapIntoSide b).comp outsideIntoOverlap)
    (outsideMarkWhisker b (outsidePreferredCircleAccess b))

/-- Every positive transverse access to the disk cutoff yields the same native inclusion
(X, lines 947–955 and 1034–1039). -/
theorem outsideNativeInclusion_eq_of_circleAccess (b : Bool)
    (l : Arrow (roundStar b).center (cutoffCrossingCircleBase b)) :
    outsideNativeInclusion b = mapBasedLoops ((overlapIntoSide b).comp outsideIntoOverlap)
      (outsideMarkWhisker b l) := by
  let hc := @SimplyConnectedSpace.ofContractible (roundCover b true) _
    (roundCover_contractible b true)
  let : Unique (Arrow (roundStar b).center (cutoffCrossingCircleBase b)) :=
    ((simply_connected_iff_unique_homotopic _).mp hc).2 _ _ |>.some
  have he : outsidePreferredCircleAccess b = l := Subsingleton.elim _ _
  rw [outsideNativeInclusion, he]

/-- The three original outside generators as traversal-order loop classes. They are the
positive disk circuit and the two positive strand meridians (X, lines 947–955 and 1034–1039). -/
def outsideMarkedGenerator (i : Fin 3) : Loops _ outsideMark :=
  MulOpposite.op (outsideMarkGeometricGroup.symm (FreeGroup.of i))

private theorem outsideMarkedGenerator_eq (i : Fin 3) (p : Path outsideMark outsideMark)
    (hp : outsideMarkGeometricGroup (FundamentalGroup.fromPath (.mk p)) = FreeGroup.of i) :
    outsideMarkedGenerator i = toLoop (.mk p) := by
  apply MulOpposite.unop_injective
  apply outsideMarkGeometricGroup.injective
  change outsideMarkGeometricGroup (outsideMarkGeometricGroup.symm (FreeGroup.of i)) = _
  rw [MulEquiv.apply_symm_apply]
  exact hp.symm

private theorem outsideNativeInclusion_annular (b : Bool) :
    outsideNativeInclusion b = mapBasedLoops ((overlapIntoSide b).comp outsideIntoOverlap)
      (outsideMarkAnnularWhisker b (outsidePreferredAnnularAccess b)) := by
  unfold outsideNativeInclusion
  rw [outsideMarkAnnularWhisker_eq_outsideMarkWhisker b (outsidePreferredAnnularAccess b)
    (outsidePreferredCircleAccess b)]

/-- The three native upper words, in the order disk, inner positive strand, outer positive
strand (X, lines 947–955 and 1034–1039). -/
theorem outsideNativeInclusion_upper_words (i : Fin 3) :
    let u := nativeSideLetter true 0 * (nativeSideLetter true 1)⁻¹
    outsideNativeInclusion true (outsideMarkedGenerator i) =
      ![((nativeSideLetter true 1)⁻¹ * nativeSideLetter true 0) ^ (-2 : ℤ) * u ^ 2,
        u⁻¹ * u⁻¹ * (nativeSideLetter true 1)⁻¹ * u * u, nativeSideLetter true 1] i := by
  fin_cases i
  · erw [outsideMarkedGenerator_eq 0 outsideMarkCircuit outsideMarkGeometricGroup_apply_circle]
    exact outsideMarkCircuit_upper_word (outsidePreferredCircleAccess true)
  · obtain ⟨A⟩ := exists_outsideInnerMeridianAccess (cutoffHeight true)
    erw [outsideMarkedGenerator_eq 1 (outsideMarkedInnerMeridian true A)
      (outsideMarkedInnerMeridian_basis true A), outsideNativeInclusion_annular]
    exact outsideMarkedInnerMeridian_upper_word A (outsidePreferredAnnularAccess true)
  · obtain ⟨B⟩ := exists_outsideOuterMeridianAccess (cutoffHeight true)
    erw [outsideMarkedGenerator_eq 2 (outsideMarkedOuterMeridian true B)
      (outsideMarkedOuterMeridian_basis true B), outsideNativeInclusion_annular]
    exact outsideMarkedOuterMeridian_upper_word B (outsidePreferredAnnularAccess true)

/-- The three native lower words, in the order disk, inner positive strand, outer positive
strand (X, lines 947–955 and 1034–1039). -/
theorem outsideNativeInclusion_lower_words (i : Fin 3) :
    outsideNativeInclusion false (outsideMarkedGenerator i) =
      ![nativeSideLetter false 0 * (nativeSideLetter false 1)⁻¹,
        nativeSideLetter false 1, (nativeSideLetter false 0)⁻¹] i := by
  fin_cases i
  · erw [outsideMarkedGenerator_eq 0 outsideMarkCircuit outsideMarkGeometricGroup_apply_circle]
    exact outsideMarkCircuit_lower_word (outsidePreferredCircleAccess false)
  · obtain ⟨A⟩ := exists_outsideInnerMeridianAccess (cutoffHeight false)
    erw [outsideMarkedGenerator_eq 1 (outsideMarkedInnerMeridian false A)
      (outsideMarkedInnerMeridian_basis false A), outsideNativeInclusion_annular]
    exact outsideMarkedInnerMeridian_lower_word A (outsidePreferredAnnularAccess false)
  · obtain ⟨B⟩ := exists_outsideOuterMeridianAccess (cutoffHeight false)
    erw [outsideMarkedGenerator_eq 2 (outsideMarkedOuterMeridian false B)
      (outsideMarkedOuterMeridian_basis false B), outsideNativeInclusion_annular]
    exact outsideMarkedOuterMeridian_lower_word B (outsidePreferredAnnularAccess false)

end ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap
