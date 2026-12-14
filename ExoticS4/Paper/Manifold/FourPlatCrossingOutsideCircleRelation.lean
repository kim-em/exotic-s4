import ExoticS4.Paper.Manifold.FourPlatCoverPresentation
import ExoticS4.Paper.Manifold.FourPlatCrossingOutsideMarkUpperWord

/-!
# The crossing-circle relation in the chart complement

The two geometric stable-letter words describe the same positive circuit
once both are transported to the original outside marking.
See X, lines 947–955 and 1034–1039.
-/

open Metric OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen

namespace ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap

private abbrev outsideIntoChart : C(Side ((closedBall (-1 : ℂ) 1)ᶜ), ChartLinkComplement) :=
  ⟨Subtype.val, continuous_subtypeVal⟩

/-- Include the native side into the chart complement and change basepoint
along the reverse of the original outside whisker (X l.947–955). -/
noncomputable def sideToChartAtOutside (b : Bool)
    (l : Arrow (roundStar b).center (cutoffCrossingCircleBase b)) :
    Loops (coverSide b) (nativeSideMark b) →* Loops ChartLinkComplement outsideMark.val :=
  mapBasedLoops (into (coverSide b)) ((outsideMarkWhisker b l).map (into (coverSide b))).symm

set_option backward.isDefEq.respectTransparency false in
private theorem sideToChartAtOutside_overlap (b : Bool)
    (l : Arrow (roundStar b).center (cutoffCrossingCircleBase b)) :
    (sideToChartAtOutside b l).comp
        (mapBasedLoops ((overlapIntoSide b).comp outsideIntoOverlap) (outsideMarkWhisker b l)) =
      mapBasedLoops outsideIntoChart (Path.Homotopic.Quotient.refl outsideMark.val) := by
  ext γ
  apply toPathClass_injective
  simp only [MonoidHom.comp_apply, sideToChartAtOutside]
  erw [toPathClass_mapBasedLoops, toPathClass_mapBasedLoops, toPathClass_mapBasedLoops]
  simp only [map_trans, map_rev, rev_rev, Path.Homotopic.Quotient.trans_assoc, left_cancelled,
    rev_refl, Path.Homotopic.Quotient.refl_trans]
  let w := (outsideMarkWhisker b l).map (into (coverSide b))
  let a : Arrow outsideMark.val outsideMark.val :=
    ((toPathClass γ).map ((overlapIntoSide b).comp outsideIntoOverlap)).map (into (coverSide b))
  have ha : a = (toPathClass γ).map outsideIntoChart :=
    (Path.Homotopic.Quotient.map_comp
      (p := toPathClass γ) (f := (overlapIntoSide b).comp outsideIntoOverlap)
      (g := into (coverSide b))).symm
  exact (congrArg (fun p : Arrow outsideMark.val outsideMark.val => a ▷ p)
    (Path.Homotopic.Quotient.symm_trans w)).trans
      (congrArg (fun p => p ▷ Path.Homotopic.Quotient.refl outsideMark.val) ha)

/-- The two native words become the positive circuit about the crossing disk
at the original outside marking in the chart complement (X l.947–955 and 1034–1039). -/
theorem outsideCircle_words_in_chart
    (lUpper : Arrow (roundStar true).center (cutoffCrossingCircleBase true))
    (lLower : Arrow (roundStar false).center (cutoffCrossingCircleBase false)) :
    let circuit := toLoop (Path.Homotopic.Quotient.mk
      (outsideMarkCircuit.map continuous_subtypeVal))
    sideToChartAtOutside true lUpper
        (((nativeSideLetter true 1)⁻¹ * nativeSideLetter true 0) ^ (-2 : ℤ) *
          (nativeSideLetter true 0 * (nativeSideLetter true 1)⁻¹) ^ 2) = circuit ∧
      sideToChartAtOutside false lLower
        (nativeSideLetter false 0 * (nativeSideLetter false 1)⁻¹) = circuit := by
  dsimp only
  rw [← outsideMarkCircuit_upper_word lUpper, ← outsideMarkCircuit_lower_word lLower]
  constructor
  all_goals
    rw [← MonoidHom.comp_apply, sideToChartAtOutside_overlap]
    apply toPathClass_injective
    simp only [toPathClass_mapBasedLoops, toPathClass_toLoop, rev_refl,
      Path.Homotopic.Quotient.refl_trans]
    exact (Path.Homotopic.Quotient.trans_refl
      ((Path.Homotopic.Quotient.mk outsideMarkCircuit).map outsideIntoChart)).trans
      (Path.Homotopic.Quotient.mk_map outsideMarkCircuit outsideIntoChart).symm

/-- The crossing-circle edge word agrees on the two native sides after their exact
changes of basepoint (X l.947–955 and 1034–1039). -/
theorem outsideCircle_edge_relation
    (lUpper : Arrow (roundStar true).center (cutoffCrossingCircleBase true))
    (lLower : Arrow (roundStar false).center (cutoffCrossingCircleBase false)) :
    sideToChartAtOutside true lUpper
        (((nativeSideLetter true 1)⁻¹ * nativeSideLetter true 0) ^ (-2 : ℤ) *
          (nativeSideLetter true 0 * (nativeSideLetter true 1)⁻¹) ^ 2) =
      sideToChartAtOutside false lLower
        (nativeSideLetter false 0 * (nativeSideLetter false 1)⁻¹) :=
  (outsideCircle_words_in_chart lUpper lLower).1.trans
    (outsideCircle_words_in_chart lUpper lLower).2.symm

/-- Given group homomorphisms `upper` and `lower` satisfying the two positive outside strand
identifications `outer` and `inner`, they satisfy the crossing-circle identification in any
target group `G` (Paper X, §3.1, lines 947–955 and §3.2, lines 1034–1039). -/
theorem outsideCircle_eq_of_outsideStrandWords {G : Type*} [Group G]
    (upper : Loops (coverSide true) (nativeSideMark true) →* G)
    (lower : Loops (coverSide false) (nativeSideMark false) →* G)
    (outer : upper (nativeSideLetter true 1) = (lower (nativeSideLetter false 0))⁻¹)
    (inner : let u := upper (nativeSideLetter true 0) * (upper (nativeSideLetter true 1))⁻¹
      lower (nativeSideLetter false 1) = u⁻¹ * u⁻¹ * (upper (nativeSideLetter true 1))⁻¹ * u * u) :
    upper (((nativeSideLetter true 1)⁻¹ * nativeSideLetter true 0) ^ (-2 : ℤ) *
        (nativeSideLetter true 0 * (nativeSideLetter true 1)⁻¹) ^ 2) =
      lower (nativeSideLetter false 0 * (nativeSideLetter false 1)⁻¹) := by
  simp only [map_mul, map_inv, map_zpow, map_pow]
  apply crossingDisk_eq_of_strandRelations outer
  simp only [pow_two] at *
  rw [inner]
  group

end ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap
