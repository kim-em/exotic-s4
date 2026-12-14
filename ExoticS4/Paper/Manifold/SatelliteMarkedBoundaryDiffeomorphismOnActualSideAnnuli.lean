import ExoticS4.Paper.Manifold.SatelliteActualPreferredTransitionOuterLevels
import ExoticS4.Paper.Manifold.SatelliteNestedSourceBandSmoothAssembly
import ExoticS4.Paper.Manifold.SatellitePreferredTransitionAnnulusCorrectionsGivenIsotopies
import ExoticS4.Paper.Manifold.SatellitePreferredTransitionSideAnnulusIsotopies

/-!
# Marked boundary assembly on the actual side annuli

Given straightening isotopies on the two prescribed side annuli, the signed
annulus corrections of the same boundary comparison give a diffeomorphism
preserving the three marked cuffs (X l.649–656, 857–879).
-/

open TauCeti Set Topology TopologicalSpace Manifold
open scoped ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite

open MarkedSatellite StandardMarking BarAtlas CornerRounding CutPants DrilledTube

variable {p : ℕ} {hp : Odd p}

attribute [local instance] preferredSideBarCharts preferredSideBarManifold
  preferredSideBoundaryManifold

private abbrev Boundary := ↥((𝓡∂ 3).boundary (Bar p hp))
private abbrev Cylinder := Circle × ℝ

/-- Given a preferred boundary comparison, this predicate records a marked
boundary diffeomorphism obtained from two annulus corrections with inner levels
of absolute value less than `η`. The expanded annuli lie inside the cuff collar,
and the corrections preserve their closed images and both prescribed levels.
The diffeomorphism has the prescribed cuff maps and agrees with the correction
germs on the signed annuli and with the original comparison off their union
(X l.649–656, 857–879). -/
def HasPreferredTransitionMarkedDiffeomorphism
    (Q : PositiveSatelliteBoundaryComparison p hp (preferredSmoothCuff p hp))
    (L R η : ℝ) : Prop :=
  ∃ r ∈ Ioo (0 : ℝ) R, r < η ∧
    ∃ J : ∀ side : Bool,
        PreferredPhysicalAnnulusCorrection Q (if side then r else -R) (if side then R else -r) side,
      let J₀ := J false
      let J₁ := J true
      let B₀ := preferredTransitionAnnularBand Q.homeomorph J₀.lower J₀.upper
      let B₁ := preferredTransitionAnnularBand Q.homeomorph J₁.lower J₁.upper
      let U := B₀ ∪ B₁
      (∀ side,
        let a := if side then r else -R
        let b := if side then R else -r
        let C := J side
        (-L < C.lower) ∧ C.upper < L ∧
        EqOn C.comparison.homeomorph Q.homeomorph
          (cuffInclusion 2 '' (Prod.snd ⁻¹' Ioo C.lower C.upper))ᶜ ∧
        preferredTransitionAnnularBand C.comparison.homeomorph C.lower C.upper =
          preferredTransitionAnnularBand Q.homeomorph C.lower C.upper ∧
        (∀ j w, Q.homeomorph (positiveSatelliteBoundaryMarking.cuff j w) ∉
          preferredTransitionAnnularBand Q.homeomorph C.lower C.upper) ∧
        ∀ w : Circle,
          C.comparison.homeomorph (cuffInclusion 2 (w, a)) =
            Q.homeomorph (cuffInclusion 2 (w, a)) ∧
          C.comparison.homeomorph (cuffInclusion 2 (w, b)) =
            Q.homeomorph (cuffInclusion 2 (w, b))) ∧
      ∃ D : positiveSatelliteBoundaryMarking.carrier ≃ₘ⟮𝓘(ℝ, ℂ), 𝓡 2⟯ Boundary,
        (∀ w, physicalBar p hp (D (positiveSatelliteBoundaryMarking.cuff 0 w)).val =
          (strandMeridian p hp longitudeWinding true w).val) ∧
        (∀ w, physicalBar p hp (D (positiveSatelliteBoundaryMarking.cuff 1 w)).val =
          (strandMeridian p hp longitudeWinding false w).val) ∧
        (∀ w, D (positiveSatelliteBoundaryMarking.cuff 2 w) =
          (preferredSmoothCuff p hp).toContinuousMap w⁻¹) ∧
        (∀ j w, D (positiveSatelliteBoundaryMarking.cuff j w) =
          Q.homeomorph (positiveSatelliteBoundaryMarking.cuff j w)) ∧
        (∀ y ∈ preferredTransitionAnnularBand Q.homeomorph (-R) (-r),
          BoundaryComparisonGermEq D.toHomeomorph J₀.comparison.homeomorph y) ∧
        (∀ y ∈ preferredTransitionAnnularBand Q.homeomorph r R,
          BoundaryComparisonGermEq D.toHomeomorph J₁.comparison.homeomorph y) ∧
        (∀ y ∈ B₀, BoundaryComparisonGermEq D.toHomeomorph J₀.comparison.homeomorph y) ∧
        (∀ y ∈ B₁, BoundaryComparisonGermEq D.toHomeomorph J₁.comparison.homeomorph y) ∧
        EqOn D Q.homeomorph (Q.homeomorph ⁻¹' U)ᶜ ∧
        (∀ y ∉ U, BoundaryComparisonGermEq D.toHomeomorph Q.homeomorph y)

set_option maxRecDepth 4096 in
/-- Given the zero section, central collar of half-width `η`, and nonsmooth-locus bound
for `A`, suppose the two side annuli carry straightening isotopies and lie on their
prescribed sides in the collar image. There are two signed corrections of `A.Q` with
inner levels of absolute value less than `η` and a marked boundary diffeomorphism.
It preserves all three cuff maps, has the correction germs on the original and expanded
annuli, and has the original comparison germ off the expanded annuli
(X l.649–656, 857–879). -/
theorem exists_actualPreferredAnnuli_diffeomorph_of_sideIsotopies
    (A : ActualPreferredTransitionWitness p hp)
    (hE₀ : ∀ (w : Circle) (h₀ : |(0 : ℝ)| < A.reference.L), A.E ⟨(w, 0), h₀⟩ = (w, 0))
    (hRes : positiveBoundaryNonsmoothLocus p hp A.T' ⊆
      preferredTransitionAnnularBand A.T' (-A.reference.R) A.reference.R)
    {η : ℝ} (hη : η ∈ Ioo (0 : ℝ) A.reference.K.radius)
    (hmiss : ∀ (w : Circle) (t : ℝ), |t| ≤ η → (A.reference.K.collar (w, t)).val ∉ A.F)
    (hext : ∀ (w : Circle) (t : ℝ), |t| ≤ η →
      A.Q.homeomorph (positiveSatelliteBoundaryMarking.cuffCollar 2 (w, t)) =
        (A.reference.K.collar (w, -t)).val)
    (S : PreferredTransitionSideAnnuli)
    (hSides : ∀ side,
      S.annulus side ⊆ range A.E ∩
        {q | 0 < (preferredTransitionSideSign side * S.orientation) * q.2})
    (hIsotopies : S.HasSmoothIsotopies A.E A.reference.R) :
    HasPreferredTransitionMarkedDiffeomorphism A.Q A.reference.L A.reference.R η := by
  let C := A.reference
  let U (side : Bool) : Set Cylinder :=
    range A.E ∩ {q | 0 < (preferredTransitionSideSign side * S.orientation) * q.2}
  have hU (side : Bool) : IsOpen (U side) :=
    A.hE.isOpen_range.inter (isOpen_lt continuous_const (continuous_const.mul continuous_snd))
  have hdisjoint : Disjoint (U false) (U true) := by
    refine disjoint_left.mpr fun q hq₀ hq₁ ↦ ?_
    have h₀ : 0 < -(S.orientation * q.2) := by
      simpa only [mem_ofPred_eq, preferredTransitionSideSign, Bool.false_eq_true, ite_false,
        neg_mul, one_mul] using hq₀.2
    have h₁ : 0 < S.orientation * q.2 := by
      simpa only [mem_ofPred_eq, preferredTransitionSideSign, ite_true, one_mul] using hq₁.2
    exact h₁.not_gt (neg_pos.mp h₀)
  have himage : U false ∪ U true ⊆ range A.E :=
    union_subset inter_subset_left inter_subset_left
  have hzero (w : Circle) : (w, (0 : ℝ)) ∉ U false ∪ U true := by
    rintro (h | h)
    all_goals exact (lt_irrefl (0 : ℝ)) (by simpa only [mem_ofPred_eq, mul_zero] using h.2)
  obtain ⟨f₀, g₀, I₀, hf₀, hg₀, hI₀⟩ := hIsotopies false
  obtain ⟨f₁, g₁, I₁, hf₁, hg₁, hI₁⟩ := hIsotopies true
  have hneg : |(-C.R : ℝ)| = C.R := by rw [abs_neg, abs_of_pos C.radius_pos]
  have hpos : |C.R| = C.R := abs_of_pos C.radius_pos
  obtain ⟨F₀, hF₀⟩ := A.exists_smoothOuterLevel (-C.R) hneg
  obtain ⟨F₁, hF₁⟩ := A.exists_smoothOuterLevel C.R hpos
  have hf₀' : f₀ = ⟨F₀, F₀.contMDiff⟩ := by
    apply ContMDiffMap.ext
    intro w
    have hf := hf₀ w
    simp only [preferredTransitionSideSign, Bool.false_eq_true, ite_false, neg_one_mul] at hf
    exact hf.trans (hF₀ w).symm
  have hf₁' : f₁ = ⟨F₁, F₁.contMDiff⟩ := by
    apply ContMDiffMap.ext
    intro w
    have hf := hf₁ w
    simp only [preferredTransitionSideSign, ite_true, one_mul] at hf
    exact hf.trans (hF₁ w).symm
  subst f₀
  subst f₁
  obtain ⟨Uo, houter, hgerm⟩ := A.outerGerms
  obtain ⟨r, hr, hrη, hannuli⟩ :=
    exists_preferredTransition_signedAnnulusCorrections_givenIsotopies
      A.T A.T' C.radius_pos C.radius_lt C.c C.K A.Q A.E A.hE A.hEeq hE₀
      hη.1 hext houter hgerm A.hLocal I₀ I₁
      hF₀ hF₁ hg₀ hg₁
      (hU false) (hU true) hdisjoint himage hzero
      (fun t w ↦ hSides false (by rw [← hI₀]; exact mem_range_self (t, w)))
      (fun t w ↦ hSides true (by rw [← hI₁]; exact mem_range_self (t, w)))
  let J (side : Bool) := (hannuli side).choose
  exact ⟨r, hr, hrη, J, fun side ↦ (hannuli side).choose_spec,
    exists_actualPreferredAnnuli_diffeomorph_of_transportedSourceBands
      hr.1 hr.2 C.K (hrη.trans hη.2) A.Q A.hF.isClosed A.hfix A.hQ
      (fun w t ht ↦ hmiss w t (ht.le.trans hrη.le)) hRes (J false) (J true)⟩

end ExoticS4.KnotBar.Satellite
