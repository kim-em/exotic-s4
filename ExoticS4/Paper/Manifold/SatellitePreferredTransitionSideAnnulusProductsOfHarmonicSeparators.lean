import ExoticS4.Paper.Manifold.SatelliteActualPreferredTransitionOuterLevels
import ExoticS4.Paper.Manifold.SatellitePreferredTransitionSideAnnulusIsotopies
import ExoticS4.Paper.Manifold.SatelliteSideAnnulusSmoothProductOfHarmonicSeparator

/-!
# Smooth products of the preferred side annuli given harmonic separators

The products retain the two selected annuli and the boundary parametrizations
of the same preferred transition used to realize the marking in X l.649–656, 857–879.
-/

open InnerProductSpace Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace ExoticS4.KnotBar.Satellite

open MarkedSatellite StandardMarking BarAtlas CornerRounding CutPants DrilledTube

/-- Given the selected side annuli, each signed polar image admits a function that
is harmonic in its interior, ambiently `C¹` at each point of its closure, and has
boundary values zero on the outer curve and one on the selected latitude. This is
the regularity condition used for the smooth marking associated to X l.649–656, 857–879. -/
def PreferredTransitionSideAnnuli.HasC1HarmonicSeparators
    (S : PreferredTransitionSideAnnuli) : Prop :=
  ∀ side,
    let a := preferredTransitionSideSign side * S.orientation
    let C := range (fun w : Circle ↦ sideAnnulusPolar a (S.parametrization side (w, 0)).val)
    let r := Real.exp S.depth
    let Ω := (filledHull C \ C) \ closedBall (0 : ℂ) r
    ∃ u : ℂ → ℝ, HarmonicOnNhd u Ω ∧ (∀ z ∈ closure Ω, ContDiffAt ℝ 1 u z) ∧
      EqOn u (fun _ ↦ 0) C ∧ EqOn u (fun _ ↦ 1) (sphere (0 : ℂ) r) ∧
      MapsTo u Ω (Ioo 0 1)

/-- Given the side annuli with their prescribed endpoints and signed depth bound,
ambient `C¹` harmonic separators yield smooth products with the same annulus images
and pointwise boundary parametrizations. The markings are those of X l.649–656, 857–879. -/
theorem ActualPreferredTransitionWitness.hasSmoothProducts_of_c1HarmonicSeparators
    {p : ℕ} {hp : Odd p} (A : ActualPreferredTransitionWitness p hp)
    (S : PreferredTransitionSideAnnuli)
    (horientation : S.orientation = 1 ∨ S.orientation = -1)
    (hdepth : ∀ side q, q ∈ S.annulus side →
      S.depth ≤ (preferredTransitionSideSign side * S.orientation) * q.2)
    (houter : ∀ side w, (S.parametrization side (w, 0)).val =
      preferredTransitionCuffCoordinates A.E (w, preferredTransitionSideSign side * A.reference.R))
    (hlatitude : ∀ side w, (S.parametrization side (w, 1)).val =
      (w, (preferredTransitionSideSign side * S.orientation) * S.depth))
    (h : S.HasC1HarmonicSeparators) : S.HasSmoothProducts := by
  intro side
  have ht : |preferredTransitionSideSign side * A.reference.R| = A.reference.R := by
    cases side <;> simp [preferredTransitionSideSign, abs_of_pos A.reference.radius_pos]
  obtain ⟨f, hf⟩ := A.exists_smoothOuterLevel _ ht
  let a := preferredTransitionSideSign side * S.orientation
  have ha : a = 1 ∨ a = -1 := by
    cases side <;> rcases horientation with ho | ho <;> simp [a, preferredTransitionSideSign, ho]
  have ha₀ : a ≠ 0 := by rcases ha with h | h <;> rw [h] <;> norm_num
  have hainv : a⁻¹ = a := by rcases ha with h | h <;> rw [h] <;> norm_num
  obtain ⟨u, hu, hC1, hzero, hone, hvalues⟩ := h side
  obtain ⟨P, hrange, hP₀, hP₁⟩ :=
    exists_sideAnnulus_smoothProduct_of_harmonicSeparator
      (S.parametrization side) f (fun w ↦ (houter side w).trans (hf w).symm)
      ha₀ (hdepth side) (fun w ↦ by rw [hainv]; exact hlatitude side w)
      u hu hC1 hzero hone hvalues
  exact ⟨P, hP₀, hP₁, hrange⟩

/-- Given the self-band widths and positive bounds on correction depth and cylinder
half-width, construct a preferred transition with its exact central collar, fixed zero
section and the nonsmooth locus of the rim-corrected comparison between the outer levels.
Select the two side annuli in that cylinder. Given ambient `C¹` harmonic separators for
the selected annuli, they admit smooth products with the original pointwise boundary
parametrizations and smooth isotopies with precisely those annuli as tracks
(X l.649–656, 857–879). -/
theorem exists_actualPreferredTransitionWitness_with_sideAnnulusProducts
    (p : ℕ) (hp : Odd p) {δ : Fin 2 → ℝ} (hδ : ∀ i, δ i ∈ Ioo (0 : ℝ) 1)
    {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    ∃ (A : ActualPreferredTransitionWitness p hp) (S : PreferredTransitionSideAnnuli),
      A.reference.L < ε ∧
      (∀ w, (A.reference.c (w, 0)).val = (preferredSmoothCuff p hp).toContinuousMap w) ∧
      (∀ (w : Circle) (h₀ : |(0 : ℝ)| < A.reference.L), A.E ⟨(w, 0), h₀⟩ = (w, 0)) ∧
      positiveBoundaryNonsmoothLocus p hp A.T' ⊆
        preferredTransitionAnnularBand A.T' (-A.reference.R) A.reference.R ∧
      (∃ η ∈ Ioo (0 : ℝ) A.reference.K.radius, η < A.reference.L ∧
        (∀ (w : Circle) (t : ℝ), |t| ≤ η → (A.reference.K.collar (w, t)).val ∉ A.F) ∧
        (∀ (w : Circle) (t : ℝ), |t| ≤ η →
          A.Q.homeomorph (positiveSatelliteBoundaryMarking.cuffCollar 2 (w, t)) =
            (A.reference.K.collar (w, -t)).val) ∧
        ∀ q : preferredTransitionCuffBuffer A.reference.L, |q.val.2| ≤ η →
          (A.reference.c (A.E q)).val = (A.reference.K.collar (q.val.1⁻¹, q.val.2)).val ∧
          IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ)) ((𝓡 1).prod 𝓘(ℝ)) ∞ A.E q) ∧
      (S.orientation = 1 ∨ S.orientation = -1) ∧ 0 < S.depth ∧
      (∀ side, IsCompact (S.annulus side) ∧
        S.annulus side ⊆ A.E '' {q | preferredTransitionSideSign side * q.val.2 ∈
          Ioc 0 A.reference.R} ∧
        (∀ q ∈ S.annulus side,
          S.depth ≤ (preferredTransitionSideSign side * S.orientation) * q.2) ∧
        (∀ w, (S.parametrization side (w, 0)).val =
          preferredTransitionCuffCoordinates A.E
            (w, preferredTransitionSideSign side * A.reference.R)) ∧
        (∀ w, (S.parametrization side (w, 1)).val =
          (w, (preferredTransitionSideSign side * S.orientation) * S.depth))) ∧
      (S.HasC1HarmonicSeparators →
        S.HasSmoothProducts ∧ S.HasSmoothIsotopies A.E A.reference.R) := by
  obtain ⟨A, hL, hc, _, _, _, _, hE₀, hnonsmooth, hcenter⟩ :=
    exists_actualPreferredTransitionWitness_with_buffer p hp hδ hr hε
  obtain ⟨S, horientation, hdepth_pos, hside⟩ :=
    exists_preferredTransitionSideAnnuli_withOrientation A.reference.radius_pos
      A.reference.radius_lt A.hE hE₀
  refine ⟨A, S, hL, hc, hE₀, hnonsmooth, hcenter, horientation, hdepth_pos, hside, ?_⟩
  intro h
  have houter := fun side ↦ (hside side).2.2.2.1
  have hlatitude := fun side ↦ (hside side).2.2.2.2
  have hproducts :=
    A.hasSmoothProducts_of_c1HarmonicSeparators S horientation
      (fun side ↦ (hside side).2.2.1) houter hlatitude h
  exact ⟨hproducts, hproducts.hasSmoothIsotopies houter hlatitude⟩

end ExoticS4.KnotBar.Satellite
