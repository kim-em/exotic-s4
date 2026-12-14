import ExoticS4.Paper.Manifold.SatelliteActualPreferredTransitionOuterLevels
import ExoticS4.Paper.Manifold.SatellitePreferredTransitionSideAnnulusIsotopies
import ExoticS4.Paper.Manifold.SatelliteSideAnnulusSmoothProductOfHarmonicSeparator

/-!
# Smooth products of the preferred side annuli given harmonic separators

The products retain the two selected annuli and the boundary parametrizations
of the same preferred transition (X, §2.2, lines 652–656, and §2.4, lines 864–883).
-/

open InnerProductSpace Metric Set TauCeti
open scoped ContDiff

namespace ExoticS4.KnotBar.Satellite

/-- In the signed polar plane of each selected annulus, the outer curve and
the selected latitude have boundary values zero and one for a harmonic
separator with an ambient `C¹` representative at every point of the closed
annulus (X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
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

/-- The two harmonic separators yield smooth products with the original
boundary parametrizations and images of the same two compact side annuli
(X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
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

end ExoticS4.KnotBar.Satellite
