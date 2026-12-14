import ExoticS4.Paper.Manifold.SatellitePreferredTransitionSideAnnuli
import ExoticS4.Paper.Manifold.SatelliteSmoothAnnularProductIsotopy

/-!
# Smooth isotopies on the preferred transition side annuli

The circle slices of exact smooth products straighten the two outer levels to the
opposite latitudes within the selected annuli (X, §2.2, lines 652–656, and §2.4,
lines 864–883).
-/

open Manifold Set TauCeti
open scoped ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite

private abbrev Cylinder := Circle × ℝ
private abbrev CylinderModel := (𝓡 1).prod 𝓘(ℝ)
private abbrev CylinderCurve := C^∞⟮𝓡 1, Circle; CylinderModel, Cylinder⟯
private abbrev AnnularProduct :=
  SmoothEmbedding ((𝓡 1).prod (𝓡∂ 1)) CylinderModel ∞ (Circle × unitInterval) Cylinder

/-- Smooth embedded products whose images are the two selected annuli, with the exact
outer level of `E` at time zero and the prescribed latitude at time one
(X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
def PreferredTransitionSideAnnuli.HasSmoothProducts {L : ℝ}
    (S : PreferredTransitionSideAnnuli) (E : preferredTransitionCuffBuffer L → Cylinder)
    (R : ℝ) : Prop :=
  ∀ side, ∃ P : AnnularProduct,
    (∀ w, P (w, 0) =
      preferredTransitionCuffCoordinates E (w, preferredTransitionSideSign side * R)) ∧
    (∀ w, P (w, 1) = (w, (preferredTransitionSideSign side * S.orientation) * S.depth)) ∧
    range P = S.annulus side

/-- Smooth isotopies from the two outer levels of `E` to the prescribed latitudes,
with each track contained in the corresponding selected annulus
(X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
def PreferredTransitionSideAnnuli.HasSmoothIsotopies {L : ℝ}
    (S : PreferredTransitionSideAnnuli) (E : preferredTransitionCuffBuffer L → Cylinder)
    (R : ℝ) : Prop :=
  ∀ side, ∃ (f g : CylinderCurve) (I : SmoothIsotopy f g),
    (∀ w, f w =
      preferredTransitionCuffCoordinates E (w, preferredTransitionSideSign side * R)) ∧
    (∀ w, g w = (w, (preferredTransitionSideSign side * S.orientation) * S.depth)) ∧
    range I ⊆ S.annulus side

/-- Slicing the supplied products gives the two smooth isotopies with exact boundary
parametrizations and tracks in the same annuli (X, §2.2, lines 652–656, and §2.4,
lines 864–883). -/
theorem PreferredTransitionSideAnnuli.HasSmoothProducts.hasSmoothIsotopies {L R : ℝ}
    {E : preferredTransitionCuffBuffer L → Cylinder} {S : PreferredTransitionSideAnnuli}
    (h : S.HasSmoothProducts E R) : S.HasSmoothIsotopies E R := by
  intro side
  obtain ⟨P, h₀, h₁, hrange⟩ := h side
  let slice (t : unitInterval) : CylinderCurve :=
    ⟨fun w ↦ P (w, t), P.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)⟩
  let I := smoothIsotopyOfSmoothAnnularProduct P (f := slice 0) (g := slice 1)
    (fun _ ↦ rfl) (fun _ ↦ rfl)
  have htrack : range I = range P :=
    range_smoothIsotopyOfSmoothAnnularProduct P (f := slice 0) (g := slice 1)
      (fun _ ↦ rfl) (fun _ ↦ rfl)
  exact ⟨slice 0, slice 1, I, h₀, h₁, (htrack.trans hrange).subset⟩

end ExoticS4.KnotBar.Satellite
