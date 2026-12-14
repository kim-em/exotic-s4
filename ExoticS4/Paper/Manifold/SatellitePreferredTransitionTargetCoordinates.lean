import ExoticS4.Paper.Manifold.SatellitePreferredTransitionCuffBuffer
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Transport of target coordinates for the preferred exterior cuff

Given a target cylinder diffeomorphism, postcompose the open buffer coordinates
and precompose the target parametrization with its inverse. The physical map
on the buffer then agrees pointwise with the original map
(X, §2.2, lines 652–656, and §2.4, lines 864–883).
-/

open Topology Manifold
open scoped ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite

private abbrev Cylinder := Circle × ℝ
private abbrev CylinderModel := (𝓡 1).prod 𝓘(ℝ)
private abbrev CylinderDiff := Cylinder ≃ₘ⟮CylinderModel, CylinderModel⟯ Cylinder

/-- Given a target cylinder diffeomorphism, postcomposition preserves the open
embedding of the preferred cuff buffer
(X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem preferredTransition_targetCoordinates_isOpenEmbedding {L : ℝ}
    {E : preferredTransitionCuffBuffer L → Cylinder} (hE : IsOpenEmbedding E)
    (H : CylinderDiff) : IsOpenEmbedding (H ∘ E) :=
  H.toHomeomorph.isOpenEmbedding.comp hE

/-- Given a target cylinder diffeomorphism, extending the transported coordinates
agrees on the open buffer with postcomposition of the original coordinates
(X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem preferredTransitionCuffCoordinates_targetTransport {L : ℝ}
    (E : preferredTransitionCuffBuffer L → Cylinder) (H : CylinderDiff)
    (q : preferredTransitionCuffBuffer L) :
    preferredTransitionCuffCoordinates (H ∘ E) q.val =
      H (preferredTransitionCuffCoordinates E q.val) := by
  rw [preferredTransitionCuffCoordinates_val, preferredTransitionCuffCoordinates_val]
  rfl

/-- Given a target cylinder diffeomorphism and a smooth parametrization of the
physical target, transport by inverse precomposition gives the same physical
value at every point of the open buffer
(X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem preferredTransition_targetCoordinates_cancel {V N M : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace N] [TopologicalSpace M]
    {J : ModelWithCorners ℝ V N} [ChartedSpace N M] {L : ℝ}
    (E : preferredTransitionCuffBuffer L → Cylinder) (H : CylinderDiff)
    (c : Cylinder ≃ₘ⟮CylinderModel, J⟯ M) (q : preferredTransitionCuffBuffer L) :
    (H.symm.trans c) (preferredTransitionCuffCoordinates (H ∘ E) q.val) = c (E q) := by
  rw [preferredTransitionCuffCoordinates_val, Diffeomorph.coe_trans, Function.comp_apply]
  exact congrArg c (H.symm_apply_apply (E q))

/-- Given open buffer coordinates and a target cylinder diffeomorphism fixing
the depth-zero circle pointwise, the transported coordinates also fix it
(X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem preferredTransitionCuffCoordinates_fixedZero {L : ℝ} (hL : 0 < L)
    (E : preferredTransitionCuffBuffer L → Cylinder) (H : CylinderDiff)
    (hE : ∀ w : Circle, preferredTransitionCuffCoordinates E (w, 0) = (w, 0))
    (hH : ∀ w : Circle, H (w, 0) = (w, 0)) (w : Circle) :
    preferredTransitionCuffCoordinates (H ∘ E) (w, 0) = (w, 0) := by
  have hw : (w, (0 : ℝ)) ∈ preferredTransitionCuffBuffer L := by
    change |(0 : ℝ)| < L
    simpa only [abs_zero] using hL
  rw [preferredTransitionCuffCoordinates_targetTransport E H ⟨(w, 0), hw⟩, hE, hH]

/-- Given a target cylinder diffeomorphism sending a parametrized buffer level
to a horizontal circle with its standard parametrization, the extended
transported coordinates are that parametrization on the level
(X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem preferredTransitionCuffCoordinates_repairedLevel {L t d : ℝ} (ht : |t| < L)
    (E : preferredTransitionCuffBuffer L → Cylinder) (H : CylinderDiff)
    (hlevel : ∀ w : Circle, H (E ⟨(w, t), ht⟩) = (w, d)) (w : Circle) :
    preferredTransitionCuffCoordinates (H ∘ E) (w, t) = (w, d) :=
  (preferredTransitionCuffCoordinates_val (H ∘ E) ⟨(w, t), ht⟩).trans (hlevel w)

/-- Given a target cylinder diffeomorphism sending a parametrized buffer level
to a horizontal circle with its standard parametrization, the transported
angular map is the identity circle diffeomorphism
(X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem preferredTransitionCuffCoordinates_angularDiffeomorph {L t d : ℝ} (ht : |t| < L)
    (E : preferredTransitionCuffBuffer L → Cylinder) (H : CylinderDiff)
    (hlevel : ∀ w : Circle, H (E ⟨(w, t), ht⟩) = (w, d)) (w : Circle) :
    (preferredTransitionCuffCoordinates (H ∘ E) (w, t)).1 =
      (Diffeomorph.refl (𝓡 1) Circle ∞) w :=
  congrArg Prod.fst (preferredTransitionCuffCoordinates_repairedLevel ht E H hlevel w)

end ExoticS4.KnotBar.Satellite
