/-
Simultaneous ambient transport of actual substitutions off cuts (F l.601, 700-701).
-/
module

public import ExoticS4.Lib.Movie.LocalFactors
public import ExoticS4.Lib.Movie.SubstitutionCuts

/-!
# One motion for a substitution and both ambient fillings

The existing ball-clearing construction supplies an actual ambient diffeotopy.
Applying it to both fillings preserves their substitution relation with the same
ball filling and dependent labels. Substitution locality then identifies the full
framed cut germs and proves clearance of all resulting balls. No diagram language,
marking, or global corner-rounding certificate is assumed.
-/

@[expose] public section

noncomputable section

namespace ExoticS4.Movie

open Set Metric
open scoped Manifold ContDiff Topology

variable {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
  {c : SurfaceData X} {F F' : Filling H X o c} {i : Fin F.n}
  {G : BallFilling H (F.link i)}

/-- F l.601: the same ambient motion transports an actual substitution, retaining
the identical inserted ball filling and its dependent labels. -/
theorem isSubst_move (h : F.IsSubst i G F') (Φ : TauCeti.Diffeotopy (𝓡 4) ∞ X) :
    (move F Φ).IsSubst i G (move F' Φ) := by
  exact h.map (Φ.isOrientationPreservingAt_final (by simp) o)
    (SurfaceData.isMapOf_of_compact c Φ.final.toEquiv c)

/-- F l.601, 700-701: construct one ambient motion taking both sides of an
actual unit-ball substitution off a closed forbidden region with dense complement.
All original and inserted balls are clear, and the complete framed germs on the
forbidden region agree. The inserted filling itself is unchanged. -/
theorem exists_isSubst_move_balls_avoiding (h : F.IsSubst i G F') (hG : G.IsInUnitBall)
    {Z : Set X} (hZ : IsClosed Z) (hdense : Dense Zᶜ) :
    ∃ Φ : TauCeti.Diffeotopy (𝓡 4) ∞ X,
      F.Isotopic (move F Φ) ∧ F'.Isotopic (move F' Φ) ∧
      (move F Φ).IsSubst i G (move F' Φ) ∧
      (∀ j, Disjoint ((move F Φ).chart j '' closedBall (0 : E4) 1) Z) ∧
      (∀ j, Disjoint ((move F' Φ).chart j '' closedBall (0 : E4) 1) Z) ∧
      ((move F Φ).surface.restrictRegion Z).SameGerm
        ((move F' Φ).surface.restrictRegion Z) := by
  obtain ⟨L, hL⟩ := exists_supported_factors_balls_avoiding F hZ hdense
  exact let Φ := SupportedMotion.composite L
    let hs := isSubst_move h Φ
    ⟨Φ, isotopic_move F Φ, isotopic_move F' Φ, hs, hL, hs.balls_disjoint hG hL,
      hs.sameGerm_restrictRegion (hL i)⟩

/-- F l.601, 700-701: an actual substitution can be transported into an input
chart off a fixed regular ambient cut, using the same motion on both fillings.
The ball filling and all dependent labels are retained verbatim. This proves
substitution confinement, not transversality of the moved sheet or cut collars. -/
theorem exists_isSubst_move_off_cut (h : F.IsSubst i G F') (hG : G.IsInUnitBall)
    (height : X → ℝ) (hh : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ height)
    (hr : ∀ x, height x = 0 → mfderiv (𝓡 4) 𝓘(ℝ) height x ≠ 0) :
    ∃ Φ : TauCeti.Diffeotopy (𝓡 4) ∞ X,
      F.Isotopic (move F Φ) ∧ F'.Isotopic (move F' Φ) ∧
      (move F Φ).IsSubst i G (move F' Φ) ∧
      (∀ j, Disjoint ((move F Φ).chart j '' closedBall (0 : E4) 1) (height ⁻¹' {0})) ∧
      (∀ j, Disjoint ((move F' Φ).chart j '' closedBall (0 : E4) 1) (height ⁻¹' {0})) ∧
      ((move F Φ).surface.restrictRegion (height ⁻¹' {0})).SameGerm
        ((move F' Φ).surface.restrictRegion (height ⁻¹' {0})) := by
  exact exists_isSubst_move_balls_avoiding h hG
    (isClosed_singleton.preimage hh.continuous) (dense_compl_regular_cut height hr)

end ExoticS4.Movie
