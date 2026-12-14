import ExoticS4.Paper.Manifold.SatellitePreferredTransitionAnnulusCorrectionFromLevelGraphs
import ExoticS4.Paper.Manifold.SatellitePreferredTransitionOuterLevelTransport

/-!
# Signed preferred annulus corrections given outer level isotopies

Given straightening isotopies of the two outer levels, the physical comparison
admits relative annulus corrections on both sides of the preferred cuff. The
outer level germs and local smooth inverses are taken at the images under the
reference comparison `T'` (X, §2.2, lines 652–656, and §2.4, lines 864–883).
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
private abbrev CylinderModel := (𝓡 1).prod 𝓘(ℝ)
private abbrev CylinderCurve := C^∞⟮𝓡 1, Circle; CylinderModel, Cylinder⟯

/-- Given an open embedding for `Q` in common cylinder coordinates that fixes the
central circle, the exact preferred collar formula through half-width `η`,
agreement of the germs of `Q` and `T'` over the images of the outer levels `±R`,
local smooth inverses for `T'` there, and two straightening
isotopies with tracks in disjoint open subsets of the buffer image away from the
zero-depth circle, there is one `0 < r < min R η` for which `Q` admits exact relative
corrections on `[-R, -r]` and `[r, R]`. Each expanded annulus lies in the buffer and
avoids the marked cuffs. Each correction agrees with `Q` on the selected levels and
off the expanded open annulus, preserves the closed image, and is locally diffeomorphic
over that entire image
(X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem exists_preferredTransition_correctedAnchorAnnuli_of_centerWidth_givenIsotopies
    (T T' : MarkedSurface ≃ₜ Boundary (p := p) (hp := hp))
    {R L a b : ℝ} (hR : 0 < R) (hRL : R < L)
    {W Uo : Opens (Boundary (p := p) (hp := hp))}
    (c : Cylinder ≃ₘ⟮CylinderModel, 𝓡 2⟯ W)
    (K : ActualPreferredBicollarComparison p hp T R)
    (Q : PositiveSatelliteBoundaryComparison p hp (preferredSmoothCuff p hp))
    (E : preferredTransitionCuffBuffer L → Cylinder) (hE : IsOpenEmbedding E)
    (hEeq : ∀ q : preferredTransitionCuffBuffer L,
      (c (E q)).val = Q.homeomorph (cuffInclusion 2 q.val))
    (hE₀ : ∀ (w : Circle) (h₀ : |(0 : ℝ)| < L), E ⟨(w, 0), h₀⟩ = (w, 0))
    {η : ℝ} (hη : 0 < η)
    (hext : ∀ (w : Circle) (t : ℝ), |t| ≤ η →
      Q.homeomorph (positiveSatelliteBoundaryMarking.cuffCollar 2 (w, t)) =
        (K.collar (w, -t)).val)
    (houter : ∀ q : Cylinder, |q.2| = R → T' (cuffInclusion 2 q) ∈ Uo)
    (hgerm : ∀ y ∈ Uo, BoundaryComparisonGermEq Q.homeomorph T' y)
    (hLocal : ∀ q : Cylinder, |q.2| = R →
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ T' (cuffInclusion 2 q))
    {f₁ g₁ f₂ g₂ : CylinderCurve}
    (I₁ : SmoothIsotopy f₁ g₁) (I₂ : SmoothIsotopy f₂ g₂)
    (hf₁ : ∀ w : Circle, f₁ w = preferredTransitionCuffCoordinates E (w, -R))
    (hf₂ : ∀ w : Circle, f₂ w = preferredTransitionCuffCoordinates E (w, R))
    (hg₁ : ∀ w : Circle, g₁ w = (w, a)) (hg₂ : ∀ w : Circle, g₂ w = (w, b))
    {U V : Set Cylinder} (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (himage : U ∪ V ⊆ range E) (hdisj : ∀ w : Circle, (w, (0 : ℝ)) ∉ U ∪ V)
    (hI₁ : ∀ t w, I₁ (t, w) ∈ U) (hI₂ : ∀ t w, I₂ (t, w) ∈ V) :
    ∃ r ∈ Ioo (0 : ℝ) R, r < η ∧ ∀ side : Bool,
      let a := if side then r else -R
      let b := if side then R else -r
      ∃ J : PreferredPhysicalAnnulusCorrection Q a b side,
        -L < J.lower ∧ J.upper < L ∧
        EqOn J.comparison.homeomorph Q.homeomorph
          (cuffInclusion 2 '' (Prod.snd ⁻¹' Ioo J.lower J.upper))ᶜ ∧
        preferredTransitionAnnularBand J.comparison.homeomorph J.lower J.upper =
          preferredTransitionAnnularBand Q.homeomorph J.lower J.upper ∧
        (∀ j w, Q.homeomorph (positiveSatelliteBoundaryMarking.cuff j w) ∉
          preferredTransitionAnnularBand Q.homeomorph J.lower J.upper) ∧
        ∀ w : Circle,
          J.comparison.homeomorph (cuffInclusion 2 (w, a)) =
            Q.homeomorph (cuffInclusion 2 (w, a)) ∧
          J.comparison.homeomorph (cuffInclusion 2 (w, b)) =
            Q.homeomorph (cuffInclusion 2 (w, b)) := by
  have hz : |(0 : ℝ)| < L := by simpa only [abs_zero] using hR.trans hRL
  have hzero (w : Circle) : preferredTransitionCuffCoordinates E (w, 0) = (w, 0) :=
    (preferredTransitionCuffCoordinates_val E ⟨(w, 0), hz⟩).trans (hE₀ w hz)
  obtain ⟨H, _, _, _, _, _, hE', _, hcancel, hlower, hupper, hzero'⟩ :=
    exists_preferredTransition_outerLevelTargetCoordinates hR hRL hE hzero c
      I₁ I₂ hf₁ hf₂ hg₁ hg₂ hU hV hUV himage hdisj hI₁ hI₂
  let E' : preferredTransitionCuffBuffer L → Cylinder := H ∘ E
  let c' := H.symm.trans c
  have hEeq' (q : preferredTransitionCuffBuffer L) :
      (c' (E' q)).val = Q.homeomorph (cuffInclusion 2 q.val) :=
    (congrArg Subtype.val (hcancel q)).trans (hEeq q)
  have hE₀' (w : Circle) (h₀ : |(0 : ℝ)| < L) : E' ⟨(w, 0), h₀⟩ = (w, 0) :=
    (preferredTransitionCuffCoordinates_val E' ⟨(w, 0), h₀⟩).symm.trans (hzero' w)
  have hang (t : ℝ) (ht : |t| = R) :
      IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ (fun w : Circle ↦ (E' ⟨(w, t), ht.trans_lt hRL⟩).1) := by
    have he (w : Circle) : (E' ⟨(w, t), ht.trans_lt hRL⟩).1 = w := by
      rw [← preferredTransitionCuffCoordinates_val E' ⟨(w, t), ht.trans_lt hRL⟩]
      change (preferredTransitionCuffCoordinates E' (w, t)).1 = w
      rcases (abs_eq hR.le).mp ht with h | h
      · rw [h, hupper]
      · rw [h, hlower]
    rw [show (fun w : Circle ↦ (E' ⟨(w, t), ht.trans_lt hRL⟩).1) =
      (Diffeomorph.refl (𝓡 1) Circle ∞ : Circle → Circle) from funext he]
    exact (Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph
  obtain ⟨r, hr, _, hwidth, hannuli⟩ :=
    exists_preferredTransition_actualAnnulusCorrectionAtSignedLevels_of_centerWidth
      T T' hR hRL c' K Q E' hE' hEeq' hE₀' hη hext houter hgerm hLocal hang hη
  exact ⟨r, hr, hwidth, hannuli⟩

end ExoticS4.KnotBar.Satellite
