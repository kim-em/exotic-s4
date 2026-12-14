import ExoticS4.Paper.Manifold.SatelliteActualPreferredBicollarComparison
import ExoticS4.Paper.Manifold.SatellitePreferredTransitionBand

/-!
# Exact images of the transported exterior cuff bands

The preferred comparison preserves the reference images of exterior source
bands containing its support. Postcomposition with the rim correction takes
those images to the corresponding bands of the corrected comparison
(X, §2.2, lines 652–656, and §2.4, lines 864–883).
-/

open TauCeti Set Topology Manifold
open scoped Manifold

namespace ExoticS4.KnotBar.Satellite

open MarkedSatellite StandardMarking BarAtlas CornerRounding

variable {p : ℕ} {hp : Odd p}

private abbrev Boundary := ↥((𝓡∂ 3).boundary (Bar p hp))
private abbrev Comparison := MarkedSurface ≃ₜ Boundary (p := p) (hp := hp)

variable {T T' : Comparison (p := p) (hp := hp)} {R : ℝ}

private theorem transportedSourceImage
    (K : ActualPreferredBicollarComparison p hp T R)
    {X : Set MarkedSurface} (hX : preferredBicollarSupport R ⊆ X) :
    (K.comparison.homeomorph.trans (T.symm.trans T')) '' X =
      (T.symm.trans T') '' (T '' X) := by
  let B : Comparison (p := p) (hp := hp) := K.comparison.homeomorph
  have hImage : B '' X = T '' X := by
    apply compl_injective
    rw [← image_compl_eq B.bijective, ← image_compl_eq T.bijective]
    apply image_congr
    intro x hx
    by_contra hne
    exact hx (hX (K.support (subset_closure hne)))
  change ((T.symm.trans T') ∘ B) '' X = _
  rw [image_comp (T.symm.trans T') B, hImage]

private theorem rimCorrection_image_referenceSource (X : Set MarkedSurface) :
    (T.symm.trans T') '' (T '' X) = T' '' X := by
  rw [image_image]
  apply image_congr
  intro x _
  change T' (T.symm (T x)) = T' x
  rw [T.symm_apply_apply]

/-- Given a half-width `L ≥ R`, an actual preferred bicollar comparison `K` of support
half-width `R`, and a positive boundary comparison `Q` satisfying
`Q.homeomorph = K.comparison.homeomorph.trans (T.symm.trans T')`, `Q.homeomorph` maps the
open exterior source band of half-width `L` onto the transported reference band, which equals
the open band of the rim-corrected comparison `T'`
(Paper X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem combinedPreferredTransition_transportedOpenBand_of_le
    {L : ℝ} (hRL : R ≤ L)
    (K : ActualPreferredBicollarComparison p hp T R)
    (Q : PositiveSatelliteBoundaryComparison p hp (preferredSmoothCuff p hp))
    (hQ : Q.homeomorph = K.comparison.homeomorph.trans (T.symm.trans T')) :
    let A := T.symm.trans T'
    let V := T '' preferredBicollarSupport L
    Q.homeomorph '' preferredBicollarSupport L = A '' V ∧
      A '' V = T' '' preferredBicollarSupport L := by
  have hband : preferredBicollarSupport R ⊆ preferredBicollarSupport L := by
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨q, (show |q.2| < R from hq).trans_le hRL, rfl⟩
  refine ⟨?_, rimCorrection_image_referenceSource _⟩
  exact (congrArg (fun B : Comparison ↦ B '' preferredBicollarSupport L) hQ).trans
    (transportedSourceImage K hband)

/-- Given a half-width `L ≥ R`, an actual preferred bicollar comparison `K` of support
half-width `R`, and a positive boundary comparison `Q` satisfying
`Q.homeomorph = K.comparison.homeomorph.trans (T.symm.trans T')`, `Q.homeomorph` maps the
closed exterior source band of half-width `L` onto the transported reference band, which
equals the closed band of the rim-corrected comparison `T'`
(Paper X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem combinedPreferredTransition_transportedClosedBand_of_le
    {L : ℝ} (hRL : R ≤ L)
    (K : ActualPreferredBicollarComparison p hp T R)
    (Q : PositiveSatelliteBoundaryComparison p hp (preferredSmoothCuff p hp))
    (hQ : Q.homeomorph = K.comparison.homeomorph.trans (T.symm.trans T')) :
    let A := T.symm.trans T'
    let S := preferredTransitionAnnularBand T (-L) L
    preferredTransitionAnnularBand Q.homeomorph (-L) L = A '' S ∧
      A '' S = preferredTransitionAnnularBand T' (-L) L := by
  let X := cuffInclusion 2 '' ((univ : Set Circle) ×ˢ Icc (-L) L)
  have hband : preferredBicollarSupport R ⊆ X := by
    rintro _ ⟨q, hq, rfl⟩
    have hqL : |q.2| ≤ L := (show |q.2| < R from hq).le.trans hRL
    exact ⟨q, ⟨mem_univ _, abs_le.mp hqL⟩, rfl⟩
  let B : Comparison (p := p) (hp := hp) := Q.homeomorph
  have hQ' : B = K.comparison.homeomorph.trans (T.symm.trans T') := hQ
  change preferredTransitionAnnularBand B (-L) L = _ ∧ _ = _
  simp only [preferredTransitionAnnularBand, image_comp]
  exact ⟨(congrArg (fun b : Comparison ↦ b '' X) hQ').trans (transportedSourceImage K hband),
    rimCorrection_image_referenceSource X⟩

end ExoticS4.KnotBar.Satellite
