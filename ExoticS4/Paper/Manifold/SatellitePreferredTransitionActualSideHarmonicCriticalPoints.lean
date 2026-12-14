import ExoticS4.Paper.Manifold.SatelliteHarmonicAnnulusCriticalPoints
import ExoticS4.Paper.Manifold.SatellitePlanarSideAnnulusRegion
import TauCeti.Topology.Closure

/-!
# No critical points on the actual side annuli

The compact annuli between the actual outer levels and the selected
horizontal latitudes admit the contour comparison in the signed polar
plane (X, §2.2, lines 652–656, and §2.4, lines 864–883).
-/

open Function InnerProductSpace Metric Set TauCeti Topology
open scoped ContDiff Manifold unitInterval

noncomputable section

namespace ExoticS4.KnotBar.Satellite

open private latitudeEmbedding from
  ExoticS4.Paper.Manifold.SatellitePreferredTransitionActualSideAnnulusBoundary

private theorem harmonicSeparator_fderiv_ne_zero_of_roundInnerBoundary
    {C : Set ℂ} {R : ℝ} (hC : IsJordanCurve C) (hR : 0 < R)
    (hsub : closedBall (0 : ℂ) R ⊆ filledHull C \ C)
    (F : (Circle × I) ≃ₜ ↥(filledHull C \ ball (0 : ℂ) R))
    (houter : range (fun w : Circle ↦ (F (w, 0)).val) = C)
    (hround : ∀ w : Circle, (F (w, 1)).val = (R : ℂ) * (w : ℂ))
    (b₀ b₁ : PlanarBicollar) (hs₀ : b₀.source = univ) (hs₁ : b₁.source = univ)
    (hside₀ : ∀ w t, b₀ (w, t) ∈ filledHull C \ ball (0 : ℂ) R ↔ 0 ≤ t)
    (hside₁ : ∀ w t, b₁ (w, t) ∈ filledHull C \ ball (0 : ℂ) R ↔ 0 ≤ t)
    {r : ℝ} (hr : 0 < r)
    (hF₀ : ∀ w (s : I), (s : ℝ) ≤ r → (F (w, s)).val = b₀ (w, (s : ℝ)))
    (hF₁ : ∀ w (s : I), (s : ℝ) ≤ r → (F (w, unitInterval.symm s)).val = b₁ (w, (s : ℝ)))
    {u : ℂ → ℝ} :
    let Ω := (filledHull C \ C) \ closedBall (0 : ℂ) R
    HarmonicOnNhd u Ω → (∀ z ∈ closure Ω, ContDiffAt ℝ 1 u z) →
      EqOn u (fun _ ↦ 0) C → EqOn u (fun _ ↦ 1) (sphere (0 : ℂ) R) →
      MapsTo u Ω (Ioo 0 1) → ∀ z ∈ closure Ω, fderiv ℝ u z ≠ 0 := by
  intro Ω hu hC1 hzero hone hvalues
  have hΩcl : closure Ω = filledHull C \ ball (0 : ℂ) R := by
    dsimp [Ω]
    rw [hC.isClosed.isOpen_filledHull_sdiff.closure_sdiff_of_isClosed isClosed_closedBall hsub,
      hC.closure_filledHull_sdiff, interior_closedBall _ hR.ne']
  let G := F.trans (Homeomorph.setCongr hΩcl.symm)
  have hG₀ : planarAnnulusLevel G 0 = C := houter
  have hG₁ : planarAnnulusLevel G 1 = sphere (0 : ℂ) R := by
    change range (fun w : Circle ↦ (F (w, 1)).val) = _
    have hrange : (fun w : Circle ↦ (F (w, 1)).val) = fun w : Circle ↦ R • (w : ℂ) :=
      funext hround
    rw [hrange]
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg hR.le, Circle.norm_coe, mul_one]
    · intro hz
      rw [mem_sphere_zero_iff_norm] at hz
      let w : Circle := ⟨R⁻¹ • z, by
        apply mem_sphere_zero_iff_norm.mpr
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le),
          hz, inv_mul_cancel₀ hR.ne']⟩
      exact ⟨w, by change R • (R⁻¹ • z) = z; rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]⟩
  have hΩ : Ω = (filledHull (planarAnnulusLevel G 0) \ planarAnnulusLevel G 0) \
      filledHull (planarAnnulusLevel G 1) := by
    rw [hG₀, hG₁, filledHull_sphere _ hR.le]
  have hnest : filledHull (planarAnnulusLevel G 1) ⊆
      filledHull (planarAnnulusLevel G 0) \ planarAnnulusLevel G 0 := by
    rw [hG₀, hG₁, filledHull_sphere _ hR.le]
    exact hsub
  have hconn : IsPreconnected Ω := by
    let f (p : Circle × I) := (G p).val
    have himage : f '' (univ ×ˢ Ioo (0 : I) 1) = Ω := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨⟨w, s⟩, hs, rfl⟩
        exact (planarAnnulusLevel_mem_iff G hΩ hnest w s).2 hs.2
      · intro z hz
        obtain ⟨⟨w, s⟩, he⟩ := G.surjective ⟨z, subset_closure hz⟩
        have he' : f (w, s) = z := congrArg Subtype.val he
        have hmem : (G (w, s)).val ∈ Ω := by
          change f (w, s) ∈ Ω
          rwa [he']
        exact ⟨(w, s), ⟨mem_univ _, (planarAnnulusLevel_mem_iff G hΩ hnest w s).1 hmem⟩, he'⟩
    rw [← himage]
    exact (isPreconnected_univ.prod isPreconnected_Ioo).image f
      (continuous_subtypeVal.comp G.continuous).continuousOn
  have hlocal (b : PlanarBicollar)
      (hside : ∀ w t, b (w, t) ∈ filledHull C \ ball (0 : ℂ) R ↔ 0 ≤ t)
      (z : ℂ) (hz : z ∈ b.target) : z ∈ closure Ω ↔ 0 ≤ (b.symm z).2 := by
    rw [hΩcl]
    have hb : b ((b.symm z).1, (b.symm z).2) = z := b.right_inv hz
    calc
      z ∈ filledHull C \ ball (0 : ℂ) R ↔
          b ((b.symm z).1, (b.symm z).2) ∈ filledHull C \ ball (0 : ℂ) R := by rw [hb]
      _ ↔ 0 ≤ (b.symm z).2 := hside (b.symm z).1 (b.symm z).2
  have havoid : (0 : ℂ) ∉ closure Ω :=
    fun hz ↦ (hΩcl ▸ hz).2 (mem_ball_self hR)
  exact harmonicSeparator_fderiv_ne_zero_of_planarBicollars G hR hΩ hnest hconn hround havoid
    b₀ b₁ hs₀ hs₁ (hlocal b₀ hside₀) (hlocal b₁ hside₁) hr hF₀ hF₁ hu
    (fun z hz ↦ (hC1 z hz).continuousAt.continuousWithinAt)
    (fun z hz ↦ (hC1 z hz).differentiableAt one_ne_zero)
    (fun z hz ↦ ((hC1 z hz).continuousAt_fderiv one_ne_zero).continuousWithinAt)
    (fun w ↦ hzero (hG₀ ▸ mem_range_self w))
    (fun w ↦ hone (hG₁ ▸ mem_range_self w)) hvalues

/-- Given `0 < R < L`, an open embedding `E` of the cuff buffer fixing the zero-depth circle
pointwise, and smooth embeddings parametrizing both outer levels `P (·, ±R)`, there exist an
orientation sign and `d > 0` such that on each signed polar side annulus `Ω`, every harmonic
function `u` on `Ω` that is ambiently `C¹` at every point of `closure Ω`, equals `0` on the
outer curve `C` and `1` on `sphere 0 (exp d)`, and maps `Ω` into `(0, 1)` has nonzero
Fréchet derivative throughout `closure Ω`
(Paper X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem exists_preferredTransition_actualSideAnnuli_harmonicSeparator_noCriticalPoints
    {L R : ℝ} (hR : 0 < R) (hRL : R < L)
    {E : preferredTransitionCuffBuffer L → Circle × ℝ} (hE : IsOpenEmbedding E)
    (hE₀ : ∀ (w : Circle) (h₀ : |(0 : ℝ)| < L), E ⟨(w, 0), h₀⟩ = (w, 0))
    (hSmooth : ∀ s : ℝ, s = 1 ∨ s = -1 →
      ∃ f : SmoothEmbedding (𝓡 1) ((𝓡 1).prod 𝓘(ℝ)) ∞ Circle (Circle × ℝ),
        ∀ w, f w = preferredTransitionCuffCoordinates E (w, s * R)) :
    let P := preferredTransitionCuffCoordinates E
    ∃ orientation d : ℝ, (orientation = 1 ∨ orientation = -1) ∧ 0 < d ∧
      (∀ w : Circle, (w, orientation * (-d)) ∈ P '' Prod.snd ⁻¹' Ioo (-R) 0) ∧
      (∀ w : Circle, (w, orientation * d) ∈ P '' Prod.snd ⁻¹' Ioo 0 R) ∧
      ∀ s : ℝ, (s = 1 ∨ s = -1) →
        let C := range (fun w : Circle ↦ sideAnnulusPolar (s * orientation) (P (w, s * R)))
        let r := Real.exp d
        let Ω := (filledHull C \ C) \ closedBall (0 : ℂ) r
        ∀ u : ℂ → ℝ, HarmonicOnNhd u Ω → (∀ z ∈ closure Ω, ContDiffAt ℝ 1 u z) →
          EqOn u (fun _ ↦ 0) C → EqOn u (fun _ ↦ 1) (sphere (0 : ℂ) r) →
          MapsTo u Ω (Ioo 0 1) → ∀ z ∈ closure Ω, fderiv ℝ u z ≠ 0 := by
  obtain ⟨orientation, d, horientation, hd, hlower, hupper, hannuli⟩ :=
    exists_preferredTransition_actualSideAnnuli hR hRL hE hE₀
  refine ⟨orientation, d, horientation, hd, hlower, hupper, fun s hs ↦ ?_⟩
  intro C r Ω u hu hC1 hzero hone hvalues
  obtain ⟨K, _, _, hdepth, F, hF₀, hF₁⟩ := hannuli s hs
  obtain ⟨f, hf⟩ := hSmooth s hs
  let a := s * orientation
  let g := latitudeEmbedding (a * d)
  have ha : a = 1 ∨ a = -1 := by
    rcases hs with rfl | rfl <;> rcases horientation with rfl | rfl <;> norm_num [a]
  have ha₀ : a ≠ 0 := by rcases ha with h | h <;> rw [h] <;> norm_num
  have hainv : a⁻¹ = a := by rcases ha with h | h <;> rw [h] <;> norm_num
  have haa : a * a = 1 := by rcases ha with h | h <;> rw [h] <;> norm_num
  obtain ⟨G, b₀, b₁, hb₀, hb₁, hside₀, hside₁, hphase₀, hphase₁, hG₀, hG₁⟩ :=
    exists_planarSideAnnulus_collarProduct F f g
      (fun w ↦ (hF₀ w).trans (hf w).symm) hF₁ ha₀
  have hCeq : range (fun w : Circle ↦ sideAnnulusPolar a (F (w, 0)).val) = C := by
    simp only [C, a, hF₀]
  obtain ⟨hC, hsub, hA, -, -, -⟩ :=
    planarSideAnnulus_region F ha₀ hdepth (fun w ↦ by rw [hainv]; exact hF₁ w)
      ((b₁.toOpenPartialHomeomorph.isOpenEmbedding hb₁) : IsOpenEmbedding (fun q ↦ b₁ q))
      hside₁ (fun w ↦ (hphase₁ w).trans (congrArg (sideAnnulusPolar a) (hF₁ w).symm))
  rw [hCeq] at hC hsub hA
  let Q := G.trans (Homeomorph.setCongr hA)
  have hQ₀ (w : Circle) : (Q (w, 0)).val =
      sideAnnulusPolar a (preferredTransitionCuffCoordinates E (w, s * R)) := by
    change (G (w, 0)).val = _
    rw [hG₀ w 0 (by norm_num)]
    change b₀ (w, 0) = _
    rw [hphase₀, hf]
  have hQ₁ (w : Circle) : (Q (w, 1)).val = (r : ℂ) * (w : ℂ) := by
    change (G (w, 1)).val = _
    rw [hG₁ w 1 (by norm_num)]
    have he : b₁ (w, 1 - ((1 : I) : ℝ)) = b₁ (w, 0) := by
      change b₁ (w, 1 - 1) = b₁ (w, 0)
      rw [sub_self]
    rw [he, hphase₁]
    change Real.exp (a * (a * d)) • (w : ℂ) = _
    rw [← mul_assoc, haa, one_mul]
    rfl
  refine harmonicSeparator_fderiv_ne_zero_of_roundInnerBoundary hC (Real.exp_pos _) hsub Q
    (by simp only [hQ₀, C, a]) hQ₁ b₀ b₁ hb₀ hb₁
    (fun w t ↦ hA ▸ hside₀ w t) (fun w t ↦ hA ▸ hside₁ w t)
    (show (0 : ℝ) < 1 / 4 by norm_num) hG₀ ?_ hu hC1 hzero hone hvalues
  intro w t ht
  have h : (1 / 2 : ℝ) ≤ ((unitInterval.symm t : I) : ℝ) := by
    change 1 / 2 ≤ 1 - (t : ℝ)
    linarith
  have he : 1 - ((unitInterval.symm t : I) : ℝ) = (t : ℝ) := by
    change 1 - (1 - (t : ℝ)) = (t : ℝ)
    ring
  change (G (w, unitInterval.symm t)).val = b₁ (w, (t : ℝ))
  rw [hG₁ _ _ h, he]

end ExoticS4.KnotBar.Satellite
