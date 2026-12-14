import ExoticS4.Paper.Manifold.SatellitePlanarRegularDepthFlow
import ExoticS4.Paper.Manifold.SatellitePreferredTransitionActualSideHarmonicCriticalPoints

/-!
# Smooth products from harmonic separators of fixed side annuli

The harmonic separator in the signed polar plane gives a smooth product with
the prescribed outer curve and horizontal latitude of the same closed annulus
(X, §2.2, lines 652–656, and §2.4, lines 864–883).
-/

open Function InnerProductSpace Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold unitInterval

noncomputable section

namespace ExoticS4.KnotBar.Satellite

open private latitudeEmbedding from
  ExoticS4.Paper.Manifold.SatellitePreferredTransitionActualSideAnnulusBoundary
open private planarCollar planarCollar_source planarCollar_apply from
  ExoticS4.Paper.Manifold.SatellitePlanarSideAnnulusCollars
open private harmonicSeparator_fderiv_ne_zero_of_roundInnerBoundary from
  ExoticS4.Paper.Manifold.SatellitePreferredTransitionActualSideHarmonicCriticalPoints

private abbrev Cylinder := Circle × ℝ
private abbrev CylinderModel := (𝓡 1).prod 𝓘(ℝ)
private abbrev CylinderEmbedding := SmoothEmbedding (𝓡 1) CylinderModel ∞ Circle Cylinder

private theorem harmonicSeparator_positivePlanarInwardDerivatives
    {K : Set Cylinder} {a : ℝ} (ha : a ≠ 0) {f g : Circle → Cylinder} {u : ℂ → ℝ} :
    let p := sideAnnulusPolar a
    let A := p '' K
    HarmonicOnNhd u (interior A) → (∀ z ∈ closure (interior A), ContDiffAt ℝ 1 u z) →
    closure (interior A) = A → MapsTo u (interior A) (Ioo 0 1) →
    (∀ w, u (p (f w)) = 0) → (∀ w, u (p (g w)) = 1) →
      HasPositivePlanarInwardDerivatives K f g p (fderiv ℝ u) := by
  intro p A hu hC1 hcl hvalues hzero hone b hs hb hside i w
  let c := planarCollar ha (s := 1) one_ne_zero (b i)
  have hcs : c.source = univ := planarCollar_source ha one_ne_zero (b i) (hs i)
  have hc (v : Circle) (t : ℝ) : c (v, t) = p (b i (v, t)) := by
    simpa only [one_mul] using planarCollar_apply ha one_ne_zero (b i) v t
  have hcK (z : ℂ) (hz : z ∈ c.target) : z ∈ A ↔ 0 ≤ (c.symm z).2 := by
    let q := c.symm z
    have hq : c (q.1, q.2) = z := c.right_inv hz
    have hsrc : q ∈ (b i).source := hs i ▸ mem_univ q
    have hbi : (b i).symm (b i q) = q := (b i).left_inv hsrc
    calc
      z ∈ A ↔ p (b i q) ∈ A := by rw [← hc q.1 q.2, hq]
      _ ↔ b i q ∈ K := (sideAnnulusPolar_isOpenEmbedding ha).injective.mem_set_image
      _ ↔ 0 ≤ q.2 := by rw [hside _ _ ((b i).map_source hsrc), hbi]
  have hz : c (w, 0) ∈ closure (interior A) := by
    rw [hcl, hcK _ (c.map_source (hcs ▸ mem_univ _))]
    have he : c.symm (c (w, 0)) = (w, 0) := c.left_inv (hcs ▸ mem_univ _)
    rw [he]
  have hcont : ContinuousOn u (closure (interior A)) :=
    fun z hz ↦ (hC1 z hz).continuousAt.continuousWithinAt
  have hdiff := (hC1 _ hz).differentiableAt one_ne_zero
  cases i
  · have h := planarBicollar_harmonicSeparator_inwardDerivative_pos c hcs hcK w hu hcont hdiff
      (by rw [hc, hb]; exact hzero w) (fun z hz ↦ (hvalues hz).1)
    simpa only [hc, Bool.false_eq_true, ite_false] using h
  · have h := planarBicollar_harmonicSeparator_inwardDerivative_neg c hcs hcK w hu hcont hdiff
      (by rw [hc, hb]; exact hone w) (fun z hz ↦ (hvalues hz).2)
    simpa only [hc, ite_true] using neg_pos.mpr h

/-- Given a closed annulus `K ⊆ Circle × ℝ` with a homeomorphism `F : Circle × I ≃ₜ K`,
a smooth parametrization `f` of its outer boundary `w ↦ F (w, 0)`, a nonzero scaling `a`,
a horizontal inner latitude `w ↦ (w, a⁻¹ * d)` with signed depth bound `d ≤ a * q.2` on `K`,
and a harmonic separator `u` on the signed polar interior `Ω` that is ambiently `C¹` on
`closure Ω`, vanishes on the outer curve `C`, equals `1` on `sphere 0 (exp d)`, and maps `Ω`
into `(0, 1)`, there exists a smooth embedding `P : Circle × I → Circle × ℝ` with image `K`
agreeing pointwise with `F` on both boundary components
(Paper X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem exists_sideAnnulus_smoothProduct_of_harmonicSeparator
    {K : Set Cylinder} (F : (Circle × I) ≃ₜ K) (f : CylinderEmbedding)
    (hf : ∀ w, (F (w, 0)).val = f w) {a d : ℝ} (ha : a ≠ 0)
    (hdepth : ∀ q ∈ K, d ≤ a * q.2) (hF₁ : ∀ w, (F (w, 1)).val = (w, a⁻¹ * d))
    (u : ℂ → ℝ) :
    let C := range (fun w : Circle ↦ sideAnnulusPolar a (F (w, 0)).val)
    let r := Real.exp d
    let Ω := (filledHull C \ C) \ closedBall (0 : ℂ) r
    HarmonicOnNhd u Ω → (∀ z ∈ closure Ω, ContDiffAt ℝ 1 u z) →
    EqOn u (fun _ ↦ 0) C → EqOn u (fun _ ↦ 1) (sphere (0 : ℂ) r) →
    MapsTo u Ω (Ioo 0 1) →
    ∃ P : SmoothEmbedding ((𝓡 1).prod (𝓡∂ 1)) CylinderModel ∞ (Circle × I) Cylinder,
      range P = K ∧ (∀ w, P (w, 0) = (F (w, 0)).val) ∧ ∀ w, P (w, 1) = (F (w, 1)).val := by
  intro C r Ω hu hC1 hzero hone hvalues
  let p := sideAnnulusPolar a
  let A := p '' K
  let g := latitudeEmbedding (a⁻¹ * d)
  have hg (w : Circle) : (F (w, 1)).val = g w := hF₁ w
  obtain ⟨G, b₀, b₁, hb₀, hb₁, hside₀, hside₁, hphase₀, hphase₁, hG₀, hG₁⟩ :=
    exists_planarSideAnnulus_collarProduct F f g hf hg ha
  obtain ⟨hC, hsub, hA, hΩ, hcl, -⟩ := planarSideAnnulus_region F ha hdepth hF₁
    ((b₁.toOpenPartialHomeomorph.isOpenEmbedding hb₁) : IsOpenEmbedding (fun q ↦ b₁ q))
    hside₁ (fun w ↦ (hphase₁ w).trans (congrArg p (hg w).symm))
  have hround (w : Circle) : p (g w) = (r : ℂ) * (w : ℂ) := by
    change Real.exp (a * (a⁻¹ * d)) • (w : ℂ) = _
    rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul]
    rfl
  let Q := G.trans (Homeomorph.setCongr hA)
  have hQ₀ (w : Circle) : (Q (w, 0)).val = p (F (w, 0)).val := by
    change (G (w, 0)).val = _
    rw [hG₀ w 0 (by norm_num), hf]
    exact hphase₀ w
  have hQ₁ (w : Circle) : (Q (w, 1)).val = (r : ℂ) * (w : ℂ) := by
    change (G (w, 1)).val = _
    rw [hG₁ w 1 (by norm_num)]
    change b₁ (w, 1 - 1) = _
    rw [sub_self, hphase₁, ← hround]
  have hGsymm (w : Circle) (s : I) (hs : (s : ℝ) ≤ 1 / 4) :
      (Q (w, unitInterval.symm s)).val = b₁ (w, (s : ℝ)) := by
    have h : 1 / 2 ≤ ((unitInterval.symm s : I) : ℝ) := by
      change 1 / 2 ≤ 1 - (s : ℝ)
      linarith
    change (G (w, unitInterval.symm s)).val = _
    rw [hG₁ _ _ h]
    change b₁ (w, 1 - (1 - (s : ℝ))) = _
    rw [sub_sub_cancel]
  have hregular := harmonicSeparator_fderiv_ne_zero_of_roundInnerBoundary hC (Real.exp_pos _) hsub
    Q (by simp only [hQ₀, p]) hQ₁ b₀ b₁ hb₀ hb₁
    (fun w t ↦ hA ▸ hside₀ w t) (fun w t ↦ hA ▸ hside₁ w t)
    (show (0 : ℝ) < 1 / 4 by norm_num) hG₀ hGsymm hu hC1 hzero hone hvalues
  have hfzero (w : Circle) : u (p (f w)) = 0 := by
    rw [← hf]
    exact hzero (mem_range_self w)
  have hgone (w : Circle) : u (p (g w)) = 1 := by
    apply hone
    rw [hround, mem_sphere_zero_iff_norm, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, Circle.norm_coe, mul_one]
  have hopen := sideAnnulusPolar_isOpenEmbedding ha
  have himage : p '' interior K = interior A := by
    apply (hopen.isOpenMap.image_interior_subset K).antisymm
    intro z hz
    obtain ⟨q, _, rfl⟩ := interior_subset hz
    refine ⟨q, ?_, rfl⟩
    have hpre : p ⁻¹' interior A = interior K := by
      rw [hopen.isOpenMap.preimage_interior_eq_interior_preimage hopen.continuous,
        hopen.injective.preimage_image]
    exact hpre ▸ hz
  have hpositive := harmonicSeparator_positivePlanarInwardDerivatives (K := K) ha
    (hΩ.symm ▸ hu) (hΩ.symm ▸ hC1) hcl (hΩ.symm ▸ hvalues) hfzero hgone
  have he : p '' interior K = Ω := himage.trans hΩ
  obtain ⟨P, hP, hP₀, hP₁⟩ := exists_sideAnnulus_smoothProduct_of_planarDifferential F f g hf hg
    a ha u (fderiv ℝ u) (he.symm ▸ fun z hz ↦ (hC1 z hz).continuousAt.continuousWithinAt)
    (he.symm ▸ fun z hz ↦ (HarmonicAt.analyticAt (hu z hz)).contDiffAt.contDiffWithinAt)
    (he.symm ▸ hvalues) (he.symm ▸ fun z hz ↦ hregular z (subset_closure hz))
    hfzero hgone
    (he.symm ▸ fun z hz ↦ ((hC1 z hz).continuousAt_fderiv one_ne_zero).continuousWithinAt)
    (fun _ _ ↦ rfl) hpositive
  exact ⟨P, hP, fun w ↦ (hP₀ w).trans (hf w).symm, fun w ↦ (hP₁ w).trans (hg w).symm⟩

end ExoticS4.KnotBar.Satellite
