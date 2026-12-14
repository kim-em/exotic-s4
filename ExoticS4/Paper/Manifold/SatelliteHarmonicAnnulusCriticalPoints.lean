import ExoticS4.Lib.Analysis.HarmonicAnnularContourWinding
import ExoticS4.Paper.Manifold.SatellitePlanarAnnulusContours
import TauCeti.Topology.Closure

/-!
# No critical points for the harmonic separator of a collared planar annulus

With ambient `C¹` regularity on the closed annulus, the two transverse Hopf
signs compare the windings of the holomorphic complex partial on interior
Jordan contours. The critical-point count then vanishes (X, §2.2, lines
652–656, and §2.4, lines 864–883).
-/

open Function InnerProductSpace Metric Set TauCeti TauCeti.Contour Topology
open scoped ContDiff unitInterval

namespace ExoticS4.KnotBar.Satellite

/-- Given a homeomorphism `F` from `Circle × I` onto `closure U` identifying `U` with the
annulus between its two boundary Jordan curves, with `F(·, 1)` the positively parametrized
circle of radius `R > 0`, `0 ∉ closure U`, two smooth global planar bicollars `b₀`, `b₁`
matching `F` near the boundary levels, and a harmonic function `u` on `U` that is continuous
and differentiable on `closure U` with continuous Fréchet derivative, taking values `0` on
`F(·, 0)`, `1` on `F(·, 1)`, and in `(0, 1)` on `U`, its Fréchet derivative is nonzero
throughout `closure U` (Paper X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem harmonicSeparator_fderiv_ne_zero_of_planarBicollars
    {U : Set ℂ} {u : ℂ → ℝ} (F : (Circle × I) ≃ₜ closure U) {R r : ℝ} (hR : 0 < R)
    (hU : U = (filledHull (planarAnnulusLevel F 0) \ planarAnnulusLevel F 0) \
      filledHull (planarAnnulusLevel F 1))
    (hsub : filledHull (planarAnnulusLevel F 1) ⊆
      filledHull (planarAnnulusLevel F 0) \ planarAnnulusLevel F 0)
    (hUc : IsPreconnected U) (hround : ∀ w : Circle, (F (w, 1)).val = (R : ℂ) * (w : ℂ))
    (havoid : (0 : ℂ) ∉ closure U)
    (b₀ b₁ : PlanarBicollar) (hs₀ : b₀.source = univ) (hs₁ : b₁.source = univ)
    (hside₀ : ∀ z ∈ b₀.target, z ∈ closure U ↔ 0 ≤ (b₀.symm z).2)
    (hside₁ : ∀ z ∈ b₁.target, z ∈ closure U ↔ 0 ≤ (b₁.symm z).2)
    (hr : 0 < r)
    (hF₀ : ∀ w (s : I), (s : ℝ) ≤ r → (F (w, s)).val = b₀ (w, (s : ℝ)))
    (hF₁ : ∀ w (s : I), (s : ℝ) ≤ r → (F (w, unitInterval.symm s)).val = b₁ (w, (s : ℝ)))
    (hu : HarmonicOnNhd u U) (hc : ContinuousOn u (closure U))
    (hd : ∀ z ∈ closure U, DifferentiableAt ℝ u z)
    (hdc : ContinuousOn (fderiv ℝ u) (closure U))
    (hzero : ∀ w : Circle, u (F (w, 0)).val = 0)
    (hone : ∀ w : Circle, u (F (w, 1)).val = 1)
    (hvalues : MapsTo u U (Ioo 0 1)) :
    ∀ z ∈ closure U, fderiv ℝ u z ≠ 0 := by
  let C := planarAnnulusLevel F
  have hC (s : I) : IsJordanCurve (C s) := by
    have he := (IsEmbedding.subtypeVal.comp F.isEmbedding).comp (isEmbedding_prodMkLeft s)
    exact (isJordanCurve_sphere (0 : ℂ) one_pos).of_homeomorph
      (Circle.homeomorphSphere.symm.trans he.toHomeomorph)
  have hUreg : interior (closure U) = U := by
    rw [hU, (hC 0).isClosed.isOpen_filledHull_sdiff.closure_sdiff_of_isClosed
      (hC 1).isClosed.isClosed_filledHull hsub, (hC 0).closure_filledHull_sdiff]
    rw [sdiff_eq, interior_inter, (hC 0).interior_filledHull, interior_compl,
      (hC 1).interior_filledHull, (hC 1).closure_filledHull_sdiff]
    rfl
  let H : C(I × I, ℂ) := ⟨fun p ↦ (F (unitToCircle p.2, p.1)).val, by fun_prop⟩
  have hH (s : I) : H (s, 0) = H (s, 1) := by
    change (F (unitToCircle 0, s)).val = (F (unitToCircle 1, s)).val
    rw [unitToCircle_zero, unitToCircle_one]
  have hHr (t : I) : H (1, t) = (R : ℂ) * (unitToCircle t : ℂ) := hround _
  let B (b : PlanarBicollar) (p : ℝ × I) := planarBicollarContourMap b (p.1, p.2)
  let D (b : PlanarBicollar) (p : ℝ × I) :=
    fderiv ℝ (planarBicollarContourMap b) (p.1, p.2) (1, 0)
  have hparam : Continuous (fun p : ℝ × I ↦ (p.1, (p.2 : ℝ))) :=
    continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)
  have hB (b : PlanarBicollar) (hs : b.source = univ) : Continuous (B b) :=
    (contDiff_planarBicollarContourMap b hs).continuous.comp hparam
  have hD (b : PlanarBicollar) (hs : b.source = univ) : Continuous (D b) :=
    (((contDiff_planarBicollarContourMap b hs).continuous_fderiv (by simp)).comp hparam)
      |>.clm_apply continuous_const
  have heq₀ (s t : I) (h : (s : ℝ) ≤ r) : (F (unitToCircle t, s)).val = B b₀ (s, t) := by
    simpa only [B, planarBicollarContourMap, unitToCircle_apply] using hF₀ (unitToCircle t) s h
  have heq₁ (s t : I) (h : (s : ℝ) ≤ r) :
      (F (unitToCircle t, unitInterval.symm s)).val = B b₁ (s, t) := by
    simpa only [B, planarBicollarContourMap, unitToCircle_apply] using hF₁ (unitToCircle t) s h
  have hb₀ (w : Circle) : (F (w, 0)).val = b₀ (w, 0) := hF₀ w 0 hr.le
  have hb₁ (w : Circle) : (F (w, 1)).val = b₁ (w, 0) := by
    simpa only [unitInterval.symm_zero, (show ((0 : I) : ℝ) = 0 from rfl)] using hF₁ w 0 hr.le
  have hreg₀ (t : I) : 0 < fderiv ℝ u (F (unitToCircle t, 0)).val (D b₀ (0, t)) := by
    change 0 < fderiv ℝ u (F (unitToCircle t, 0)).val
      (fderiv ℝ (planarBicollarContourMap b₀) (0, (t : ℝ)) (1, 0))
    rw [planarBicollarContourMap_transverse b₀ hs₀, hb₀]
    have hp := (F (unitToCircle t, 0)).property
    rw [hb₀] at hp
    apply planarBicollar_harmonicSeparator_inwardDerivative_pos b₀ hs₀ hside₀
    · exact hUreg.symm ▸ hu
    · simpa only [hUreg] using hc
    · exact hd _ hp
    · rw [← hb₀]
      exact hzero _
    · exact fun z hz ↦ (hvalues (hUreg ▸ hz)).1
  have hreg₁ (t : I) : fderiv ℝ u (F (unitToCircle t, 1)).val (D b₁ (0, t)) < 0 := by
    change fderiv ℝ u (F (unitToCircle t, 1)).val
      (fderiv ℝ (planarBicollarContourMap b₁) (0, (t : ℝ)) (1, 0)) < 0
    rw [planarBicollarContourMap_transverse b₁ hs₁, hb₁]
    have hp := (F (unitToCircle t, 1)).property
    rw [hb₁] at hp
    apply planarBicollar_harmonicSeparator_inwardDerivative_neg b₁ hs₁ hside₁
    · exact hUreg.symm ▸ hu
    · simpa only [hUreg] using hc
    · exact hd _ hp
    · rw [← hb₁]
      exact hone _
    · exact fun z hz ↦ (hvalues (hUreg ▸ hz)).2
  have hInterior : ∀ z ∈ U, fderiv ℝ u z ≠ 0 := by
    refine harmonicSeparator_fderiv_ne_zero_of_boundary_collars F hU hsub hUc unitToCircle
      (unitToCircle_zero.trans unitToCircle_one.symm) unitToCircle_surjective hu hdc
      (hB b₀ hs₀) (hB b₁ hs₁) (hD b₀ hs₀) (hD b₁ hs₁) hr
      (fun t s _ ↦ hasDerivAt_planarBicollarContourMap b₀ hs₀ s t)
      (fun t s _ ↦ hasDerivAt_planarBicollarContourMap b₁ hs₁ s t)
      heq₀ heq₁ hreg₀ hreg₁ ?_
    intro s _ hsr
    let γ₀ (t : ℝ) := planarBicollarContourMap b₀ (s, t)
    let γ₁ (t : ℝ) := planarBicollarContourMap b₁ (s, t)
    have he₀ (t : I) : γ₀ t = H (s, t) := (heq₀ s t hsr).symm
    have he₁ (t : I) : γ₁ t = H (unitInterval.symm s, t) := (heq₁ s t hsr).symm
    obtain ⟨hp₀, hi₀⟩ := planarBicollarContourMap_isPiecewiseC1On_injOn b₀ hs₀ s
    obtain ⟨hp₁, hi₁⟩ := planarBicollarContourMap_isPiecewiseC1On_injOn b₁ hs₁ s
    have hHnz (p : I × I) : H p ≠ 0 := fun h ↦ havoid
      (h ▸ (F (unitToCircle p.2, p.1)).property)
    exact ⟨γ₀, γ₁, he₀, he₁, hp₀, hp₁, hi₀, hi₁,
      jordanSign_eq_one_of_roundAnnulusBoundary H hH hHnz hR hHr he₀ hp₀ hi₀,
      jordanSign_eq_one_of_roundAnnulusBoundary H hH hHnz hR hHr he₁ hp₁ hi₁⟩
  intro z hz
  obtain ⟨⟨w, s⟩, hws⟩ := F.surjective ⟨z, hz⟩
  have hwz : (F (w, s)).val = z := congrArg Subtype.val hws
  rw [← hwz]
  obtain ⟨t, rfl⟩ := unitToCircle_surjective w
  rcases s.property.1.eq_or_lt with h₀ | h₀
  · have hs : s = 0 := Subtype.ext h₀.symm
    exact hs ▸ fun h ↦ (hreg₀ t).ne' (by simp [h])
  rcases s.property.2.eq_or_lt with h₁ | h₁
  · have hs : s = 1 := Subtype.ext h₁
    exact hs ▸ fun h ↦ (hreg₁ t).ne (by simp [h])
  exact hInterior _ ((planarAnnulusLevel_mem_iff F hU hsub (unitToCircle t) s).mpr ⟨h₀, h₁⟩)

end ExoticS4.KnotBar.Satellite
