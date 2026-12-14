import ExoticS4.Paper.Manifold.PreferredTransitionActualSideHarmonicSeparators
import ExoticS4.Paper.Manifold.RegularSublevelHolderBoundary
import ExoticS4.Paper.Manifold.SatellitePreferredTransitionActualSideAnnulusBoundary
import ExoticS4.Paper.Manifold.SatellitePreferredTransitionActualSideAnnulusPlanar

/-!
# Planar regular defining functions for cylinder sublevels

Exponential polar coordinates transport regular defining functions from the
target cylinder to the plane. This supplies an auxiliary regularity result for
the annuli used in X, §2.2, lines 649–656, and §2.4, lines 857–875.
-/

open Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold NNReal unitInterval

noncomputable section

namespace ExoticS4.KnotBar.Satellite

private abbrev Cylinder := Circle × ℝ
private abbrev CylinderModel := (𝓡 1).prod 𝓘(ℝ)

open private exists_signed_buffer_openEmbedding
  from ExoticS4.Paper.Manifold.PreferredTransitionActualSideHarmonicSeparators
open private exists_signed_actualSideAnnulus
  from ExoticS4.Paper.Manifold.SatellitePreferredTransitionActualSideAnnuliAssembly
open private latitudeEmbedding
  from ExoticS4.Paper.Manifold.SatellitePreferredTransitionActualSideAnnulusBoundary

private theorem interior_eq_jordanAnnulus {A C : Set ℂ} {r : ℝ}
    (hA : IsCompact A) (hint : (interior A).Nonempty) (hfront : frontier A = C ∪ Metric.sphere 0 r)
    (hC : IsJordanCurve C) (hr : 0 < r)
    (hsub : Metric.closedBall (0 : ℂ) r ⊆ filledHull C \ C)
    (hdis : Disjoint A (Metric.ball 0 r)) :
    interior A = (filledHull C \ C) \ Metric.closedBall 0 r := by
  let Ω := (filledHull C \ C) \ Metric.closedBall 0 r
  have hclosed := hA.isClosed
  have hpartition : (frontier A)ᶜ ⊆ interior A ∪ Aᶜ := by
    rw [frontier, hclosed.closure_eq, compl_sdiff, union_comm]
  have hsep : Disjoint (interior A) Aᶜ := disjoint_compl_right.mono_left interior_subset
  have houtside : IsConnected (filledHull C)ᶜ :=
    isConnected_compl_filledHull (by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two)
      hC.isCompact.isBounded
  have hfrontHull : frontier A ⊆ filledHull C := by
    rw [hfront]
    exact union_subset subset_filledHull
      (Metric.sphere_subset_closedBall.trans (hsub.trans sdiff_subset))
  have hAfill : A ⊆ filledHull C := by
    have hcover : (filledHull C)ᶜ ⊆ interior A ∪ Aᶜ :=
      (compl_subset_compl.mpr hfrontHull).trans hpartition
    rcases houtside.isPreconnected.subset_or_subset isOpen_interior hclosed.isOpen_compl hsep
      hcover with hbad | hgood
    · have hbounded := (isBounded_filledHull.mpr hC.isCompact.isBounded).union
        (hA.isBounded.subset (hbad.trans interior_subset))
      exact (NormedSpace.unbounded_univ ℝ ℂ (by simpa using hbounded)).elim
    · exact compl_subset_compl.mp hgood
  have hIO : interior A ⊆ Ω := by
    intro x hx
    have hxA := interior_subset hx
    have hxF : x ∉ frontier A := fun h ↦ h.2 hx
    rw [hfront] at hxF
    refine ⟨⟨hAfill hxA, fun h ↦ hxF (Or.inl h)⟩, ?_⟩
    rw [← Metric.ball_union_sphere]
    exact fun h ↦ h.elim (disjoint_left.mp hdis hxA) (fun hs ↦ hxF (Or.inr hs))
  have hΩcover : Ω ⊆ interior A ∪ Aᶜ := by
    apply Subset.trans ?_ hpartition
    rw [hfront]
    exact fun _ hx hf ↦ hf.elim hx.1.2 (fun hs ↦ hx.2 (Metric.sphere_subset_closedBall hs))
  have hconn := (jordanAnnulus_topology hC hr hsub).2.2.1
  exact Subset.antisymm hIO (hconn.isPreconnected.subset_left_of_subset_union
    isOpen_interior hclosed.isOpen_compl hsep hΩcover
      (hint.mono fun _ hx ↦ ⟨hIO hx, hx⟩))

private theorem interior_signedPolar_image_eq {K : Set Cylinder} {s d : ℝ} (hs : s ≠ 0)
    (hs₂ : s * s = 1) (hK : IsCompact K) (hdepth : ∀ q ∈ K, d ≤ s * q.2)
    (F : (Circle × I) ≃ₜ K) {f : Circle → Cylinder}
    (hF₀ : ∀ w, (F (w, 0)).val = f w) (hF₁ : ∀ w, (F (w, 1)).val = (w, s * d)) :
    let p : Cylinder → ℂ := fun q ↦ (signedSideAnnulusPolar s hs q : ℂ)
    let C := range (p ∘ f)
    IsJordanCurve C → Metric.closedBall (0 : ℂ) (Real.exp d) ⊆ filledHull C \ C →
    interior (p '' K) = (filledHull C \ C) \ Metric.closedBall 0 (Real.exp d) := by
  intro p C hC hsub
  let P := signedSideAnnulusPolar s hs
  have hp := isOpenEmbedding_sideAnnulusPolar P
  have hc : IsCompact (p '' K) := hK.image hp.continuous
  have hint : interior (p '' K) = p '' interior K := interior_sideAnnulusPolar_image P K
  obtain ⟨hclosure, hfrontier⟩ := sideAnnulusPolar_closure_frontier P hK F
  change closure (p '' interior K) = p '' K at hclosure
  change frontier (p '' interior K) = p '' frontier K at hfrontier
  have hopen : IsOpen (p '' interior K) := hp.isOpenMap _ isOpen_interior
  have hfront : frontier (p '' K) = p '' frontier K := by
    rw [frontier, hc.isClosed.closure_eq, hint, ← hclosure, ← hopen.frontier_eq, hfrontier]
  have hnorm (q : Cylinder) : ‖p q‖ = Real.exp (s * q.2) := by
    change ‖(P q : ℂ)‖ = _
    rw [coe_signedSideAnnulusPolar_apply, norm_smul, Circle.norm_coe, mul_one,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  have hlatitude (w : Circle) : p (w, s * d) = Real.exp d • (w : ℂ) := by
    change (P (w, s * d) : ℂ) = _
    rw [coe_signedSideAnnulusPolar_apply]
    change Real.exp (s * (s * d)) • (w : ℂ) = _
    rw [← mul_assoc, hs₂, one_mul]
  refine interior_eq_jordanAnnulus hc ?_ ?_ hC (Real.exp_pos d) hsub ?_
  · let t : I := ⟨1 / 2, by norm_num⟩
    rw [hint]
    exact ⟨p (F (1, t)).val, mem_image_of_mem p
      ((mem_interior_sideAnnulus_iff F (1, t)).mpr (by norm_num [t]))⟩
  · rw [hfront, frontier_sideAnnulus F, image_union, ← range_comp, ← range_comp]
    simp only [C, Function.comp_def, hF₀, hF₁, hlatitude, range_exp_smul_circle]
  · refine disjoint_left.mpr ?_
    rintro z ⟨q, hq, rfl⟩ hz
    rw [mem_ball_zero_iff, hnorm, Real.exp_lt_exp] at hz
    exact hz.not_ge (hdepth q hq)

private theorem hasC2HolderBoundary_of_planar_regularDefiningFunction {Ω : Set ℂ}
    (hlocal : ∀ z ∈ frontier Ω, ∃ g : ℂ → ℝ, ContDiffAt ℝ ∞ g z ∧ g z = 0 ∧
      fderiv ℝ g z ≠ 0 ∧ ∀ᶠ w in 𝓝 z, w ∈ Ω ↔ g w < 0)
    {α : ℝ≥0} (hα : α ≤ 1) :
    (Complex.orthonormalBasisOneI.repr.symm ⁻¹' Ω).HasC2HolderBoundary α := by
  let e := Complex.orthonormalBasisOneI.repr.symm
  apply hasC2HolderBoundary_of_locally_regular_sublevel hα
  intro z hz
  have hprefront : e ⁻¹' frontier Ω = frontier (e ⁻¹' Ω) :=
    e.toHomeomorph.isOpenMap.preimage_frontier_eq_frontier_preimage e.continuous Ω
  have hz' : e z ∈ frontier Ω := by
    change z ∈ e ⁻¹' frontier Ω
    rwa [hprefront]
  obtain ⟨g, hg, hg₀, hg', hlt⟩ := hlocal (e z) hz'
  have he : ContDiffAt ℝ ∞ e z := e.toContinuousLinearEquiv.contDiff.contDiffAt
  refine ⟨g ∘ e, hg.comp z he, hg₀, ?_, e.continuous.continuousAt.eventually hlt⟩
  intro hzero
  have hcomp : HasFDerivAt (g ∘ e)
      ((fderiv ℝ g (e z)).comp e.toContinuousLinearEquiv.toContinuousLinearMap) z :=
    (hg.differentiableAt (by simp)).hasFDerivAt.comp z e.toContinuousLinearEquiv.hasFDerivAt
  rw [hcomp.fderiv] at hzero
  apply hg'
  ext t
  have h := DFunLike.congr_fun hzero (e.symm t)
  simpa using h

/-- Given an open embedding of the preferred transition cuff buffer fixing its
zero circle and smooth embedded parametrizations of its two outer levels at
depths `±R`, there is a selected latitude on each side. In signed exponential
polar coordinates its round disk lies in the bounded complementary component of
the corresponding outer Jordan curve. The planar annulus between the two curves
has `C^{2,α}` boundary in orthonormal real coordinates for every `α ≤ 1`.
This regularity result supports the annular constructions in X, §2.2,
lines 649–656, and §2.4, lines 857–875. -/
theorem exists_preferredTransition_actualSideAnnuli_planarRegularBoundary
    {L R : ℝ} (hR : 0 < R) (hRL : R < L)
    {E : preferredTransitionCuffBuffer L → Cylinder} (hE : IsOpenEmbedding E)
    (hE₀ : ∀ (w : Circle) (h₀ : |(0 : ℝ)| < L), E ⟨(w, 0), h₀⟩ = (w, 0))
    (hSmooth : ∀ s : ℝ, s = 1 ∨ s = -1 →
      ∃ f : SmoothEmbedding (𝓡 1) CylinderModel ∞ Circle Cylinder,
        ∀ w, f w = preferredTransitionCuffCoordinates E (w, s * R)) :
    let P := preferredTransitionCuffCoordinates E
    ∃ orientation d : ℝ, (orientation = 1 ∨ orientation = -1) ∧ 0 < d ∧
      (∀ w : Circle, (w, orientation * (-d)) ∈ P '' Prod.snd ⁻¹' Ioo (-R) 0) ∧
      (∀ w : Circle, (w, orientation * d) ∈ P '' Prod.snd ⁻¹' Ioo 0 R) ∧
      ∀ s : ℝ, (s = 1 ∨ s = -1) →
        let C := range (fun w : Circle ↦
          let p := P (w, s * R)
          Real.exp ((s * orientation) * p.2) • (p.1 : ℂ))
        let r := Real.exp d
        let Ω := (filledHull C \ C) \ Metric.closedBall (0 : ℂ) r
        IsJordanCurve C ∧ Metric.closedBall (0 : ℂ) r ⊆ filledHull C \ C ∧
          ∀ α : ℝ≥0, α ≤ 1 →
            (Complex.orthonormalBasisOneI.repr.symm ⁻¹' Ω).HasC2HolderBoundary α := by
  obtain ⟨orientation, d, horientation, hd, hlower, hupper, hl, hu, hneg, hpos⟩ :=
    exists_preferredTransition_actualSideLatitudes hR hRL hE hE₀
  refine ⟨orientation, d, horientation, hd, hlower, hupper, fun s hs ↦ ?_⟩
  have ho (w : Circle) : d < (s * orientation) * (preferredTransitionCuffCoordinates E
      (w, s * R)).2 := by
    rcases hs with rfl | rfl
    · simpa only [one_mul] using hu w
    · simpa only [neg_one_mul, neg_mul, one_mul, neg_neg] using neg_lt_neg (hl w)
  obtain ⟨K, hK, -, hdepth, F, hF₀, hF₁⟩ :=
    exists_signed_actualSideAnnulus hR hRL hd hs horientation hE hE₀ hneg hpos ho
  obtain ⟨f, hf⟩ := hSmooth s hs
  obtain ⟨J, a, hJ, hJa, hJ₀, hJpos, hJout⟩ :=
    exists_signed_buffer_openEmbedding hR hRL hs horientation hE hE₀ hneg hpos
  have hJa' (w : Circle) : d < (J (w, a)).2 := hJout w ▸ ho w
  have hs₀ : s * orientation ≠ 0 := by
    rcases hs with rfl | rfl <;> rcases horientation with rfl | rfl <;> norm_num
  have hs₂ : (s * orientation) * (s * orientation) = 1 := by
    rcases hs with rfl | rfl <;> rcases horientation with rfl | rfl <;> norm_num
  let polar := signedSideAnnulusPolar (s * orientation) hs₀
  let p : Cylinder → ℂ := fun q ↦ (polar q : ℂ)
  let C := range (p ∘
    (fun w : Circle ↦ preferredTransitionCuffCoordinates E (w, s * R)))
  have hcurve : range (fun w : Circle ↦ Real.exp (J (w, a)).2 • ((J (w, a)).1 : ℂ)) = C := by
    congr 1
    funext w
    rw [hJout]
    rfl
  obtain ⟨hC, hsub⟩ := hcurve ▸ preferredTransition_planar_outerCurve hJ hJ₀ hJpos hJa hJa'
  obtain ⟨_, ρ, _, hρK, hρfront, hρreg, -⟩ :=
    exists_sideAnnulus_smoothBoundaryDepth F f (latitudeEmbedding ((s * orientation) * d))
      (fun w ↦ (hF₀ w).trans (hf w).symm) hF₁
  have hΩ := interior_signedPolar_image_eq hs₀ hs₂ hK hdepth F hF₀ hF₁ hC hsub
  let Ω := (filledHull C \ C) \ closedBall (0 : ℂ) (Real.exp d)
  change interior (p '' K) = Ω at hΩ
  refine ⟨hC, hsub, fun α hα ↦
    hasC2HolderBoundary_of_planar_regularDefiningFunction (Ω := Ω) ?_ hα⟩
  rw [← hΩ, interior_sideAnnulusPolar_image polar K]
  refine exists_planar_regularDefiningFunction polar hK hρK hρfront fun q hq ↦ ?_
  have hq₀ : q ∈ ρ ⁻¹' ({0} : Set ℝ) := hρfront.symm ▸ hq
  exact ContinuousLinearMap.surjective_iff_ne_zero.mp (isRegularPoint_iff.mp (hρreg q hq₀))

end ExoticS4.KnotBar.Satellite
