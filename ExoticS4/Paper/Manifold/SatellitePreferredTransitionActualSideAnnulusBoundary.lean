import ExoticS4.Paper.Manifold.SatelliteCylinderNormalBicollar
import ExoticS4.Paper.Manifold.SatellitePreferredTransitionBoundaryDepth
import ExoticS4.Paper.Manifold.SatelliteSideAnnulusBoundary
import ExoticS4.Paper.Manifold.SatellitePreferredTransitionActualSideAnnuliAssembly
import TauCeti.Geometry.Manifold.RegularValue

/-!
# Smooth boundaries of the two side annuli

Inward collars of the two boundary circles of each compact topological annulus
give a smooth defining function and a smooth depth function on the target
cylinder. The construction is applied to the two side annuli associated with
the external circle in the knot bar (Paper X, §2.2, lines 649–656, and §2.4,
lines 857–875).
-/

open Function Manifold Set TauCeti Topology
open scoped unitInterval ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite

private abbrev Cylinder := Circle × ℝ
private abbrev CylinderModel := (𝓡 1).prod 𝓘(ℝ)
private abbrev CylinderEmbedding := SmoothEmbedding (𝓡 1) CylinderModel ∞ Circle Cylinder
private abbrev Bicollar := PartialDiffeomorph CylinderModel CylinderModel Cylinder Cylinder ∞
private abbrev CylinderDepth := C^∞⟮CylinderModel, Cylinder; 𝓘(ℝ), ℝ⟯

private theorem exists_inward_sideAnnulus_bicollar
    {K : Set Cylinder} (F : (Circle × I) ≃ₜ K)
    (f : CylinderEmbedding) {D U : Set Cylinder} (hU : IsOpen U)
    (hfU : range f ⊆ U) (hUD : Disjoint U D)
    (hfront : frontier K = range f ∪ D) :
    ∃ b : Bicollar, b.source = univ ∧ b.target ⊆ U ∧
      (∀ w, b (w, 0) = f w) ∧ ∀ x ∈ b.target, x ∈ K ↔ 0 ≤ (b.symm x).2 := by
  obtain ⟨b, hs, ht, hzero⟩ := exists_preferredTransition_normalBicollar f hU hfU
  have hb : IsOpenEmbedding b := b.toOpenPartialHomeomorph.isOpenEmbedding hs
  have hbtarget (q : Cylinder) : b q ∈ b.target := b.map_source (hs ▸ mem_univ q)
  have hf' (q : Cylinder) : b q ∈ frontier K ↔ q.2 = 0 := by
    rw [hfront]
    constructor
    · rintro (⟨w, hw⟩ | hD)
      · exact congrArg Prod.snd (hb.injective (hw.symm.trans (hzero w).symm))
      · exact (disjoint_left.mp hUD (ht (hbtarget q)) hD).elim
    · intro h
      exact Or.inl ⟨q.1, (hzero q.1).symm.trans (congrArg b (Prod.ext rfl h.symm))⟩
  obtain ⟨c, hcs, hct, hc0, hcK⟩ :=
    exists_preferredTransition_inwardBicollar b hs (sideAnnulus_bicollar_side F hb hf')
  exact ⟨c, hcs, hct ▸ ht, fun w ↦ (hc0 w).trans (hzero w), hcK⟩

/-- Given a homeomorphism `F : (Circle × I) ≃ₜ K` onto `K ⊆ Circle × ℝ` and smooth embeddings
`f`, `g` agreeing with `F (·, 0)` and `F (·, 1)`, there exist disjoint smooth bicollars of `f`
and `g` whose normal coordinate is nonnegative on `K` (for the side annuli associated with the
external circle in Paper X, §2.4, lines 868–875). -/
theorem exists_sideAnnulus_inwardBicollars
    {K : Set Cylinder} (F : (Circle × I) ≃ₜ K) (f g : CylinderEmbedding)
    (hf : ∀ w, (F (w, 0)).val = f w) (hg : ∀ w, (F (w, 1)).val = g w) :
    ∃ b₀ b₁ : Bicollar, b₀.source = univ ∧ b₁.source = univ ∧
      Disjoint b₀.target b₁.target ∧ (∀ w, b₀ (w, 0) = f w) ∧
      (∀ w, b₁ (w, 0) = g w) ∧
      (∀ x ∈ b₀.target, x ∈ K ↔ 0 ≤ (b₀.symm x).2) ∧
      ∀ x ∈ b₁.target, x ∈ K ↔ 0 ≤ (b₁.symm x).2 := by
  have hdis : Disjoint (range f) (range g) := by
    apply disjoint_left.mpr
    rintro _ ⟨w, rfl⟩ ⟨z, hz⟩
    have he := F.injective (Subtype.ext ((hf w).trans (hz.symm.trans (hg z).symm)))
    exact zero_ne_one (congrArg Prod.snd he)
  have hfront : frontier K = range f ∪ range g := by
    simpa only [hf, hg] using frontier_sideAnnulus F
  obtain ⟨U, V, hU, hV, hfU, hgV, hUV⟩ := SeparatedNhds.of_isCompact_isCompact
    (isCompact_range f.contMDiff.continuous) (isCompact_range g.contMDiff.continuous) hdis
  obtain ⟨b₀, hs₀, ht₀, hz₀, hK₀⟩ := exists_inward_sideAnnulus_bicollar F f hU hfU
    (hUV.mono_right hgV) hfront
  obtain ⟨b₁, hs₁, ht₁, hz₁, hK₁⟩ := exists_inward_sideAnnulus_bicollar F g hV hgV
    (hUV.symm.mono_right hfU) (hfront.trans (union_comm _ _))
  exact ⟨b₀, b₁, hs₀, hs₁, hUV.mono ht₀ ht₁, hz₀, hz₁, hK₀, hK₁⟩

private def latitudeEmbedding (a : ℝ) : CylinderEmbedding := by
  let g (w : Circle) : Cylinder := (w, a)
  have hg : ContMDiff (𝓡 1) CylinderModel ∞ g :=
    contMDiff_id.prodMk contMDiff_const
  refine .ofIsSmoothEmbedding g ⟨hg.isImmersion_of_injective_mfderiv (by simp) ?_,
    IsEmbedding.of_leftInverse (f := Prod.fst) (fun _ ↦ rfl) continuous_fst hg.continuous⟩
  intro w v v' hv
  change mfderiv (𝓡 1) CylinderModel (fun z : Circle ↦ (id z, a)) w v =
    mfderiv (𝓡 1) CylinderModel (fun z : Circle ↦ (id z, a)) w v' at hv
  rw [mfderiv_prodMk (I' := 𝓡 1) (I'' := 𝓘(ℝ)) mdifferentiableAt_id mdifferentiableAt_const,
    mfderiv_id] at hv
  exact congrArg Prod.fst hv

/-- Given a homeomorphism `F : (Circle × I) ≃ₜ K` onto `K ⊆ Circle × ℝ` and smooth embeddings
`f`, `g` agreeing with `F (·, 0)` and `F (·, 1)`, there exist a smooth depth function taking values
`0` on `f`, `1` on `g`, and values in `(0, 1)` on `interior K`, and a smooth defining function `ρ`
with `K = ρ ⁻¹' Iic 0`, `ρ ⁻¹' {0} = frontier K`, and `0` as a regular value, both with nonzero
differential on a common open neighborhood of `frontier K` (for the side annuli associated with the
external circle in Paper X, §2.4, lines 868–875). -/
theorem exists_sideAnnulus_smoothBoundaryDepth
    {K : Set Cylinder} (F : (Circle × I) ≃ₜ K) (f g : CylinderEmbedding)
    (hf : ∀ w, (F (w, 0)).val = f w) (hg : ∀ w, (F (w, 1)).val = g w) :
    ∃ (depth ρ : CylinderDepth) (U : Set Cylinder),
      K = ρ ⁻¹' Iic 0 ∧ ρ ⁻¹' {0} = frontier K ∧
      IsRegularValue CylinderModel 𝓘(ℝ) ρ 0 ∧ IsOpen U ∧ frontier K ⊆ U ∧
      (∀ w, depth (f w) = 0) ∧ (∀ w, depth (g w) = 1) ∧
      MapsTo depth (interior K) (Ioo 0 1) ∧
      ∀ x ∈ U, mfderiv CylinderModel 𝓘(ℝ) depth x ≠ 0 ∧
        mfderiv CylinderModel 𝓘(ℝ) ρ x ≠ 0 := by
  obtain ⟨b₀, b₁, hs₀, hs₁, hdis, hz₀, hz₁, hK₀, hK₁⟩ :=
    exists_sideAnnulus_inwardBicollars F f g hf hg
  let c (i : Bool) : Bicollar := if i then b₁ else b₀
  have hs (i : Bool) (w : Circle) : (w, (0 : ℝ)) ∈ (c i).source := by
    cases i <;> simp [c, hs₀, hs₁]
  have hside (i : Bool) (x : Cylinder) (hx : x ∈ (c i).target) :
      x ∈ K ↔ 0 ≤ ((c i).symm x).2 := by
    cases i
    · exact hK₀ x hx
    · exact hK₁ x hx
  have hfront : frontier K = range (fun w : Circle ↦ c false (w, 0)) ∪
      range (fun w : Circle ↦ c true (w, 0)) := by
    simpa only [hf, hg, c, Bool.false_eq_true, ite_false, ite_true, hz₀, hz₁]
      using frontier_sideAnnulus F
  obtain ⟨depth, V, hdepth, hV⟩ :=
    exists_preferredTransition_smoothBoundaryDepth_onInterior c hs hdis hfront hside
  obtain ⟨ρ, W, hsub, hzero, hW⟩ :=
    exists_preferredTransition_regularSublevel_of_collars c hs hdis hfront.subset hside
  have hregρ : IsRegularValue CylinderModel 𝓘(ℝ) ρ 0 := by
    intro x hx
    have hne : mfderiv CylinderModel 𝓘(ℝ) ρ x ≠ 0 := by
      have hmem : x ∈ ρ ⁻¹' {0} := hx
      rw [hzero] at hmem
      rcases hmem with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · exact (hW false).2.2.2.2 _ ((hW false).2.1 w)
      · exact (hW true).2.2.2.2 _ ((hW true).2.1 w)
    exact isRegularPoint_iff.mpr ((ContinuousLinearMap.surjective_iff_ne_zero
      (f := (mfderiv CylinderModel 𝓘(ℝ) ρ x : TangentSpace CylinderModel x →L[ℝ] ℝ))).mpr hne)
  let U := (V false ∩ W false) ∪ (V true ∩ W true)
  refine ⟨depth, ρ, U, hsub, hzero.trans hfront.symm, hregρ,
    ((hV false).1.inter (hW false).1).union ((hV true).1.inter (hW true).1),
    ?_, ?_, ?_, hdepth, ?_⟩
  · rw [hfront]
    rintro _ (⟨w, rfl⟩ | ⟨w, rfl⟩)
    · exact Or.inl ⟨(hV false).2.1 w, (hW false).2.1 w⟩
    · exact Or.inr ⟨(hV true).2.1 w, (hW true).2.1 w⟩
  · intro w
    simpa only [c, Bool.false_eq_true, ite_false, hz₀] using (hV false).2.2.2.2.1 w
  · intro w
    simpa only [c, ite_true, hz₁] using (hV true).2.2.2.2.1 w
  · rintro x (⟨hx, hx'⟩ | ⟨hx, hx'⟩)
    · exact ⟨(hV false).2.2.2.2.2 x hx, (hW false).2.2.2.2 x hx'⟩
    · exact ⟨(hV true).2.2.2.2.2 x hx, (hW true).2.2.2.2 x hx'⟩

/-- Given an open embedding `E` of the cuff buffer fixing the zero-depth circle and smooth
parametrizations of the images of the two outer circles under `E`, the compact annulus between each
image and the corresponding horizontal latitude is the nonpositive sublevel of a smooth defining
function with regular zero level. On each annulus a smooth depth function takes value zero on the
outer circle, value one on the latitude, and strictly intermediate values in the interior. Both
functions have nonzero differential near the frontier of that annulus. The cuff marking and external
circle are described in Paper X, §2.2, lines 649–656, and §2.4, lines 857–875. -/
theorem exists_preferredTransition_actualSideAnnuli_smoothBoundary
    {L R : ℝ} (hR : 0 < R) (hRL : R < L)
    {E : preferredTransitionCuffBuffer L → Cylinder} (hE : IsOpenEmbedding E)
    (hE₀ : ∀ (w : Circle) (h₀ : |(0 : ℝ)| < L), E ⟨(w, 0), h₀⟩ = (w, 0))
    (hSmooth : ∀ s : ℝ, s = 1 ∨ s = -1 → ∃ f : CylinderEmbedding,
      ∀ w, f w = preferredTransitionCuffCoordinates E (w, s * R)) :
    let C := preferredTransitionCuffCoordinates E
    ∃ orientation d : ℝ, (orientation = 1 ∨ orientation = -1) ∧ 0 < d ∧
      (∀ w : Circle, (w, orientation * (-d)) ∈ C '' Prod.snd ⁻¹' Ioo (-R) 0) ∧
      (∀ w : Circle, (w, orientation * d) ∈ C '' Prod.snd ⁻¹' Ioo 0 R) ∧
      ∀ s : ℝ, (s = 1 ∨ s = -1) →
        ∃ K : Set Cylinder, IsCompact K ∧
          K ⊆ E '' {q : preferredTransitionCuffBuffer L | s * q.val.2 ∈ Ioc 0 R} ∧
          (∀ q ∈ K, d ≤ (s * orientation) * q.2) ∧
          ∃ F : (Circle × I) ≃ₜ K,
            (∀ w, (F (w, 0)).val = C (w, s * R)) ∧
            (∀ w, (F (w, 1)).val = (w, (s * orientation) * d)) ∧
            ∃ (depth ρ : CylinderDepth) (U : Set Cylinder),
              K = ρ ⁻¹' Iic 0 ∧ ρ ⁻¹' {0} = frontier K ∧
              IsRegularValue CylinderModel 𝓘(ℝ) ρ 0 ∧
              IsOpen U ∧ frontier K ⊆ U ∧
              (∀ w, depth (C (w, s * R)) = 0) ∧
              (∀ w, depth (w, (s * orientation) * d) = 1) ∧
              MapsTo depth (interior K) (Ioo 0 1) ∧
              ∀ x ∈ U, mfderiv CylinderModel 𝓘(ℝ) depth x ≠ 0 ∧
                mfderiv CylinderModel 𝓘(ℝ) ρ x ≠ 0 := by
  obtain ⟨orientation, d, horientation, hd, hlower, hupper, hannuli⟩ :=
    exists_preferredTransition_actualSideAnnuli hR hRL hE hE₀
  refine ⟨orientation, d, horientation, hd, hlower, hupper, fun s hs ↦ ?_⟩
  obtain ⟨K, hcompact, hsub, hdepth, F, hF₀, hF₁⟩ := hannuli s hs
  obtain ⟨f, hf⟩ := hSmooth s hs
  obtain ⟨depth, ρ, U, hρK, hρzero, hρreg, hU, hfront, hzero, hone, hinterior, hregular⟩ :=
    exists_sideAnnulus_smoothBoundaryDepth F f (latitudeEmbedding ((s * orientation) * d))
      (fun w ↦ (hF₀ w).trans (hf w).symm) hF₁
  exact ⟨K, hcompact, hsub, hdepth, F, hF₀, hF₁, depth, ρ, U, hρK, hρzero, hρreg, hU, hfront,
    fun w ↦ hf w ▸ hzero w, hone, hinterior, hregular⟩

end ExoticS4.KnotBar.Satellite
