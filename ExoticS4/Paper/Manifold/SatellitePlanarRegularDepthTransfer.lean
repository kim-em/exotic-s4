import ExoticS4.Paper.Manifold.SatelliteAnnularRegularDepth
import ExoticS4.Paper.Manifold.SatellitePreferredTransitionActualSideAnnulusPlanar
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset

/-!
# Pullback of regular planar depths on the satellite annuli

In the signed polar coordinates of X, §2.2, lines 652–656, and §2.4, lines
864–883, a continuous extension of the planar differential determines the
one-sided derivative along each inward collar. Its value at the boundary is
the extended differential applied to the planar velocity of the collar.
-/

open Function Manifold Set TauCeti Topology
open scoped unitInterval ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite

private abbrev Cylinder := Circle × ℝ
private abbrev CylinderModel := (𝓡 1).prod 𝓘(ℝ)
private abbrev Bicollar := PartialDiffeomorph CylinderModel CylinderModel Cylinder Cylinder ∞
private abbrev CylinderEmbedding := SmoothEmbedding (𝓡 1) CylinderModel ∞ Circle Cylinder

/-- In the annular coordinates of X, §2.2, lines 652–656, and §2.4, lines
864–883, the planar differential on the inward collar velocity is positive at
the zero level and negative at the unit level. -/
def HasPositivePlanarInwardDerivatives (K : Set Cylinder) (f g : Circle → Cylinder)
    (p : Cylinder → ℂ) (D : ℂ → ℂ →L[ℝ] ℝ) : Prop :=
  ∀ b : Bool → Bicollar, (∀ i, (b i).source = univ) →
    (∀ i w, b i (w, 0) = if i then g w else f w) →
    (∀ i x, x ∈ (b i).target → (x ∈ K ↔ 0 ≤ ((b i).symm x).2)) →
    ∀ i w, let a := D (p (b i (w, 0))) (deriv (fun s : ℝ ↦ p (b i (w, s))) 0)
      0 < if i then -a else a

private theorem continuous_collarVelocity {c : Cylinder → ℂ}
    (hc : ContMDiff CylinderModel 𝓘(ℝ, ℂ) ∞ c) :
    Continuous (fun q : Cylinder ↦ deriv (fun s : ℝ ↦ c (q.1, s)) q.2) := by
  apply continuous_iff_continuousAt.mpr
  intro q
  have h := (hc q).fderiv_right (g := fun w s ↦ c (w, s)) (n := 0) (by simp)
  simpa only [fderiv_apply_one_eq_deriv] using h.continuousAt.clm_apply
    (continuousAt_const (y := (1 : ℝ)))

private theorem mapsTo_inwardCollar {K : Set Cylinder} (b : Bicollar) (hs : b.source = univ)
    (hside : ∀ x ∈ b.target, x ∈ K ↔ 0 ≤ (b.symm x).2) :
    MapsTo b ((univ : Set Circle) ×ˢ Ioi (0 : ℝ)) (interior K) ∧
      MapsTo b ((univ : Set Circle) ×ˢ Ici (0 : ℝ)) K := by
  have hclosed : MapsTo b ((univ : Set Circle) ×ˢ Ici (0 : ℝ)) K := by
    intro q hq
    have hsrc : q ∈ b.source := hs ▸ mem_univ _
    apply (hside _ (b.map_source hsrc)).2
    have he : b.symm (b q) = q := b.left_inv hsrc
    rw [he]
    exact hq.2
  refine ⟨?_, hclosed⟩
  have h := (b.toOpenPartialHomeomorph.isOpenEmbedding hs).isOpenMap _
    (isOpen_univ.prod (isOpen_Ioi (a := (0 : ℝ))))
  intro q hq
  apply interior_maximal (t := b '' ((univ : Set Circle) ×ˢ Ioi (0 : ℝ))) _ h
    (mem_image_of_mem _ hq)
  rintro _ ⟨x, hx, rfl⟩
  exact hclosed ⟨hx.1, (show 0 < x.2 from hx.2).le⟩

/-- Given a homeomorphism `F` from the standard annulus onto `K` restricting to the smooth
embeddings `f` and `g`, a nonzero polar parameter `t`, a planar scalar `U` continuous on
`closure Ω`, smooth and regular with values in `(0, 1)` on `Ω = p '' interior K`, equal to `0`
on `p ∘ f` and `1` on `p ∘ g`, and a continuous extension `D` of `fderiv ℝ U` to `closure Ω`
with positive inward derivatives along collars, there is a smooth regular depth on a
neighborhood of `K` whose compact `[0, 1]` band projects onto `K` with endpoint levels
`range f` and `range g` (Paper X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem exists_sideAnnulus_regularDepth_of_planarDifferential
    {K : Set Cylinder} (F : (Circle × I) ≃ₜ K) (f g : CylinderEmbedding)
    (hf : ∀ w, (F (w, 0)).val = f w) (hg : ∀ w, (F (w, 1)).val = g w)
    (t : ℝ) (ht : t ≠ 0) (U : ℂ → ℝ) (D : ℂ → ℂ →L[ℝ] ℝ) :
    let p : Cylinder → ℂ := fun q ↦ (signedSideAnnulusPolar t ht q : ℂ)
    let Ω := p '' interior K
    closure Ω = p '' K → ContinuousOn U (closure Ω) → ContDiffOn ℝ ∞ U Ω →
    MapsTo U Ω (Ioo 0 1) → (∀ z ∈ Ω, fderiv ℝ U z ≠ 0) →
    (∀ w, U (p (f w)) = 0) → (∀ w, U (p (g w)) = 1) →
    ContinuousOn D (closure Ω) → (∀ z ∈ Ω, D z = fderiv ℝ U z) →
    HasPositivePlanarInwardDerivatives K f g p D →
    ∃ (O : TopologicalSpace.Opens Cylinder) (depth : C^∞⟮CylinderModel, O; 𝓘(ℝ), ℝ⟯),
      K ⊆ (O : Set Cylinder) ∧ Subtype.val '' (depth ⁻¹' Icc 0 1) = K ∧
      IsCompact (depth ⁻¹' Icc 0 1) ∧
      Subtype.val '' (depth ⁻¹' {0}) = range f ∧ Subtype.val '' (depth ⁻¹' {1}) = range g ∧
      ∀ x : O, mfderiv CylinderModel 𝓘(ℝ) depth x ≠ 0 := by
  intro p Ω hclosure hc hsmooth hrange hregular hzero hone hDcont hDagree hpositive
  let P := signedSideAnnulusPolar t ht
  have hp : ContMDiff CylinderModel 𝓘(ℝ, ℂ) ∞ p := contMDiff_subtypeVal.comp P.contMDiff
  have hpOpen : IsOpenEmbedding p := isOpenEmbedding_sideAnnulusPolar P
  have hopen : IsOpen Ω := hpOpen.isOpenMap _ isOpen_interior
  have hK : MapsTo p K (closure Ω) := hclosure ▸ mapsTo_image _ _
  have hInt : MapsTo p (interior K) Ω := mapsTo_image _ _
  have hdiff (z : ℂ) (hz : z ∈ Ω) : DifferentiableAt ℝ U z :=
    (hsmooth.contDiffAt (hopen.mem_nhds hz)).differentiableAt (by simp)
  refine exists_sideAnnulus_regularDepth F f g hf hg
    (hc.comp hp.continuous.continuousOn hK) (hsmooth.contMDiffOn.comp hp.contMDiffOn hInt)
    (hrange.comp hInt) ?_ hzero hone ?_
  · intro x hx h
    have hloc : IsLocalDiffeomorphAt CylinderModel 𝓘(ℝ, ℂ) ∞ p x :=
      (P.isLocalDiffeomorph x).comp (hg := isLocalDiffeomorph_subtype_val (P x))
    have hsurj := (hloc.isInvertible_mfderiv (by simp)).bijective.2
    rw [mfderiv_comp x (hdiff _ (hInt hx)).mdifferentiableAt
      ((hp x).mdifferentiableAt (by simp)), mfderiv_eq_fderiv] at h
    apply hregular _ (hInt hx)
    ext v
    obtain ⟨w, rfl⟩ := hsurj v
    exact DFunLike.congr_fun h w
  · intro b hs hb hside
    let c (i : Bool) (q : Cylinder) := p (b i q)
    let velocity (i : Bool) (q : Cylinder) := deriv (fun s : ℝ ↦ c i (q.1, s)) q.2
    let a (i : Bool) (q : Cylinder) := D (c i q) (velocity i q)
    let d (i : Bool) (q : Cylinder) := if i then -a i q else a i q
    have hmaps (i : Bool) := mapsTo_inwardCollar (b i) (hs i) (hside i)
    have hcoords (i : Bool) : ContMDiff CylinderModel 𝓘(ℝ, ℂ) ∞ (c i) := by
      apply hp.comp
      have hbi := (b i).contMDiffOn_toFun
      rwa [hs i, contMDiffOn_univ] at hbi
    refine ⟨1, zero_lt_one, d, ?_, hpositive b hs hb hside, ?_⟩
    · intro i
      have hD : ContinuousOn (fun q ↦ D (c i q)) ((univ : Set Circle) ×ˢ Icc (0 : ℝ) 1) :=
        hDcont.comp (hcoords i).continuous.continuousOn (fun q hq ↦
          hK ((hmaps i).2 ⟨hq.1, hq.2.1⟩))
      have ha : ContinuousOn (a i) ((univ : Set Circle) ×ˢ Icc (0 : ℝ) 1) :=
        hD.clm_apply (continuous_collarVelocity (hcoords i)).continuousOn
      cases i
      · exact ha
      · exact ha.neg
    · intro i w r hr
      have hz := hInt ((hmaps i).1 (x := (w, r)) ⟨mem_univ w, hr.1⟩)
      have hcurve : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ (fun s : ℝ ↦ c i (w, s)) :=
        (hcoords i).comp (contMDiff_const.prodMk contMDiff_id)
      have hder : HasDerivAt (fun s : ℝ ↦ U (c i (w, s))) (a i (w, r)) r := by
        dsimp only [a]
        rw [hDagree _ hz]
        exact (hdiff _ hz).hasFDerivAt.comp_hasDerivAt r
          ((hcurve r).contDiffAt.differentiableAt (by simp)).hasDerivAt
      cases i
      · exact hder
      · exact hder.const_sub 1

end ExoticS4.KnotBar.Satellite
