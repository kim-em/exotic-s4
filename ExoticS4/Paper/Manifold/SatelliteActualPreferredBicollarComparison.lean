import ExoticS4.Paper.Manifold.SatelliteExternalBicollarReplacement
import ExoticS4.Paper.Manifold.SatellitePositiveBoundaryComparison
import ExoticS4.Paper.Manifold.SatellitePreferredPhaseRelativeExtension
import ExoticS4.Paper.Manifold.SatelliteRelativeExteriorBicollarExtension

/-!
# The actual preferred bicollar on the positive satellite marking

The rescaled comparison is modified inside the original exterior cuff collar.
On a smaller collar it is exactly the preferred smooth annulus, with the
exchanged signed height. Both original self collars and the comparison off
the prescribed exterior support are preserved. Paper X, §2.2, lines 648–656,
specifies the annuli of the genus-two marking. Section 2.4, lines 864–883,
specifies the strand meridians and the exterior circle defined using the
preferred longitude. The construction below proves the parameter and support
equations for the rescaled boundary comparison.
-/

open TauCeti Set Topology TopologicalSpace Manifold
open scoped unitInterval ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite

open MarkedSatellite StandardMarking BarAtlas CornerRounding CutPants DrilledTube

/-- The compact bar charts used by the preferred exterior comparison. -/
local instance preferredBicollarBarCharts (p : ℕ) (hp : Odd p) :
    ChartedSpace (EuclideanHalfSpace (2+1)) (Bar p hp) := barChartedSpace p hp

/-- Smoothness for the compact bar with these charts. -/
local instance preferredBicollarBarManifold (p : ℕ) (hp : Odd p) :
    IsManifold (𝓡∂ (2+1)) ∞ (Bar p hp) := barIsManifold p hp

/-- The induced intrinsic boundary used by the preferred exterior comparison. -/
local instance preferredBicollarBoundaryManifold (p : ℕ) (hp : Odd p) :
    IsManifold (𝓡 2) ∞ ↥((𝓡∂ 3).boundary (Bar p hp)) :=
  isManifold_boundary (n := 2) (k := ∞) (Bar p hp)

private abbrev cyl := (𝓡 1).prod 𝓘(ℝ)
private abbrev IntrinsicBoundary (p : ℕ) (hp : Odd p) := ↥((𝓡∂ 3).boundary (Bar p hp))
private abbrev M := positiveSatelliteBoundaryMarking

/-- The specified open band in the original exterior cuff cylinder, as a
subset of the standard marked surface (X l.652–656, 864–883). -/
def preferredBicollarSupport (R : ℝ) : Set MarkedSurface :=
  cuffInclusion 2 '' {q | |q.2| < R}

private theorem preferredBicollarSupport_isOpen (R : ℝ) :
    IsOpen (preferredBicollarSupport R) :=
  (isOpenEmbedding_cuffInclusion 2).isOpenMap _ (isOpen_lt continuous_snd.abs continuous_const)

private theorem cuff_subset_support {R : ℝ} (hR : 0 < R) :
    range (markedCuff 2) ⊆ preferredBicollarSupport R := by
  rintro _ ⟨w,rfl⟩
  exact ⟨(w,0),by simpa using hR,rfl⟩

private theorem closedBand_subset_support {r R : ℝ} (hr : r < R) :
    cuffInclusion 2 '' (univ ×ˢ Icc (-r) r) ⊆ preferredBicollarSupport R := by
  rintro _ ⟨q,hq,rfl⟩
  exact ⟨q,(abs_le.mpr hq.2).trans_lt hr,rfl⟩

private theorem self_outside_support (R : ℝ) (i : Fin 2) (q : Circle × ℝ) :
    cuffInclusion i.castSucc q ∉ preferredBicollarSupport R := by
  rintro ⟨z,_,he⟩
  exact Fin.castSucc_ne_last i (congrArg Sigma.fst (OpenGlue.inl_injective he.symm))

open private timeAt timeAt_cont
  from ExoticS4.Paper.Manifold.SatelliteExternalRelativeCircleRephase

private def phaseCylinder (f : Circle ≃ₜ Circle) (hf : f.toContinuousMap.circleDegree = 1)
    (R : ℝ) (hR : 0 < R) : (Circle × ℝ) ≃ₜ (Circle × ℝ) :=
  (exteriorPhaseIsotopy f hf).reparamHomeomorph
    ⟨timeAt (R/2) (half_pos hR),timeAt_cont (R/2) (half_pos hR)⟩

private theorem phaseCylinder_cuff (f : Circle ≃ₜ Circle) (hf : f.toContinuousMap.circleDegree = 1)
    (R : ℝ) (hR : 0 < R) (q : Circle × ℝ) :
    exteriorCircleRephase f hf R hR (cuffInclusion 2 q) =
      cuffInclusion 2 (phaseCylinder f hf R hR q) :=
  exteriorCircleRephase_cylinder f hf R hR q

private theorem phaseCylinder_zero (f : Circle ≃ₜ Circle) (hf : f.toContinuousMap.circleDegree = 1)
    (R : ℝ) (hR : 0 < R) (w : Circle) : phaseCylinder f hf R hR (w,0) = (f w,0) := by
  apply (isOpenEmbedding_cuffInclusion 2).injective
  exact (phaseCylinder_cuff f hf R hR (w,0)).symm.trans
    (exteriorCircleRephase_center f hf R hR w)

private def invertAngle : (Circle × ℝ) ≃ₜ (Circle × ℝ) :=
  (Homeomorph.inv Circle).prodCongr (Homeomorph.refl ℝ)

/-- Given a rescaled reference boundary homeomorphism H and a support radius R, the data of a
positive comparison and its smooth preferred exterior bicollar, together with the relative
support and collar equations. The existence theorem below proves all these properties (X
l.652–656, 864–883). -/
structure ActualPreferredBicollarComparison (p : ℕ) (hp : Odd p)
    (H : MarkedSurface ≃ₜ IntrinsicBoundary p hp) (R : ℝ) where
  /-- The single comparison, including the three literal marked cuff equations. -/
  comparison : PositiveSatelliteBoundaryComparison p hp (preferredSmoothCuff p hp)
  /-- Intrinsic image of the chosen preferred smooth exterior annulus. -/
  image : Opens (IntrinsicBoundary p hp)
  /-- The actual smooth preferred annulus with its original signed depths. -/
  collar : (Circle × ℝ) ≃ₘ⟮cyl,𝓡 2⟯ image
  /-- The smooth annulus lies in the actual rounded slit slab. -/
  image_in_slab : image ≤ roundedSlitSlab p hp longitudeWinding
  /-- The entire smooth image is inside the old image of the half-radius exterior band. -/
  image_in_support : (image : Set (IntrinsicBoundary p hp)) ⊆ H '' preferredBicollarSupport (R / 2)
  /-- The half-width where the comparison agrees with the preferred smooth annulus. -/
  radius : ℝ
  radius_pos : 0 < radius
  radius_lt : radius < R / 2
  /-- Signed height is negated in the positive marked exterior coordinates. -/
  external_collar : ∀ (w : Circle) (t : ℝ), |t| ≤ radius →
    comparison.homeomorph (M.cuffCollar 2 (w,t)) = (collar (w,-t)).val
  /-- On each full self collar the comparison equals the reference comparison in the
  original coordinates of the exchanged and rephased self cuff. -/
  self_collar : ∀ (i : Fin 2) (w : Circle) (t : ℝ),
    comparison.homeomorph (M.cuffCollar i.castSucc (w,t)) =
      H (cuffInclusion (1-i).castSucc (Circle.exp (Real.pi*t) * w⁻¹,-t))
  /-- The new comparison equals the old one throughout the complement of
  the half-radius open exterior band. -/
  outside : ∀ x ∉ preferredBicollarSupport (R / 2), comparison.homeomorph x = H x
  /-- Even the closure of the moved set is inside the requested open band. -/
  support : closure {x : MarkedSurface | comparison.homeomorph x ≠ H x} ⊆
    preferredBicollarSupport R

/-- Given a boundary homeomorphism H satisfying the three literal rescaled cuff equations and
the rescaled exterior cylinder formula at the preferred winding and final rounding time, and a
positive support radius R, construct a comparison with positive self meridians and the reversed
preferred exterior parameter. The comparison equals the smooth preferred bicollar on a thinner
band and satisfies the stated relative support equations. (Paper X, §2.2, lines 652–656 and
§2.4, lines 864–883). -/
theorem nonempty_actualPreferredBicollarComparison_of_rescaled
    (p : ℕ) (hp : Odd p) (H : MarkedSurface ≃ₜ IntrinsicBoundary p hp)
    (hHc : ∀ (r : Fin 3) (w : Circle), physicalBar p hp (H (markedCuff r w)).val =
      (threeCuffs p hp longitudeWinding 1 r (modelCuffPhase p hp longitudeWinding r w)).val)
    (hHe : ∀ x : Circle × ℝ, physicalBar p hp (H (cuffInclusion 2 x)).val =
      (radialRescaledPhysicalBoundary p hp longitudeWinding 1
        (polarCollar p hp longitudeWinding 1 x)).val)
    (R : ℝ) (hR : 0 < R) : Nonempty (ActualPreferredBicollarComparison p hp H R) := by
  let D := preferredSmoothCuff p hp
  let f := D.swappedPreferredPhase
  have hf : f.toContinuousMap.circleDegree = 1 := D.swappedPreferredPhase_degree
  let r := R / 2
  have hr : 0 < r := half_pos hR
  obtain ⟨W,C,J,hJ,hinto,hslab,hJzero,hCzero,hJC,hJsign⟩ :=
    exists_rescaledMarkedExternalBicollar p hp H hHe (preferredBicollarSupport_isOpen r)
      (cuff_subset_support hr)
  let L := phaseCylinder f hf r hr
  let J₀ := (invertAngle.toOpenPartialHomeomorph.trans J).trans L.symm.toOpenPartialHomeomorph
  have hJ₀ : J₀.source = univ := by
    apply eq_univ_of_forall
    intro q
    exact ⟨⟨mem_univ _,hJ ▸ mem_univ _⟩,mem_univ _⟩
  have hJL (q : Circle × ℝ) : L (J₀ q) = J (q.1⁻¹,q.2) := L.apply_symm_apply _
  have hJ₀zero (w : Circle) : J₀ (w,0) = (w,0) := by
    apply L.injective
    exact (hJL (w,0)).trans
      ((hJzero w⁻¹).trans (phaseCylinder_zero f hf r hr w).symm)
  have hJ₀depth (q : Circle × ℝ) : (J₀ q).2 = (J (q.1⁻¹,q.2)).2 := by
    change (L (J₀ q)).2 = _
    exact congrArg Prod.snd (hJL q)
  have hJ₀thin (q : Circle × ℝ) : |(J₀ q).2| < r := by
    rw [hJ₀depth]
    obtain ⟨z,hz,he⟩ := hinto (q.1⁻¹,q.2)
    rwa [(isOpenEmbedding_cuffInclusion 2).injective he] at hz
  have hpos (q : Circle × ℝ) : 0 < (J₀ q).2 ↔ 0 < q.2 :=
    (hJ₀depth q).symm ▸ (hJsign (q.1⁻¹,q.2)).1
  have hneg (q : Circle × ℝ) : (J₀ q).2 < 0 ↔ q.2 < 0 :=
    (hJ₀depth q).symm ▸ (hJsign (q.1⁻¹,q.2)).2
  obtain ⟨a,ha,har,A,hA,hAfar⟩ :=
    exists_relative_marked_cuff_bicollar_extension J₀ hJ₀ hJ₀zero hpos hneg hr hJ₀thin
  let K := A.trans ((exteriorCircleRephase f hf r hr).trans H)
  have hext (w : Circle) (t : ℝ) (ht : |t| ≤ a) :
      K (M.cuffCollar 2 (w,t)) = (C (w,-t)).val := by
    change H (exteriorCircleRephase f hf r hr (A (cuffInclusion 2 (w⁻¹,-t)))) = _
    rw [hA (w⁻¹,-t) (by simpa only [abs_neg] using ht),phaseCylinder_cuff]
    change H (cuffInclusion 2 (L (J₀ (w⁻¹,-t)))) = _
    rw [hJL]
    change H (cuffInclusion 2 (J ((w⁻¹)⁻¹,-t))) = _
    rw [inv_inv,hJC]
  have hselfOriginal (i : Fin 2) (q : Circle × ℝ) :
      K (cuffInclusion i.castSucc q) = H (cuffInclusion i.castSucc q) := by
    change H (exteriorCircleRephase f hf r hr (A (cuffInclusion i.castSucc q))) = _
    rw [hAfar _ (self_outside_support r i q),exteriorCircleRephase_self]
  have hself (i : Fin 2) (w : Circle) (t : ℝ) :
      K (M.cuffCollar i.castSucc (w,t)) =
        H (cuffInclusion (1-i).castSucc (Circle.exp (Real.pi*t) * w⁻¹,-t)) := by
    change K (orientedGenusTwoMarking.swapSelfCuffs.reverseSelfCuffPhases.cuffCollar
      i.castSucc (w,t)) = _
    rw [GenusTwoMarking.reverseSelfCuffPhases_selfCollar]
    fin_cases i
    · exact hselfOriginal 1 _
    · exact hselfOriginal 0 _
  have hselfPhase (i : Fin 2) (w : Circle) :
      physicalBar p hp (K (M.cuff i.castSucc w)).val =
        (threeCuffs p hp longitudeWinding 1 (1-i).castSucc w).val := by
    have hh := hself i w 0
    rw [M.cuffCollar_zero,mul_zero,Circle.exp_zero,one_mul,neg_zero] at hh
    change K (M.cuff i.castSucc w) = H (markedCuff (1-i).castSucc w⁻¹) at hh
    rw [hh]
    have hi : (1-i).castSucc ≠ (2 : Fin 3) := Fin.castSucc_ne_last _
    simpa [modelCuffPhase,hi] using hHc (1-i).castSucc w⁻¹
  have hcentral (w : Circle) : K (M.cuff 2 w) = D.toContinuousMap w⁻¹ := by
    have hh := hext w 0 (by simpa using ha.le)
    rw [M.cuffCollar_zero,neg_zero] at hh
    exact hh.trans (hCzero w)
  have hfar (x : MarkedSurface) (hx : x ∉ preferredBicollarSupport r) : K x = H x := by
    change H (exteriorCircleRephase f hf r hr (A x)) = _
    rw [hAfar x hx,exteriorCircleRephase_outside]
    exact fun h ↦ hx (closedBand_subset_support (half_lt_self hr) h)
  let K' : PositiveSatelliteBoundaryComparison p hp D :=
    ⟨K,hselfPhase 0,hselfPhase 1,hcentral⟩
  have hW : (W : Set (IntrinsicBoundary p hp)) ⊆ H '' preferredBicollarSupport r := by
    intro y hy
    let q := C.symm ⟨y,hy⟩
    exact ⟨cuffInclusion 2 (J q),hinto q,
      (hJC q).trans (congrArg Subtype.val (C.apply_symm_apply ⟨y,hy⟩))⟩
  refine ⟨⟨K',W,C,hslab,hW,a,ha,har,hext,hself,hfar,?_⟩⟩
  let B : Set MarkedSurface := cuffInclusion 2 '' (univ ×ˢ Icc (-r) r)
  have hb : IsClosed B :=
    ((isCompact_univ.prod isCompact_Icc).image
      (isOpenEmbedding_cuffInclusion 2).continuous).isClosed
  have hm : {x : MarkedSurface | K x ≠ H x} ⊆ B := by
    intro x hx
    by_contra hb'
    apply hx
    exact hfar x (fun ⟨q,hq,he⟩ ↦ hb' ⟨q,⟨mem_univ _,abs_le.mp hq.le⟩,he⟩)
  exact (closure_minimal hm hb).trans (closedBand_subset_support (half_lt_self hR))

private def reverseDepth : (Circle × ℝ) ≃ₘ⟮cyl,cyl⟯ (Circle × ℝ) :=
  (Diffeomorph.refl (𝓡 1) Circle ∞).prodCongr
    (show ℝ ≃ₘ[ℝ] ℝ from
      { (Homeomorph.neg ℝ).toEquiv with
        contMDiff_toFun := contDiff_neg.contMDiff
        contMDiff_invFun := contDiff_neg.contMDiff })

/-- Given a comparison with its preferred bicollar and a point strictly inside its thinner band,
the comparison in positive marked collar coordinates is a local diffeomorphism. (Paper X, §2.2,
lines 652–656 and §2.4, lines 864–883). -/
theorem ActualPreferredBicollarComparison.external_local
    {p : ℕ} {hp : Odd p} {H : MarkedSurface ≃ₜ IntrinsicBoundary p hp} {R : ℝ}
    (K : ActualPreferredBicollarComparison p hp H R)
    (q : Circle × ℝ) (hq : |q.2| < K.radius) :
    IsLocalDiffeomorphAt cyl (𝓡 2) ∞
      (fun z ↦ K.comparison.homeomorph (M.cuffCollar 2 z)) q := by
  have h :=
    ((reverseDepth.isLocalDiffeomorph q).comp (hg := K.collar.isLocalDiffeomorph _)).comp
      (hg := isLocalDiffeomorph_subtype_val _)
  apply h.congr_of_eventuallyEq
  have hU : IsOpen {z : Circle × ℝ | |z.2| < K.radius} :=
    isOpen_lt continuous_snd.abs continuous_const
  have hn : {z : Circle × ℝ | |z.2| < K.radius} ∈ nhds q := hU.mem_nhds hq
  filter_upwards [hn] with z hz
  exact K.external_collar z.1 z.2 (show |z.2| < K.radius from hz).le

/-- Given a comparison with its preferred bicollar and a point strictly inside its thinner band,
the comparison is a local diffeomorphism of the actual marked surfaces, including at the
exterior cuff. (Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem ActualPreferredBicollarComparison.external_local_at_cuff
    {p : ℕ} {hp : Odd p} {H : MarkedSurface ≃ₜ IntrinsicBoundary p hp} {R : ℝ}
    (K : ActualPreferredBicollarComparison p hp H R)
    (q : Circle × ℝ) (hq : |q.2| < K.radius) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ K.comparison.homeomorph
      (M.cuffCollar 2 q) := by
  let B : PartialDiffeomorph cyl 𝓘(ℝ, ℂ) (Circle × ℝ) M.carrier ∞ :=
    { toPartialEquiv := (M.cuffCollar 2).toPartialEquiv
      open_source := (M.cuffCollar 2).open_source
      open_target := (M.cuffCollar 2).open_target
      contMDiffOn_toFun := M.cuffCollar_smooth 2
      contMDiffOn_invFun := M.cuffCollar_symm_smooth 2 }
  have hq' : q ∈ B.source := by
    change q ∈ (M.cuffCollar 2).source
    rw [M.cuffCollar_source]
    exact mem_univ _
  exact (K.external_local q hq).of_comp_right
    (PartialDiffeomorph.isLocalDiffeomorphAt _ _ _ B hq')

/-- Given odd p and a positive support radius, construct a rescaled reference boundary
homeomorphism H with its normalized pants formula, three cuff equations and exterior collar
equation, and a preferred bicollar comparison relative to that same H. Smoothness is proved on
the thinner exterior band; a global smooth comparison requires further arguments. (Paper X,
§2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem exists_actualPreferredBicollarComparison (p : ℕ) (hp : Odd p)
    (R : ℝ) (hR : 0 < R) :
    ∃ (E : Bool → ℂ ≃ₘ[ℝ] ℂ), (∀ b, E b 0 = 0 ∧ E b 1 = 1) ∧
      ∃ H : MarkedSurface ≃ₜ IntrinsicBoundary p hp,
        (∀ (i : Fin 2) (z : planarPants), physicalBar p hp (H (pantsInclusion i z)).val =
          (radialRescaledPhysicalBoundary p hp longitudeWinding 1
            ((normalizedChart p hp longitudeWinding 1
              (decide (i = 1)) (E (decide (i = 1)))).symm z.val)).val) ∧
        (∀ (r : Fin 3) (w : Circle), physicalBar p hp (H (markedCuff r w)).val =
          (threeCuffs p hp longitudeWinding 1 r (modelCuffPhase p hp longitudeWinding r w)).val) ∧
        (∀ x : Circle × ℝ, physicalBar p hp (H (cuffInclusion 2 x)).val =
          (radialRescaledPhysicalBoundary p hp longitudeWinding 1
            (polarCollar p hp longitudeWinding 1 x)).val) ∧
        Nonempty (ActualPreferredBicollarComparison p hp H R) := by
  obtain ⟨E,hE,h⟩ := exists_intrinsicRadialRescaledStandardBoundary p hp longitudeWinding
  obtain ⟨H,hp',hc,he⟩ := h 1
  exact ⟨E,hE,H,hp',hc,he,
    nonempty_actualPreferredBicollarComparison_of_rescaled p hp H hc he R hR⟩

end ExoticS4.KnotBar.Satellite
