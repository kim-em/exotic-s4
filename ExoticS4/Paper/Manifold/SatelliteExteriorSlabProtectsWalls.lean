import ExoticS4.Paper.Manifold.SatelliteIntrinsicOpenPunctureWallLocal
import ExoticS4.Paper.Manifold.SatelliteSmoothExternalCollar

/-!
# A protected strip for exterior collar changes

The real coordinate of the unrounded pants defines an open slab containing
the rounded exterior cuff whose closure is disjoint from both closed puncture
cylinders. A sufficiently small closed band in any continuous cylinder
centered on the cuff lies in this slab. Agreement off the preimage of the
slab closure preserves the local diffeomorphism property at the puncture walls.

The slab separates the annuli of the knot-bar boundary marking
(Paper X, §2.2, lines 649–656, and §2.4, lines 857–875).
-/

open TauCeti Set Topology TopologicalSpace Manifold
open scoped unitInterval ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CornerRounding

open BarAtlas CutPants DrilledTube EndPantsAnnuli SeparatingSlit StandardMarking

/-- The compact smooth bar atlas for the protected slit slab. -/
local instance protectedSlabBarChart (p : ℕ) (hp : Odd p) :
    ChartedSpace (EuclideanHalfSpace (2 + 1)) (Bar p hp) := barChartedSpace p hp

/-- The compact bar smooth structure for the protected slit slab. -/
local instance protectedSlabBarManifold (p : ℕ) (hp : Odd p) :
    IsManifold (𝓡∂ (2 + 1)) ∞ (Bar p hp) := barIsManifold p hp

/-- The induced boundary smooth structure for the protected slit slab. -/
local instance protectedSlabBoundaryManifold (p : ℕ) (hp : Odd p) :
    IsManifold (𝓡 2) ∞ ↥((𝓡∂ 3).boundary (Bar p hp)) :=
  isManifold_boundary (n := 2) (k := ∞) (Bar p hp)

private abbrev IntrinsicBoundary (p : ℕ) (hp : Odd p) := ↥((𝓡∂ 3).boundary (Bar p hp))

open private boundaryTransport slab_zero_range roundedSlabChart
  from ExoticS4.Paper.Manifold.SatelliteSmoothExternalCollar

/-- The real coordinate in the placed pants after undoing the rounding
(X, lines 649–656 and 857–875). -/
def protectedSlabCoordinate (p : ℕ) (hp : Odd p) (n : ℤ) :
    C(IntrinsicBoundary p hp, ℝ) :=
  realCoordinate.comp ((placementHomeomorph p hp n).symm.toContinuousMap.comp
    (boundaryTransport p hp n).symm.toContinuousMap)

/-- The open slab over real coordinates `(3 / 8, 5 / 8)` lies between the two
puncture cylinders and contains the rounded cuff (X, lines 857–875). -/
def protectedExteriorSlab (p : ℕ) (hp : Odd p) (n : ℤ) : Opens (IntrinsicBoundary p hp) :=
  ⟨protectedSlabCoordinate p hp n ⁻¹' Ioo (3 / 8) (5 / 8),
    isOpen_Ioo.preimage (protectedSlabCoordinate p hp n).continuous⟩

/-- The closed cylinders over the two strand meridians, including their end
circles, in the unrounded pants model (X, lines 857–867). -/
def closedPunctureWallCoordinates (b : Bool) (w : Circle) (t : I) : pantsProductBoundary := by
  let z := (halfAnnulus b (w, 0)).val
  have hn : ‖z.val - center b‖ = 1 / 4 := by
    rw [show z.val = _ from halfAnnulus_inner b w, add_sub_cancel_left]
    simp
  refine ⟨(z,t), Or.inl (Or.inr (Or.inr ?_))⟩
  cases b
  · exact Or.inl (by simpa [EndPantsAnnuli.center] using hn)
  · exact Or.inr hn

private theorem protectedSlabCoordinate_closedWall (p : ℕ) (hp : Odd p) (n : ℤ)
    (b : Bool) (w : Circle) (t : I) :
    protectedSlabCoordinate p hp n
      ((physicalBoundary p hp).symm (placementHomeomorph p hp n
        (closedPunctureWallCoordinates b w t))) =
      (center b + (w : ℂ) / 4).re := by
  let a := closedPunctureWallCoordinates b w t
  let P := placementHomeomorph p hp n
  have ha : a.val.1.val = center b + (w : ℂ) / 4 := halfAnnulus_inner b w
  have hn : ‖a.val.1.val‖ ≤ 15 / 8 := by
    rw [ha]
    apply (norm_add_le _ _).trans
    cases b <;> norm_num [EndPantsAnnuli.center]
  have hfix := physicalAmbient_fixed_inner p hp n 1 a hn
  have hround : (boundaryTransport p hp n)
      (P a) = (physicalBoundary p hp).symm (P a) := congrArg (physicalBoundary p hp).symm hfix
  change realCoordinate (P.symm ((boundaryTransport p hp n).symm
    ((physicalBoundary p hp).symm (P a)))) = _
  rw [← hround, Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply]
  exact congrArg Complex.re ha

/-- The closure of the protected exterior strip avoids the entire closed
physical puncture cylinder on either side (X, lines 857–875). -/
theorem closedPunctureWall_not_mem_closure_protectedExteriorSlab (p : ℕ) (hp : Odd p) (n : ℤ)
    (b : Bool) (w : Circle) (t : I) :
    (physicalBoundary p hp).symm (placementHomeomorph p hp n
      (closedPunctureWallCoordinates b w t)) ∉ closure (protectedExteriorSlab p hp n : Set _) := by
  have hclosed : IsClosed (protectedSlabCoordinate p hp n ⁻¹' Icc (3 / 8) (5 / 8)) :=
    isClosed_Icc.preimage (protectedSlabCoordinate p hp n).continuous
  have hc : closure (protectedExteriorSlab p hp n : Set _) ⊆
      protectedSlabCoordinate p hp n ⁻¹' Icc (3 / 8) (5 / 8) :=
    closure_minimal (fun _ hx ↦ Ioo_subset_Icc_self hx) hclosed
  intro hx
  have ha := hc hx
  change protectedSlabCoordinate p hp n
    ((physicalBoundary p hp).symm (placementHomeomorph p hp n
      (closedPunctureWallCoordinates b w t))) ∈ Icc (3 / 8) (5 / 8) at ha
  rw [protectedSlabCoordinate_closedWall] at ha
  have hr : |((w : ℂ) / 4).re| ≤ 1 / 4 := by
    apply (Complex.abs_re_le_norm _).trans
    rw [norm_div, Circle.norm_coe]
    norm_num
  rcases abs_le.mp hr with ⟨hl, hu⟩
  cases b
  · simp only [EndPantsAnnuli.center, zero_add] at ha
    linarith [ha.1]
  · simp only [EndPantsAnnuli.center, Complex.add_re, Complex.one_re] at ha
    linarith [ha.2]

/-- The closure of the exterior slab is disjoint from the image of either open
puncture wall parametrization (X, lines 857–867). -/
theorem punctureWallDiffeomorph_not_mem_closure_protectedExteriorSlab (p : ℕ) (hp : Odd p)
    (n : ℤ) (b : Bool) (q : Circle × outsideHeights) :
    (punctureWallDiffeomorph p hp n b q).val ∉ closure (protectedExteriorSlab p hp n : Set _) := by
  have hwall : punctureWallCoordinates b q =
      closedPunctureWallCoordinates b q.1
        ⟨q.2.val, q.2.property.1.le, q.2.property.2.le⟩ :=
    Subtype.ext (punctureWallCoordinates_val b q)
  rw [← (physicalBoundary p hp).symm_apply_apply (punctureWallDiffeomorph p hp n b q).val,
    punctureWallDiffeomorph_physical, hwall]
  exact closedPunctureWall_not_mem_closure_protectedExteriorSlab p hp n b q.1 _

/-- The rounded exterior cuff lies in the open slab (X, lines 868–875). -/
theorem smoothCuffSet_subset_protectedExteriorSlab (p : ℕ) (hp : Odd p) (n : ℤ) :
    smoothCuffSet p hp n ⊆ protectedExteriorSlab p hp n := by
  rw [slab_zero_range]
  rintro _ ⟨w, rfl⟩
  change (roundedSlabChart p hp n (w, 0)).val ∈ protectedExteriorSlab p hp n
  have hz : (roundedSlabChart p hp n (w, 0)).val =
      boundaryTransport p hp n (slitCollar p hp n (w, 0)) := rfl
  rw [hz]
  change realCoordinate ((placementHomeomorph p hp n).symm
    ((boundaryTransport p hp n).symm
      (boundaryTransport p hp n (slitCollar p hp n (w, 0))))) ∈ Ioo (3 / 8) (5 / 8)
  rw [Homeomorph.symm_apply_apply, slitCollar_coordinate, slitDepth_zero]
  norm_num

/-- Given a continuous map from the cylinder whose zero section maps into an open
set and a positive radius `R`, some closed band of positive radius less than `R`
also maps into the open set (X, lines 652–656 and 868–875). -/
theorem exists_closedCylinderBand_mapsTo
    {Y : Type*} [TopologicalSpace Y] {f : Circle × ℝ → Y} (hf : Continuous f)
    {V : Set Y} (hV : IsOpen V) (hzero : ∀ w, f (w, 0) ∈ V) {R : ℝ} (hR : 0 < R) :
    ∃ r : ℝ, 0 < r ∧ r < R ∧ ∀ q : Circle × ℝ, |q.2| ≤ r → f q ∈ V := by
  have hN : IsOpen (f ⁻¹' V) := hV.preimage hf
  have hzero' : (univ : Set Circle) ×ˢ ({0} : Set ℝ) ⊆ f ⁻¹' V := by
    rintro ⟨w,d⟩ ⟨_,hd⟩
    have hd' : d = 0 := mem_singleton_iff.mp hd
    subst d
    exact hzero w
  obtain ⟨U, J, _, hJ, hU, h0J, hNJ⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hN hzero'
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hJ 0 (h0J (by simp))
  let r := min (δ / 2) (R / 2)
  refine ⟨r, lt_min (by positivity) (by positivity),
    (min_le_right _ _).trans_lt (half_lt_self hR), fun q hq ↦ ?_⟩
  apply hNJ
  refine ⟨hU (mem_univ _), hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero]
  exact hq.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ))

/-- Given a continuous map from the cylinder whose zero section lies on the
rounded exterior cuff and a positive radius `R`, there is a uniform closed
band of radius less than `R` mapped into the open exterior slab
(X, lines 868–875). -/
theorem exists_protectedExteriorSlab_band (p : ℕ) (hp : Odd p) (n : ℤ)
    {f : Circle × ℝ → IntrinsicBoundary p hp} (hf : Continuous f)
    (hzero : ∀ w, f (w, 0) ∈ smoothCuffSet p hp n) {R : ℝ} (hR : 0 < R) :
    ∃ r : ℝ, 0 < r ∧ r < R ∧
      ∀ q : Circle × ℝ, |q.2| ≤ r → f q ∈ protectedExteriorSlab p hp n :=
  exists_closedCylinderBand_mapsTo hf (protectedExteriorSlab p hp n).isOpen
    (fun w ↦ smoothCuffSet_subset_protectedExteriorSlab p hp n (hzero w)) hR

/-- Given homeomorphisms `H` and `K` agreeing off the `H`-preimage of the closure
of the exterior slab and a point of an open puncture wall at whose preimage
`H` is a smooth local diffeomorphism, `K` is a smooth local diffeomorphism
at its preimage of that point (X, lines 857–875). -/
theorem protectedExteriorSlab_preserves_punctureWall_local (p : ℕ) (hp : Odd p) (n : ℤ)
    (H K : MarkedSurface ≃ₜ IntrinsicBoundary p hp)
    (hK : ∀ x, H x ∉ closure (protectedExteriorSlab p hp n : Set _) → K x = H x)
    (b : Bool) (q : Circle × outsideHeights)
    (hH : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ H
      (H.symm (punctureWallDiffeomorph p hp n b q).val)) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ K
      (K.symm (punctureWallDiffeomorph p hp n b q).val) := by
  let y := (punctureWallDiffeomorph p hp n b q).val
  let x := H.symm y
  have hx : H x = y := H.apply_symm_apply y
  have hnot : H x ∉ closure (protectedExteriorSlab p hp n : Set _) :=
    hx ▸ punctureWallDiffeomorph_not_mem_closure_protectedExteriorSlab p hp n b q
  have hxy : K.symm y = x := K.symm_apply_eq.mpr ((hK x hnot).trans hx).symm
  change IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ K (K.symm y)
  rw [hxy]
  apply hH.congr_of_eventuallyEq
  have hO : IsOpen (H ⁻¹' (closure (protectedExteriorSlab p hp n : Set _))ᶜ) :=
    isClosed_closure.isOpen_compl.preimage H.continuous
  filter_upwards [hO.mem_nhds hnot] with z hz
  exact hK z hz

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CornerRounding
