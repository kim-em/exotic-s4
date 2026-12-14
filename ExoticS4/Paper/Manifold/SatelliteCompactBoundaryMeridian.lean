import ExoticS4.Paper.Manifold.SatelliteCompactBarPresentation
import ExoticS4.Paper.Manifold.FourPlatExteriorMarking

/-!
# The attaching-annulus meridian on the four-plat boundary

The positive meridian of the compact satellite attaching annulus comes from the
surviving component of the original four-plat exterior (X l.857–898, l.953–961).
-/

open TauCeti Topology Set Metric Filter
open scoped unitInterval

noncomputable section

namespace ExoticS4.KnotBar.Satellite

namespace FourPlat

private abbrev AmbientSphere := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The base of the positive boundary meridian of the surviving component, at any
fixed longitude (X l.953–961). -/
abbrev knotMeridianBase (z : Circle) : Exterior := boundaryMap 0 (1, z)

/-- The positive boundary meridian of the surviving component, at fixed longitude
(X l.953–961). -/
def knotBoundaryMeridian (z : Circle) : Path (knotMeridianBase z) (knotMeridianBase z) :=
  (Circle.expLoop.map (show Continuous (fun w : Circle ↦ boundaryMap 0 (w, z)) by fun_prop))

@[simp] theorem knotBoundaryMeridian_apply (z : Circle) (u : I) :
    knotBoundaryMeridian z u = boundaryMap 0 (Circle.expLoop u, z) := rfl


private abbrev PosRadius := ↥(Set.Ioc (0 : ℝ) 1)

private def tubeParameter (r : PosRadius) (q : Circle × Circle) : SolidTorus :=
  (⟨(r : ℝ) • (q.1 : ℂ), by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg r.property.1.le,
      Circle.norm_coe, mul_one]
    exact r.property.2⟩, q.2)

private theorem tubeParameter_continuous :
    Continuous (fun p : PosRadius × (Circle × Circle) ↦ tubeParameter p.1 p.2) :=
  ((continuous_subtypeVal.comp continuous_fst).smul
    (continuous_subtypeVal.comp (continuous_fst.comp continuous_snd))).subtype_mk _ |>.prodMk
      (continuous_snd.comp continuous_snd)

private theorem tubeParameter_ne_core (r : PosRadius) (q : Circle × Circle) :
    tubes 0 (tubeParameter r q) ∈ (⋃ i : Fin 2, Set.range (link i))ᶜ := by
  intro hx
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
  rcases eq_or_ne i 0 with rfl | hi₀
  · have he := ((tubes_isNeighborhood.neighborhood 0).apply_mem_range_iff _).1 hi
    exact (smul_ne_zero r.property.1.ne' q.1.coe_ne_zero) he
  · exact Set.disjoint_left.mp (tubes_isNeighborhood.pairwiseDisjoint_range hi₀)
      (image_subset_range _ _ ((tubes_isNeighborhood.neighborhood i).range_subset_image hi))
      ⟨_, rfl⟩

private def throughTube : C(PosRadius × (Circle × Circle), LinkComplement) :=
  ⟨fun p ↦ ⟨tubes 0 (tubeParameter p.1 p.2), tubeParameter_ne_core p.1 p.2⟩,
    ((tubes_isNeighborhood.neighborhood 0).isEmbedding.continuous.comp
      tubeParameter_continuous).subtype_mk _⟩

/-- A positive meridian circle of the selected tube in the spherical complement,
at any nonzero radius and fixed longitude (X l.953–961). -/
def knotTubeMeridianCircle (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1) (z : Circle) :
    C(Circle, LinkComplement) :=
  throughTube.comp ⟨fun w ↦ (⟨r, hr, hr'⟩, (w, z)),
    continuous_const.prodMk (continuous_id.prodMk continuous_const)⟩

/-- For fixed longitude, the selected normal circles vary continuously with their
positive radius and their meridian parameter (X l.953–961). -/
theorem continuous_knotTubeMeridianCircle (z : Circle) :
    Continuous (fun p : ↥(Ioc (0 : ℝ) 1) × Circle ↦
      knotTubeMeridianCircle p.1.val p.1.property.1 p.1.property.2 z p.2) :=
  throughTube.continuous.comp
    (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))


/-- The selected positive meridian at nonzero radius, in the same orientation as
the positive compact boundary circle (X l.953–961). -/
def knotTubeMeridian (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1) (z : Circle) :
    Path (knotTubeMeridianCircle r hr hr' z 1) (knotTubeMeridianCircle r hr hr' z 1) :=
  Circle.expLoop.map (knotTubeMeridianCircle r hr hr' z).continuous

/-- Given a neighborhood of a point on the surviving component, the positive tube meridian
at that longitude lies in the neighborhood for a suitable positive radius (X, lines 953–961). -/
theorem knotTubeMeridianCircle_range_subset (z : Circle)
    {U : Set AmbientSphere} (hU : U ∈ 𝓝 (link 0 z)) :
    ∃ r : ℝ, ∃ hr : 0 < r, ∃ hr' : r ≤ 1,
      ∀ w : Circle, (knotTubeMeridianCircle r hr hr' z w : AmbientSphere) ∈ U := by
  let f : ↥(closedBall (0 : ℂ) 1) → _ := fun x ↦ tubes 0 (x, z)
  have hc : Continuous f :=
    (tubes_isNeighborhood.neighborhood 0).isEmbedding.continuous.comp
      (continuous_id.prodMk continuous_const)
  let zeroDisc : ↥(closedBall (0 : ℂ) 1) := ⟨0, by simp⟩
  have he : f zeroDisc = link 0 z := (tubes_isNeighborhood.neighborhood 0).apply_zero z
  have hm : f ⁻¹' U ∈ 𝓝 zeroDisc := hc.continuousAt.preimage_mem_nhds (he ▸ hU)
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hm
  let r := min (ε / 2) 1
  have hr : 0 < r := lt_min (by positivity) zero_lt_one
  have hr' : r ≤ 1 := min_le_right _ _
  refine ⟨r, hr, hr', fun w ↦ hsub ?_⟩
  change dist (tubeParameter ⟨r, hr, hr'⟩ (w, z)).1 zeroDisc < ε
  rw [Subtype.dist_eq]
  change dist (r • (w : ℂ)) 0 < ε
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hr.le, Circle.norm_coe, mul_one]
  exact (min_le_left _ _).trans_lt (by linarith)

private theorem knotBoundary_eq_halfTube (q : Circle × Circle) :
    exteriorInComplement (boundaryMap 0 q) =
      knotTubeMeridianCircle (1 / 2) (by norm_num) (by norm_num) q.2 q.1 := by
  apply Subtype.ext
  change tubes 0 (SolidTorus.halve (SolidTorus.boundaryInclusion q)) =
    tubes 0 (tubeParameter ⟨1 / 2, by norm_num, by norm_num⟩ q)
  apply congrArg (tubes 0)
  apply Prod.ext
  · apply Subtype.ext
    rw [SolidTorus.coe_halve_fst]
    change (2⁻¹ : ℝ) • (q.1 : ℂ) = (1 / 2 : ℝ) • (q.1 : ℂ)
    rw [one_div]
  · rfl

private def boundaryMeridianCircle (z : Circle) : C(Circle, LinkComplement) :=
  exteriorInComplement.comp
    ((boundaryMap 0).comp ((ContinuousMap.id Circle).prodMk (ContinuousMap.const Circle z)))

private def tubeMeridianHomotopy {z w : Circle} (q : Path z w)
    (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1) :
    (boundaryMeridianCircle z).Homotopy (knotTubeMeridianCircle r hr hr' w) where
  toFun p := throughTube (⟨(1 - (p.1 : ℝ)) * (1 / 2) + (p.1 : ℝ) * r,
      by
        rcases eq_or_lt_of_le p.1.property.1 with h | h
        · rw [← h]
          norm_num
        · exact add_pos_of_nonneg_of_pos
            (mul_nonneg (sub_nonneg.mpr p.1.property.2) (by norm_num)) (mul_pos h hr),
      by
        nlinarith [mul_nonneg p.1.property.1 (sub_nonneg.mpr hr'),
          p.1.property.2]⟩, (p.2, q p.1))
  continuous_toFun := throughTube.continuous.comp
    (((show Continuous (fun p : I × Circle ↦ (1 - (p.1 : ℝ)) * (1 / 2) + (p.1 : ℝ) * r)
        by fun_prop).subtype_mk _).prodMk (continuous_snd.prodMk
          (q.continuous.comp continuous_fst)))
  map_zero_left u := by
    rw [show q 0 = z from q.source]
    change _ = exteriorInComplement (boundaryMap 0 (u, z))
    rw [knotBoundary_eq_halfTube]
    apply congrArg throughTube
    exact Prod.ext (Subtype.ext (by norm_num)) rfl
  map_one_left u := by
    rw [show q 1 = w from q.target]
    apply congrArg throughTube
    exact Prod.ext (Subtype.ext (by norm_num)) rfl

/-- Given a longitude path and a positive tube radius, use the punctured tube homotopy to
base the tube meridian at the compact meridian basepoint (X, lines 953–961). -/
def knotBoundaryToTubeMeridian {z w : Circle} (q : Path z w) (r : ℝ)
    (hr : 0 < r) (hr' : r ≤ 1) :
    Path (exteriorInComplement (knotMeridianBase z)) (knotTubeMeridianCircle r hr hr' w 1) :=
  (tubeMeridianHomotopy q r hr hr').evalAt 1

/-- Given a longitude path `q` and a positive tube radius `r ≤ 1`, the compact boundary
meridian and the radius-`r` tube meridian give the same positive class after change of
basepoint by the tube homotopy (X, lines 953–961). -/
theorem knotBoundaryToTubeMeridian_pathClass {z w : Circle} (q : Path z w) (r : ℝ)
    (hr : 0 < r) (hr' : r ≤ 1) :
    PathGroup.conjPath (knotBoundaryToTubeMeridian q r hr hr')
      (pathClass (knotTubeMeridian r hr hr' w)) =
        pathClass ((knotBoundaryMeridian z).map exteriorInComplement.continuous) := by
  have h := Path.Homotopic.map_trans_evalAt (tubeMeridianHomotopy q r hr hr') Circle.expLoop
  have he : Circle.expLoop.map (boundaryMeridianCircle z).continuous =
      (knotBoundaryMeridian z).map exteriorInComplement.continuous := by
    apply Path.ext
    funext t
    rfl
  rw [← he]
  exact conjPath_eq_of_homotopic h

end FourPlat

namespace MarkedSatellite

variable (p : ℕ) (hp : Odd p)

/-- The attaching-annulus basepoint is the image of the corresponding point on the
compact four-plat boundary (X l.857–870, l.953–961). -/
theorem fromLink_knotMeridianBase (t : I) :
    fromLink p hp (FourPlat.knotMeridianBase (longitudeArc t)) = meridionalAnnulus p hp (1, t) :=
  rfl

/-- The attaching-annulus path is exactly the image of the positive compact
four-plat boundary meridian (X l.857–870, l.953–961). -/
theorem satelliteAnnulusMeridian_eq_fromLink (t : I) :
    satelliteAnnulusMeridian p hp t =
      (FourPlat.knotBoundaryMeridian (longitudeArc t)).map (fromLink p hp).hom.continuous := by
  apply Path.ext
  funext u
  rfl

/-- In path order, the compact bar meridian is induced by the positive compact boundary
circle on the surviving component (X, lines 857–898 and 953–961). -/
theorem compactBarMeridian_eq_fromLink (t : I) :
    compactBarMeridian p hp t =
      PathGroup.map (fromLink p hp).hom (FourPlat.knotMeridianBase (longitudeArc t))
        (pathClass (FourPlat.knotBoundaryMeridian (longitudeArc t))) := by
  rw [PathGroup.map_pathClass, compactBarMeridian, satelliteAnnulusMeridian_eq_fromLink]
  rfl

/-- Passing from path order to composition order reverses the compact bar meridian
as a representative, with the longitude parameter unchanged (X l.857–898). -/
theorem pathGroupEquiv_compactBarMeridian (t : I) :
    pathGroupEquiv (compactBarMeridian p hp t) =
      FundamentalGroup.map (fromLink p hp).hom (FourPlat.knotMeridianBase (longitudeArc t))
        (FundamentalGroup.fromPath
          (.mk (FourPlat.knotBoundaryMeridian (longitudeArc t)).symm)) := by
  rw [compactBarMeridian, pathGroupEquiv_pathClass]
  have h := satelliteAnnulusMeridian_eq_fromLink p hp t
  erw [h, FundamentalGroup.map_fromPath, Path.map_symm]
  rfl

end MarkedSatellite
end ExoticS4.KnotBar.Satellite
