module

public import ExoticS4.Lib.Gluing.TorusPairDisk
public import ExoticS4.Lib.Gluing.VacuumLiftExtension
public import ExoticS4.Paper.PageEstimate.Geometry

/-! # The product-framed circle in a page disk -/

public noncomputable section

namespace ExoticS4.PageCalculation.PageDiskCircle

open Set Filter
open scoped Manifold ContDiff Topology unitInterval

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private abbrev coord (i : Fin 3) : E3 →L[ℝ] ℝ := EuclideanSpace.proj i

/-- The framed zero locus of the round unit circle in a planar disk. The
ordered normal coordinates are increasing radius and page height
(compare X l.3924–3932, l.7006). -/
def equation (x : EuclideanSpace ℝ (Fin 3)) : E2 := !₂[x 0 ^ 2 + x 1 ^ 2 - 1, x 2]

/-- The circle before placement (X l.7006). -/
def circle : Set (EuclideanSpace ℝ (Fin 3)) := equation ⁻¹' {0}

private theorem equation_fst (x : E3) : equation x 0 = x 0 ^ 2 + x 1 ^ 2 - 1 := rfl
private theorem equation_snd (x : E3) : equation x 1 = x 2 := rfl

private theorem mem_circle (x : E3) :
    x ∈ circle ↔ x 0 ^ 2 + x 1 ^ 2 = 1 ∧ x 2 = 0 := by
  change equation x = 0 ↔ _
  rw [PiLp.ext_iff, Fin.forall_fin_two]
  simp [equation_fst, equation_snd, sub_eq_zero]

private theorem circle_nonempty : circle.Nonempty :=
  ⟨!₂[1, 0, 0], (mem_circle _).mpr (by norm_num)⟩

private theorem equation_smooth : ContDiff ℝ ∞ equation := by
  apply (contDiff_piLp 2).mpr
  intro i
  fin_cases i
  · change ContDiff ℝ ∞ (fun x => coord 0 x ^ 2 + coord 1 x ^ 2 - 1)
    fun_prop
  · exact (coord 2).contDiff


private def derivative (x : E3) : E3 →L[ℝ] E2 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![(2 * x 0) • coord 0 + (2 * x 1) • coord 1, coord 2])

private theorem hasFDerivAt_equation (x : E3) : HasFDerivAt equation (derivative x) x := by
  refine (PiLp.hasFDerivAt_toLp 2
    (![x 0 ^ 2 + x 1 ^ 2 - 1, x 2])).comp x (hasFDerivAt_pi.mpr ?_)
  intro i
  fin_cases i
  · simpa [pow_one] using
      ((((coord 0).hasFDerivAt.pow 2).add ((coord 1).hasFDerivAt.pow 2)).sub_const (1 : ℝ)
        : HasFDerivAt _ _ x)
  · exact (coord 2).hasFDerivAt

private theorem equation_regular {x : E3} (hx : x ∈ circle) :
    Function.Surjective (mfderiv (𝓡 3) 𝓘(ℝ, E2) equation x) := by
  rw [mfderiv_eq_fderiv, (hasFDerivAt_equation x).fderiv]
  change Function.Surjective (derivative x : E3 → E2)
  intro z
  refine ⟨!₂[z 0 / 2 * x 0, z 0 / 2 * x 1, z 1], ?_⟩
  have hnorm := ((mem_circle x).mp hx).1
  have hradial : (2 * x 0) * (z 0 / 2 * x 0) + (2 * x 1) * (z 0 / 2 * x 1) = z 0 := by
    linear_combination z 0 * hnorm
  apply PiLp.ext
  intro i
  fin_cases i
  · exact hradial
  · rfl

/-- At time zero the normal map has no zeros, even on the disk. At
time one it is the product-framed circle equation. -/
private def family (z : unitInterval × E3) : E2 :=
  !₂[z.2 0 ^ 2 + z.2 1 ^ 2 - 1 + 2 * (1 - (z.1 : ℝ)), z.2 2]

private theorem family_continuous : Continuous family := by
  unfold family
  fun_prop

private def cutoff (z : unitInterval × E3) : ℝ := max 0 (1 / 4 - ‖family z‖)

private theorem cutoff_ne_zero_iff {z : unitInterval × E3} :
    cutoff z ≠ 0 ↔ ‖family z‖ < 1 / 4 := by
  simp [cutoff, ne_eq, not_le]

private theorem family_coord_le (z : unitInterval × E3) (i : Fin 2) :
    |family z i| ≤ ‖family z‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (family z) i

private theorem no_cutoff_at_zero (x : E3) : cutoff (0, x) = 0 := by
  by_contra hx
  have le := family_coord_le (0, x) 0
  change |x 0 ^ 2 + x 1 ^ 2 - 1 + 2 * (1 - 0)| ≤ ‖family (0, x)‖ at le
  have habs := le_abs_self (x 0 ^ 2 + x 1 ^ 2 - 1 + 2 * (1 - 0))
  nlinarith [cutoff_ne_zero_iff.mp hx, sq_nonneg (x 0), sq_nonneg (x 1)]

private def collapseFamily : C(unitInterval × E3, OnePoint E2) :=
  ⟨fun z => TorusPairDisk.radialValue (family z) (cutoff z),
    TorusPairDisk.continuous_radialValue family_continuous
      (continuous_const.max (continuous_const.sub family_continuous.norm)) (by
        intro z hd hv
        simp [cutoff, hv] at hd)⟩

private theorem family_one (x : E3) : family (1, x) = equation x := by
  apply PiLp.ext
  intro i
  fin_cases i
  · change x 0 ^ 2 + x 1 ^ 2 - 1 + 2 * (1 - 1) = x 0 ^ 2 + x 1 ^ 2 - 1
    ring
  · rfl

private theorem support_bound {z : unitInterval × E3} (hz : cutoff z ≠ 0) : ‖z.2‖ < 2 := by
  have h₀ := (family_coord_le z 0).trans_lt (cutoff_ne_zero_iff.mp hz)
  have h₁ := (family_coord_le z 1).trans_lt (cutoff_ne_zero_iff.mp hz)
  change |z.2 0 ^ 2 + z.2 1 ^ 2 - 1 + 2 * (1 - (z.1 : ℝ))| < 1 / 4 at h₀
  change |z.2 2| < 1 / 4 at h₁
  have hplane : z.2 0 ^ 2 + z.2 1 ^ 2 < 5 / 4 := by
    linarith [(abs_lt.mp h₀).2, z.1.property.2]
  have hzsq : z.2 2 ^ 2 < 1 / 16 := by
    have h := abs_lt.mp h₁
    nlinarith [mul_pos (sub_pos.mpr h.2) (sub_pos.mpr h.1)]
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  exact (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)).2 (by linarith)

private theorem cutoff_circle {x : E3} (hx : x ∈ circle) : cutoff (1, x) ≠ 0 := by
  have hx' : equation x = 0 := hx
  simp [cutoff, family_one, hx']

/-- The lift given by the local birth of the circle. Its whole path is
constant outside the radius-two ball (F l.220–228, X l.231–237, l.7006). -/
def lift (S : ThomModel) :
    FramedLift S (⟨circle, equation⟩ : SurfaceData (EuclideanSpace ℝ (Fin 3))) where
  collapse := collapseFamily.comp ⟨fun x => (1, x), continuous_const.prodMk continuous_id⟩
  tube := {x | cutoff (1, x) ≠ 0}
  isOpen_tube := by
    simp only [cutoff_ne_zero_iff]
    have hc : Continuous fun x => ‖family (1, x)‖ :=
      equation_smooth.continuous.norm.congr fun x => congrArg norm (family_one x).symm
    exact isOpen_lt hc continuous_const
  carrier_subset := fun _ hx => cutoff_circle hx
  normal x hx := by
    have hpos : 0 < cutoff (1, x) :=
      lt_of_le_of_ne (le_max_left _ _) (Ne.symm hx)
    exact ⟨_, inv_pos.mpr hpos, by simp [collapseFamily, TorusPairDisk.radialValue,
      ne_of_gt hpos, family_one]⟩
  zero_fiber := by
    ext x
    change TorusPairDisk.radialValue (family (1, x)) (cutoff (1, x)) = ↑(0 : E2) ↔
      equation x = 0
    by_cases hx : cutoff (1, x) = 0
    · simp [TorusPairDisk.radialValue, hx, show equation x ≠ 0 from fun h => cutoff_circle h hx]
    · simp [TorusPairDisk.radialValue, hx, family_one]
  outside x hx := by
    have hz : cutoff (1, x) = 0 := not_not.mp hx
    simp [collapseFamily, TorusPairDisk.radialValue, hz]
  path :=
    ⟨S.sphere.comp collapseFamily, fun x => by
      simp [collapseFamily, TorusPairDisk.radialValue, no_cutoff_at_zero, S.sphere_infty],
      fun _ => rfl⟩

private theorem lift_path_of_norm_ge {S : ThomModel} (t : unitInterval)
    {x : E3} (hx : 2 ≤ ‖x‖) :
    (lift S).path (t, x) = S.zero := by
  have hz : cutoff (t, x) = 0 :=
    not_ne_iff.mp fun h => (not_lt_of_ge hx) (support_bound (z := (t, x)) h)
  change S.sphere (TorusPairDisk.radialValue (family (t, x)) (cutoff (t, x))) = S.zero
  simp [TorusPairDisk.radialValue, hz, S.sphere_infty]

private theorem circle_norm {x : E3} (hx : x ∈ circle) : ‖x‖ = 1 := by
  obtain ⟨hxy, hz⟩ := (mem_circle x).mp hx
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs, hz, hxy]

private theorem circle_compact : IsCompact circle := by
  have ha : IsClosed circle := isClosed_singleton.preimage equation_smooth.continuous
  exact (isCompact_closedBall (0 : E3) 1).of_isClosed_subset ha
    (fun x hx => by simp [Metric.mem_closedBall, circle_norm hx])

open DGCat

variable {k : Type} [Field k] {R : DGCat k} {pt : R.Obj}

/-- A local product chart at a disk in the first page. The equatorial disk lies
in the placed page, and the circle avoids the prescribed cuts (X l.6764–6783,
l.6886–6887). The scale is chosen so the birth fits in the chart. -/
structure ProductChart (G : PageTestGeometry R pt) where
  /-- A smooth chart of the open exterior containing the radius-two ball. -/
  place : letI := G.pages.collars.charted
    PartialDiffeomorph (𝓡 3) (𝓡 3) (EuclideanSpace ℝ (Fin 3)) G.inside ∞
  /-- The chart includes the support of the entire bounding lift. -/
  ball_source : Metric.closedBall 0 2 ⊆ place.source
  /-- The chart places the equatorial disk in the first page. -/
  disk_in_page : place '' {x | ‖x‖ ≤ 1 ∧ x 2 = 0} ⊆ range (G.pages.place 0)
  /-- The circle misses every collar slice at its marked central level. -/
  circle_clear : ∀ t, Disjoint (place '' circle) (G.pages.collars.slice t 0)

namespace ProductChart

variable {G : PageTestGeometry R pt} (D : ProductChart G)

/-- Use the smooth atlas of the marked cut geometry for the page chart
(X l.6764–6783). -/
local instance : ChartedSpace (EuclideanSpace ℝ (Fin 3)) G.inside := G.pages.collars.charted

private def ambient (x : E3) : G.Exterior := (D.place x).val

private def closedBallImage : Set G.Exterior := D.ambient '' Metric.closedBall 0 2

private theorem circle_in_ball : circle ⊆ Metric.closedBall (0 : E3) 2 :=
  fun x hx => by simp [Metric.mem_closedBall, circle_norm hx]

private theorem circle_in_page : D.place '' circle ⊆ range (G.pages.place 0) :=
  image_subset_iff.mpr fun x hx =>
    D.disk_in_page ⟨x, ⟨(circle_norm hx).le, ((mem_circle x).mp hx).2⟩, rfl⟩

private theorem ballImage_inside : D.closedBallImage ⊆ G.inside :=
  fun _ ⟨x, _, hx⟩ => hx ▸ (D.place x).property

private theorem closed_ballImage [T2Space G.Exterior] : IsClosed D.closedBallImage :=
  ((isCompact_closedBall (0 : E3) 2).image_of_continuousOn
    (continuous_subtypeVal.comp_continuousOn
      (D.place.toOpenPartialHomeomorph.continuousOn.mono D.ball_source))).isClosed

private theorem image_ball_interior {x : E3} (hx : ‖x‖ < 2) :
    D.ambient x ∈ interior D.closedBallImage := by
  have hOpen : IsOpen (D.ambient '' Metric.ball 0 2) := by
    change IsOpen ((Subtype.val ∘ D.place) '' Metric.ball 0 2)
    rw [image_comp]
    exact G.inside_open.isOpenMap_subtypeVal _
      (D.place.toOpenPartialHomeomorph.isOpen_image_of_subset_source Metric.isOpen_ball
        (Metric.ball_subset_closedBall.trans D.ball_source))
  exact interior_maximal (image_mono Metric.ball_subset_closedBall) hOpen
    ⟨x, by simpa [Metric.mem_ball] using hx, rfl⟩

private def coords : C(D.closedBallImage, E3) :=
  let into : C(D.closedBallImage, G.inside) :=
    ⟨fun x => ⟨x, D.ballImage_inside x.property⟩, continuous_subtypeVal.subtype_mk _⟩
  ⟨D.place.symm ∘ into, D.place.symm.toOpenPartialHomeomorph.continuousOn.comp_continuous
    into.continuous fun x => by
      obtain ⟨y, hy, he⟩ := x.property
      have he' : D.place y = into x := Subtype.ext he
      exact he' ▸ D.place.toOpenPartialHomeomorph.map_source (D.ball_source hy)⟩

private theorem coords_at_image {x : E3} (hx : x ∈ Metric.closedBall 0 2) :
    D.coords ⟨D.ambient x, ⟨x, hx, rfl⟩⟩ = x :=
  D.place.toOpenPartialHomeomorph.left_inv (D.ball_source hx)

open Classical in
/-- The circle as framed data in the full exterior (X l.6873–6875, l.7006). -/
def link : SurfaceData G.Exterior :=
  ⟨D.ambient '' circle, fun x => if hx : x ∈ G.inside then equation (D.place.symm ⟨x, hx⟩) else 0⟩

/-- The full exterior link lies in its interior (X l.6871–6875). -/
theorem link_inside : D.link.carrier ⊆ G.inside :=
  (image_mono circle_in_ball).trans D.ballImage_inside

/-- The placed circle is nonempty (X l.7006). -/
theorem link_nonempty : D.link.carrier.Nonempty := circle_nonempty.image _

private theorem pullback_link :
    D.link.pullback (Subtype.val : D.closedBallImage → G.Exterior) =
      (⟨circle, equation⟩ : SurfaceData E3).pullback D.coords := by
  unfold SurfaceData.pullback
  rw [SurfaceData.mk.injEq]
  constructor
  · ext x
    obtain ⟨y, hy, he⟩ := x.property
    have h : x = ⟨D.ambient y, ⟨y, hy, rfl⟩⟩ := Subtype.ext he.symm
    subst x
    change D.ambient y ∈ D.ambient '' circle ↔
      D.coords ⟨D.ambient y, ⟨y, hy, rfl⟩⟩ ∈ circle
    rw [D.coords_at_image hy]
    refine ⟨?_, fun hc => ⟨y, hc, rfl⟩⟩
    rintro ⟨z, hz, hzy⟩
    have hzy' := D.place.toOpenPartialHomeomorph.injOn
      (D.ball_source (circle_in_ball hz)) (D.ball_source hy) (Subtype.ext hzy)
    exact hzy' ▸ hz
  · classical
    funext x
    change (if hx : x.val ∈ G.inside then equation (D.place.symm ⟨x.val, hx⟩) else 0) =
      equation (D.place.symm ⟨x.val, D.ballImage_inside x.property⟩)
    exact dite_eq_left (D.ballImage_inside x.property)

private def chartLift : FramedLift G.thom
    (D.link.pullback (Subtype.val : D.closedBallImage → G.Exterior)) := by
  let L := (lift G.thom).pullback D.coords
  exact {
    collapse := L.collapse
    tube := L.tube
    isOpen_tube := L.isOpen_tube
    carrier_subset := by rw [D.pullback_link]; exact L.carrier_subset
    normal := by rw [D.pullback_link]; exact L.normal
    zero_fiber := by rw [D.pullback_link]; exact L.zero_fiber
    outside := L.outside
    path := L.path }

private theorem coords_mem_interior (x : D.closedBallImage) (hx : ‖D.coords x‖ < 2) :
    x.val ∈ interior D.closedBallImage := by
  obtain ⟨y, hy, he⟩ := x.property
  have h : x = ⟨D.ambient y, ⟨y, hy, rfl⟩⟩ := Subtype.ext he.symm
  subst x
  rw [D.coords_at_image hy] at hx
  exact D.image_ball_interior hx

/-- The bounding lift transported along the chart, extended by the vacuum on
the rest of the exterior (X l.231–237, l.6873–6875). -/
def exteriorLift [T2Space G.Exterior] : FramedLift G.thom D.link :=
  FramedLift.extendVacuum D.closed_ballImage (image_mono circle_in_ball) D.chartLift
    (fun x hx => D.coords_mem_interior x (support_bound (z := (1, D.coords x)) hx))
    (fun t x hx => by
      have hnorm : 2 ≤ ‖D.coords x‖ := le_of_not_gt (fun h => hx (D.coords_mem_interior x h))
      exact lift_path_of_norm_ge (S := G.thom) t hnorm)

private theorem pullback_carrier :
    (D.link.pullback (Subtype.val : G.inside → G.Exterior)).carrier = D.place '' circle := by
  ext x
  exact ⟨fun ⟨y, hy, he⟩ => ⟨y, hy, Subtype.ext he⟩,
    fun ⟨y, hy, he⟩ => ⟨y, hy, congrArg Subtype.val he⟩⟩

private theorem framing {x : G.inside} (hx : x ∈ D.place '' circle) :
    letI := G.pages.collars.charted
    ContMDiffAt (𝓡 3) 𝓘(ℝ, E2) ∞ (D.link.pullback Subtype.val).f x ∧
    Function.Surjective (mfderiv (𝓡 3) 𝓘(ℝ, E2) (D.link.pullback Subtype.val).f x) ∧
    (D.place '' circle =ᶠ[𝓝 x] (D.link.pullback Subtype.val).f ⁻¹' {0}) := by
  obtain ⟨y, hy, rfl⟩ := hx
  have hs := D.ball_source (circle_in_ball hy)
  have ht := D.place.toOpenPartialHomeomorph.map_source hs
  have hy' := D.place.toOpenPartialHomeomorph.left_inv hs
  have hn := PartialDiffeomorph.isLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ D.place.symm ht
  have hf : (D.link.pullback (Subtype.val : G.inside → G.Exterior)).f =
      equation ∘ D.place.symm := by
    classical
    funext z
    change (if hz : z.val ∈ G.inside then equation (D.place.symm ⟨z.val, hz⟩) else 0) =
      equation (D.place.symm z)
    exact dite_eq_left z.property
  rw [hf]
  have hc := equation_smooth.contMDiff.contMDiffAt (x := D.place.symm (D.place y))
  have hmd : ContMDiffAt (𝓡 3) (𝓡 3) ∞ D.place.symm (D.place y) :=
    D.place.symm.contMDiffOn_toFun.contMDiffAt
      (D.place.toOpenPartialHomeomorph.open_target.mem_nhds ht)
  refine ⟨hc.comp _ hmd, ?_, ?_⟩
  · rw [mfderiv_comp _ (hc.mdifferentiableAt (by simp)) (hn.mdifferentiableAt (by simp))]
    have he : D.place.symm (D.place y) = y := hy'
    have hy'' : D.place.symm (D.place y) ∈ circle := by rwa [he]
    exact (equation_regular hy'').comp (hn.mfderivToContinuousLinearEquiv (by simp)).surjective
  · filter_upwards [D.place.toOpenPartialHomeomorph.open_target.mem_nhds ht] with z hz
    change z ∈ D.place '' circle ↔ equation (D.place.symm z) = 0
    refine ⟨?_, fun h => ⟨D.place.symm z, h, D.place.toOpenPartialHomeomorph.right_inv hz⟩⟩
    rintro ⟨w, hw, rfl⟩
    exact (congrArg equation
      (D.place.toOpenPartialHomeomorph.left_inv (D.ball_source (circle_in_ball hw)))).trans hw

private def adapted [T2Space G.Exterior] (one : G.pages.collars.numColors = 1) :
    G.pages.collars.AdaptedPresentation where
  wire _ := (D.link.pullback (Subtype.val : G.inside → G.Exterior)).carrier
  wire_disjoint := by
    have : Subsingleton (Fin G.pages.collars.numColors) := by rw [one]; infer_instance
    exact fun _ _ h => (h (Subsingleton.elim _ _)).elim
  compact _ := by
    rw [D.pullback_carrier]
    exact circle_compact.image_of_continuousOn
      (D.place.toOpenPartialHomeomorph.continuousOn.mono (circle_in_ball.trans D.ball_source))
  surface := D.link.pullback Subtype.val
  carrier_eq := by
    have : Nonempty (Fin G.pages.collars.numColors) := by rw [one]; infer_instance
    exact (Set.iUnion_const _).symm
  framed _ _ hx := by
    simpa only [D.pullback_carrier] using D.framing (D.pullback_carrier ▸ hx)
  lift := D.exteriorLift.pullback ⟨Subtype.val, continuous_subtypeVal⟩
  colorLift _ := D.exteriorLift.pullback ⟨Subtype.val, continuous_subtypeVal⟩
  singleColor_lift _ _ := HEq.rfl
  transverse t i := by
    have h := D.circle_clear t
    rw [← D.pullback_carrier] at h
    refine ⟨?_, ?_⟩
    · change Finite ↑((D.link.pullback (Subtype.val : G.inside → G.Exterior)).carrier ∩
        G.pages.collars.slice t 0)
      rw [disjoint_iff_inter_eq_empty.mp h]
      infer_instance
    · intro x hx
      exact (Set.disjoint_left.mp h hx ⟨(x, 0), by simp, rfl⟩).elim

/-- The first page carries the product-framed circle and the second is empty.
The supplied lift is a full exterior lift (X l.6833–6839, l.6871–6876). -/
def presentation [T2Space G.Exterior] (one : G.pages.collars.numColors = 1) :
    G.pages.PairPresentation where
  curve i := if i = 0 then G.pages.place 0 ⁻¹' (D.place '' circle) else ∅
  framed := D.adapted one
  carrier_eq := by
    change (D.link.pullback (Subtype.val : G.inside → G.Exterior)).carrier = _
    rw [D.pullback_carrier]
    ext x
    rw [mem_iUnion]
    have hs := image_preimage_eq_of_subset D.circle_in_page
    refine ⟨fun hx => ⟨0, by simpa only [ite_true] using (hs.symm ▸ hx)⟩, ?_⟩
    rintro ⟨i, hi⟩
    fin_cases i
    · exact hs ▸ hi
    · simp at hi

/-- The circle presentation is disjoint from both nodes (X l.6886–6887). -/
theorem presentation_disjoint [T2Space G.Exterior] (one : G.pages.collars.numColors = 1)
    (i : Fin 2) :
    Disjoint (D.presentation one).framed.surface.carrier
      (G.pages.collars.slice (G.pages.node i) 0) := by
  have h := D.circle_clear (G.pages.node i)
  rw [← D.pullback_carrier] at h
  exact h

private theorem width_zero [T2Space G.Exterior] (one : G.pages.collars.numColors = 1)
    (i : Fin 2) : (D.presentation one).width i = 0 := by
  simp [PlacedPages.PairPresentation.width, PlacedPages.PairPresentation.feet,
    disjoint_iff_inter_eq_empty.mp (D.presentation_disjoint one i)]

/-- The identity retract of the entire assigned circle is admitted by the label
type. Its position is minimal because both node counts vanish (compare
X l.6833–6839 with l.3922–3933). -/
def label [T2Space G.Exterior] (one : G.pages.collars.numColors = 1) : G.Label where
  presentation := D.presentation one
  minimal i q _ := D.width_zero one i ▸ Nat.zero_le (q.width i)
  link := D.link
  link_inside := D.link_inside
  link_surface := rfl
  lift := D.exteriorLift
  lift_inside := HEq.rfl
  simple := G.read D.link D.exteriorLift
  incl := G.C.id _
  proj := G.C.id _
  incl_closed := G.C.id_closed _
  proj_closed := G.C.id_closed _
  incl_deg := G.C.id_deg _
  proj_deg := G.C.id_deg _
  split := G.C.id_compL _ _ _

/-- The test uses the whole placed circle with its bounding lift (X l.6837–6839). -/
theorem label_test [T2Space G.Exterior] (one : G.pages.collars.numColors = 1) :
    G.test (D.label one) = vacuumHom G.vacuum (G.read D.link D.exteriorLift) := by
  rfl

/-- The two node counts for the identity label are zero (X l.6886–6887). -/
theorem label_nodeInt [T2Space G.Exterior] (one : G.pages.collars.numColors = 1) :
    G.nodeInt (D.label one) = (0, 0) :=
  Prod.ext (D.width_zero one 0) (D.width_zero one 1)

end ProductChart

end ExoticS4.PageCalculation.PageDiskCircle
