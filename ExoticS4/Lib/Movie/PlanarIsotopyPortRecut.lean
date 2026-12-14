/- Regular recuts along a planar isotopy of a spherical link projection (F l.596–605). -/
module

public import ExoticS4.Lib.Movie.MovingRegularPortRecut

/-!
A planar isotopy can be covered by a spatial isotopy that varies depth.
The full ordered normal equation is pulled back along the inverse spatial
isotopy and transported in the ordered normal coordinates. The decorated
words retain the same labelled vertex pieces and exterior.
-/

public noncomputable section

namespace ExoticS4.Movie.SmoothSphericalCrossings

open CategoryTheory Set Filter Function Gl2.Tangle TauCeti
open scoped ContDiff Manifold Topology

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "Plane" => ℝ × ℝ

/-- A smooth planar isotopy with fixed end collars (F l.587–601).
The determinant condition uses the usual orientation of the projection plane. -/
structure CollaredPlanarIsotopy where
  /-- The planar diffeomorphism at each movie height. -/
  atHeight : ℝ → Plane ≃ₘ^∞⟮𝓘(ℝ, Plane), 𝓘(ℝ, Plane)⟯ Plane
  /-- Smoothness jointly in the movie height and the planar point. -/
  smooth : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Plane)) 𝓘(ℝ, Plane) ∞
    (fun z : ℝ × Plane => atHeight z.1 z.2)
  /-- Both end collars are stationary. -/
  fixed : ∀ t : ℝ, t ≤ 1 / 4 ∨ 3 / 4 ≤ t → ∀ z, atHeight t z = z
  /-- The differential preserves the orientation of the plane. -/
  orientation : ∀ t z, 0 < crossingDet
    (fderiv ℝ (atHeight t) z (1, 0)) (fderiv ℝ (atHeight t) z (0, 1))

namespace CollaredPlanarIsotopy

private def lift (f : Plane → Plane) (z : E3) : E3 :=
  z + planeLift (f (plane z) - plane z)

private theorem height_planeLift (z : Plane) : height (planeLift z) = 0 := by
  simp [height, planeLift, EuclideanSpace.proj, EuclideanSpace.single]

private theorem plane_lift (f : Plane → Plane) (z : E3) : plane (lift f z) = f (plane z) := by
  simp [lift, rightInverse_plane _]

private theorem height_lift (f : Plane → Plane) (z : E3) : height (lift f z) = height z := by
  simp [lift, height_planeLift]

private theorem lift_inverse {f g : Plane → Plane} (h : LeftInverse g f) :
    LeftInverse (lift g) (lift f) :=
  fun z => point_eq_of_plane_height_eq
    (by simp only [plane_lift, h _]) (by simp only [height_lift])

private theorem contDiff_lift {f : Plane → Plane} (h : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (lift f) :=
  contDiff_id.add (planeLift.contDiff.comp ((h.comp plane.contDiff).sub plane.contDiff))

variable (A : CollaredPlanarIsotopy)

/-- Lift the moving planar coordinates to the original pole coordinates,
keeping the physical depth (F l.587–601, 1272–1275). -/
def spatial (t : ℝ) : E3 ≃ₘ^∞⟮𝓘(ℝ, E3), 𝓘(ℝ, E3)⟯ E3 where
  toEquiv :=
    { toFun := lift (A.atHeight t)
      invFun := lift (A.atHeight t).symm
      left_inv := lift_inverse (A.atHeight t).symm_apply_apply
      right_inv := lift_inverse (A.atHeight t).apply_symm_apply }
  contMDiff_toFun := (contDiff_lift (A.atHeight t).contMDiff.contDiff).contMDiff
  contMDiff_invFun := (contDiff_lift (A.atHeight t).symm.contMDiff.contDiff).contMDiff

/-- Projection takes the lifted ambient isotopy to the specified planar
isotopy (F l.582–601). -/
theorem plane_spatial (t : ℝ) (z : E3) : plane (A.spatial t z) = A.atHeight t (plane z) :=
  plane_lift _ _

/-- In the lifted isotopy, the over and under sheets keep their actual
depth at every level (F l.1272–1275). -/
theorem height_spatial (t : ℝ) (z : E3) : height (A.spatial t z) = height z :=
  height_lift _ _

private theorem spatial_fixed {t : ℝ} (h : t ≤ 1 / 4 ∨ 3 / 4 ≤ t) (z : E3) :
    A.spatial t z = z :=
  point_eq_of_plane_height_eq ((A.plane_spatial t z).trans (A.fixed t h _))
    (A.height_spatial t z)

private theorem spatial_smooth :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E3)) 𝓘(ℝ, E3) ∞
      (fun z : ℝ × E3 => A.spatial z.1 z.2) :=
  contMDiff_snd.add ((planeLift.contDiff (n := ∞)).contMDiff.comp
    ((A.smooth.comp (contMDiff_fst.prodMk (plane.contDiff.contMDiff.comp contMDiff_snd))).sub
      (plane.contDiff.contMDiff.comp contMDiff_snd)))

/-- At each height the two projected sheets coincide exactly when the
original labelled sheets coincide in projection (F l.582–601). -/
theorem projectedPoint_eq (L : FramedLink) (p : LinkPole L) (t : ℝ) (x y : Parameter L) :
    plane (A.spatial t (point L p x)) = plane (A.spatial t (point L p y)) ↔
      projectedPoint L p x = projectedPoint L p y := by
  rw [plane_spatial, plane_spatial]
  exact (A.atHeight t).injective.eq_iff

private theorem crossingDet_map (D : Plane →L[ℝ] Plane) (v w : Plane) :
    crossingDet (D v) (D w) =
      crossingDet (D (1, 0)) (D (0, 1)) * crossingDet v w := by
  have decomp (z : Plane) : z = z.1 • (1, 0) + z.2 • (0, 1) := by simp
  conv_lhs => rw [decomp v, decomp w]
  simp only [map_add, map_smul, crossingDet, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

private theorem transportedVelocity (L : FramedLink) (p : LinkPole L) (t : ℝ) (x : Parameter L) :
    deriv (fun u => plane (A.spatial t (point L p ⟨x.1, Circle.exp u⟩)))
        (Complex.arg x.2) =
      fderiv ℝ (A.atHeight t) (projectedPoint L p x) (blueVelocity L p x) := by
  let γ : ℝ → Plane := fun u => projectedPoint L p ⟨x.1, Circle.exp u⟩
  have hγ : ContDiff ℝ ∞ γ :=
    ((contMDiff_projectedPoint L p x.1).comp contMDiff_circleExp).contDiff
  have hD := (A.atHeight t).contMDiff.contDiff.differentiable (by simp) (γ (Complex.arg x.2))
  simpa only [plane_spatial, Function.comp_def, γ, Circle.exp_arg, Sigma.eta,
    blueVelocity, projectedPoint] using
    ((hD.hasFDerivAt.comp_hasDerivAt _ ((hγ.differentiable (by simp) _).hasDerivAt)).deriv)

/-- The mirrored crossing sign is unchanged when the planar diffeomorphism
moves both labelled crossing sheets (F l.1272–1283). -/
theorem mirroredSign_spatial {L : FramedLink} {p : LinkPole L} (t : ℝ) (c : Crossing L p) :
    let tangent := fun x : Parameter L =>
      deriv (fun u => plane (A.spatial t (point L p ⟨x.1, Circle.exp u⟩))) (Complex.arg x.2)
    signOfArea (crossingDet (tangent (underSheet c)) (tangent (overSheet c))) =
      mirroredSign c := by
  simp only [transportedVelocity, projected_over_eq_under c, mirroredSign]
  rw [crossingDet_map]
  simp only [signOfArea,
    mul_pos_iff_of_pos_left (A.orientation t (projectedPoint L p (underSheet c)))]

/-- The full ambient defining equation is pulled back by the inverse lift
at the actual height, including near every recut (F l.596–605, 692–700). -/
def trace (S : SurfaceData E3) : SurfaceData (SlabSpace E3) :=
  ⟨{z | (A.spatial z.1).symm z.2 ∈ S.carrier}, fun z => S.f ((A.spatial z.1).symm z.2)⟩

/-- Every spatial section of the lifted planar isotopy has the original set of
depths (F l.587–601, 1272–1275). -/
theorem depthImage_section (S : SurfaceData E3) (t : ℝ) :
    height '' (sectionAt (A.trace S) t).carrier = height '' S.carrier :=
  have hc : (sectionAt (A.trace S) t).carrier = A.spatial t '' S.carrier :=
    ((A.spatial t).toEquiv.image_eq_preimage_symm S.carrier).symm
  calc
    height '' (sectionAt (A.trace S) t).carrier = height '' (A.spatial t '' S.carrier) :=
      congrArg (height '' ·) hc
    _ = height '' S.carrier := by
      simp only [image_image, A.height_spatial]

/-- Both end collars retain the entire original spatial defining equation
(F l.587–601). -/
theorem sectionAt_eq_of_collar (S : SurfaceData E3) {t : ℝ}
    (h : t ≤ 1 / 4 ∨ 3 / 4 ≤ t) : sectionAt (A.trace S) t = S := by
  have hi (z : E3) : (A.spatial t).symm z = z :=
    (A.spatial t).symm_apply_eq.mpr (A.spatial_fixed h z).symm
  cases S
  simp only [sectionAt, trace, hi, preimage_ofPred_eq, ofPred_mem_eq]

private theorem plane_vertical : plane (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = 0 := by
  simp [plane, EuclideanSpace.proj, EuclideanSpace.single]

private theorem spatial_add_vertical (t : ℝ) (z : E3) (s : ℝ) :
    A.spatial t (z + s • EuclideanSpace.single 2 1) =
      A.spatial t z + s • EuclideanSpace.single 2 1 := by
  change lift _ _ = lift _ _ + _
  simp [lift, plane_vertical, add_right_comm]

/-- Pulling back the entire normal equation along the lift also preserves its
vertical framing coordinate at the same positively oriented parameter
(F l.1276–1279). -/
theorem verticalCoordinate_spatial (L : FramedLink) (p : LinkPole L) (t : ℝ)
    (i : Fin (SphericalLinkCircles.count L)) (z : Circle) :
    let S : SurfaceData E3 := ⟨range (point L p), normalEquation L p⟩
    normalComplex (fderiv ℝ (sectionAt (A.trace S) t).f
      (A.spatial t (point L p ⟨i, z⟩)) (EuclideanSpace.single 2 1)) =
      verticalCoordinate L p i z := by
  dsimp only [verticalCoordinate]
  congr 1
  let b := point L p ⟨i, z⟩
  let v : E3 := EuclideanSpace.single 2 1
  let F := (sectionAt (A.trace ⟨range (point L p), normalEquation L p⟩) t).f
  have hN := ((contDiffAt_normalEquation L p i z).differentiableAt (by simp)).hasFDerivAt
  have hInv : DifferentiableAt ℝ (A.spatial t).symm (A.spatial t b) :=
    (A.spatial t).symm.contMDiff.contDiff.differentiable (by simp) _
  have hBase : DifferentiableAt ℝ (normalEquation L p) ((A.spatial t).symm (A.spatial t b)) :=
    by
    simpa only [Diffeomorph.symm_apply_apply] using hN.differentiableAt
  have hF : DifferentiableAt ℝ F (A.spatial t b) := hBase.comp (A.spatial t b) hInv
  have hline (x : E3) : HasDerivAt (fun u : ℝ => x + u • v) v 0 := by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hF' : HasFDerivAt F (fderiv ℝ F (A.spatial t b)) (A.spatial t b + (0 : ℝ) • v) := by
    simpa only [zero_smul, add_zero] using hF.hasFDerivAt
  have hN' : HasFDerivAt (normalEquation L p) (fderiv ℝ (normalEquation L p) b)
      (b + (0 : ℝ) • v) := by
    simpa only [zero_smul, add_zero] using hN
  have hleft := (hF'.comp_hasDerivAt 0 (hline (A.spatial t b))).deriv
  have hright := (hN'.comp_hasDerivAt 0 (hline b)).deriv
  have heq (u : ℝ) : F (A.spatial t b + u • v) = normalEquation L p (b + u • v) := by
    change normalEquation L p ((A.spatial t).symm (A.spatial t b + u • v)) = _
    rw [← A.spatial_add_vertical t b u, Diffeomorph.symm_apply_apply]
  simpa only [Function.comp_def, zero_smul, add_zero] using
    hleft.symm.trans ((congrArg (fun f : ℝ → E2 => deriv f 0) (funext heq)).trans hright)

/-- A uniformly compactly supported spatial motion agrees with the lifted
planar isotopy near the entire moving carrier. The normal equation agrees
as an ambient germ, including at the collars (F l.587–605, 692–700). -/
theorem exists_spatialTransport (S : SurfaceData E3) (hS : IsCompact S.carrier) :
    ∃ P : SpatialTransport E3 0 (∅ : Set E3), (A.trace S).SameGerm (P.movingTrace S) := by
  obtain ⟨r, hr⟩ := hS.isBounded.subset_closedBall 0
  obtain ⟨P, hP⟩ := exists_exactSpatialTransport A.spatial_smooth
    (fun t => ⟨(A.spatial t).isImmersion, (A.spatial t).toHomeomorph.isEmbedding⟩)
    (isCompact_closedBall (0 : E3) (r + 1)) (c := 1 / 4) (d := 3 / 4)
    (fun t ht x _ => (A.spatial_fixed (Or.inl ht) x).trans
      (A.spatial_fixed (Or.inl le_rfl) x).symm)
    (fun t ht x _ => (A.spatial_fixed (Or.inr ht) x).trans
      (A.spatial_fixed (Or.inr le_rfl) x).symm)
    (by norm_num) (C := ∅) isClosed_empty (by simp) 0
  let U := Metric.ball (0 : E3) (r + 1)
  have hSU : S.carrier ⊆ U := hr.trans (Metric.closedBall_subset_ball (by linarith))
  have hm (t : ℝ) {z : E3} (hz : z ∈ U) : P.motion t z = A.spatial t z := by
    simpa only [A.spatial_fixed (t := 0) (Or.inl (by norm_num))] using
      hP t z (Metric.ball_subset_closedBall hz)
  have hinv (t : ℝ) (z : E3) (hz : (A.spatial t).symm z ∈ U) :
      (P.motion t).symm z = (A.spatial t).symm z :=
    (P.motion t).symm_apply_eq.mpr ((hm t hz).trans ((A.spatial t).apply_symm_apply z)).symm
  refine ⟨P, ⟨?_, ?_⟩⟩
  · ext z
    change (A.spatial z.1).symm z.2 ∈ S.carrier ↔ (P.motion z.1).symm z.2 ∈ S.carrier
    refine ⟨fun hz => (hinv z.1 z.2 (hSU hz)).symm ▸ hz, fun hz => ?_⟩
    have he := (hm z.1 (hSU hz)).symm.trans ((P.motion z.1).apply_symm_apply z.2)
    exact ((A.spatial z.1).symm_apply_eq.mpr he.symm).symm ▸ hz
  · have hc := (Diffeomorph.contMDiff_symm_family (f := A.spatial) A.spatial_smooth
      (by simp)).continuous
    have hnear : ∀ᶠ z in 𝓝ˢ (A.trace S).carrier, (A.spatial z.1).symm z.2 ∈ U :=
      (Metric.isOpen_ball.preimage hc).mem_nhdsSet.mpr (fun _ hz => hSU hz)
    exact hnear.mono fun z hz => congrArg S.f (hinv z.1 z.2 hz).symm

/-- At a moved still the images of the original vertex pieces and exterior
cover exactly the moving diagram, with the original labelled pieces
(F l.596–605, 1195–1196, 1272–1275). -/
theorem range_exterior_union_vertices {L : FramedLink} {p : LinkPole L}
    {K : projectionVertices L p → Set Plane} (hK : ∀ w, IsVertexSquare L p w (K w))
    (hdisj : Pairwise (fun w z => Disjoint (K w) (K z))) (t : ℝ) :
    A.atHeight t '' range (exteriorWebMap (hK := hK) (hdisj := hdisj)) ∪
      (⋃ w, A.atHeight t '' (vertexPiece hK w).projectedTrace) =
      range (fun x => plane (A.spatial t (point L p x))) := by
  rw [← image_iUnion, ← image_union, SmoothSphericalCrossings.range_exterior_union_vertices]
  rw [← range_comp]
  simp only [comp_def, plane_spatial, projectedPoint]

/-- The original port pairing identifies the two copies of each transported
physical point (F l.1195–1196, 1272–1275). -/
theorem physicalGluing_port {L : FramedLink} {p : LinkPole L}
    {K : projectionVertices L p → Set Plane} (hK : ∀ w, IsVertexSquare L p w (K w))
    (hdisj : Pairwise (fun w z => Disjoint (K w) (K z))) (t : ℝ)
    (x : VertexLabel hK ⊕ ExteriorArc (K := K) (hK := hK) (hdisj := hdisj)) :
    A.atHeight t (physicalPort hK hdisj true x).val =
      A.atHeight t (physicalPort hK hdisj false (physicalGluing hK hdisj x)).val :=
  congrArg (fun q : squarePorts L p K => A.atHeight t q.val)
    (SmoothSphericalCrossings.physicalGluing_port hK hdisj x)

private def dilationScale (t : ℝ) : ℝ := 1 + BandTranslation.bump t

private theorem dilationScale_pos (t : ℝ) : 0 < dilationScale t :=
  lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right BandTranslation.bump.nonneg)

/-- A collared planar dilation that preserves depth in its spatial lift.
This gives a regular example in which the planar diagrams change scale
(F l.596–605). -/
def planarDilation : CollaredPlanarIsotopy where
  atHeight t :=
    { toEquiv := Equiv.smulRight (dilationScale_pos t).ne'
      contMDiff_toFun := (contDiff_id.const_smul (dilationScale t)).contMDiff
      contMDiff_invFun := (contDiff_id.const_smul (dilationScale t)⁻¹).contMDiff }
  smooth := (contMDiff_const.add
    (BandTranslation.bump.contDiff.contMDiff.comp contMDiff_fst)).smul contMDiff_snd
  fixed t ht z := by
    change dilationScale t • z = z
    simp [dilationScale, BandTranslation.bump_zero ht]
  orientation t z := by
    change 0 < crossingDet (fderiv ℝ (fun y : Plane => dilationScale t • y) z (1, 0))
      (fderiv ℝ (fun y : Plane => dilationScale t • y) z (0, 1))
    rw [fderiv_fun_const_smul differentiableAt_fun_id, fderiv_fun_id]
    simpa only [smul_apply, ContinuousLinearMap.id_apply, crossingDet,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one, mul_zero, zero_mul, sub_zero] using
      mul_pos (dilationScale_pos t) (dilationScale_pos t)

/-- The middle planar distance between any two projected points doubles.
This planar isotopy is available to the recut comparison even when the
projected stills have different distances (F l.596–605). -/
theorem planarDilation_midpoint_dist (z w : E3) :
    dist (plane (planarDilation.spatial (1 / 2) z)) (plane (planarDilation.spatial (1 / 2) w)) =
      2 * dist (plane z) (plane w) := by
  have hs : dilationScale (1 / 2) = 2 := by
    norm_num [dilationScale, BandTranslation.bump.one_of_mem_closedBall (x := 1 / 2)
      (by norm_num [BandTranslation.bump])]
  simp only [plane_spatial]
  change dist (dilationScale (1 / 2) • plane z) (dilationScale (1 / 2) • plane w) = _
  rw [hs, dist_smul₀, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]

end CollaredPlanarIsotopy

/-- A collared spatial isotopy covering a collared planar isotopy. The depth
coordinate can move within each projection fibre. The ordered normal
coordinates can also undergo a time-dependent invertible linear change
(F l.596–605, 692–700, 1272–1279). -/
structure CollaredProjectionIsotopy where
  /-- The planar isotopy of the labelled projection. -/
  planar : CollaredPlanarIsotopy
  /-- The spatial coordinate change at each level. -/
  spatial : ℝ → E3 ≃ₘ^∞⟮𝓘(ℝ, E3), 𝓘(ℝ, E3)⟯ E3
  /-- Smoothness jointly in time and space. -/
  spatial_smooth : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E3)) 𝓘(ℝ, E3) ∞
    (fun z : ℝ × E3 => spatial z.1 z.2)
  /-- The spatial map covers the specified planar map. -/
  plane_spatial : ∀ t z, plane (spatial t z) = planar.atHeight t (plane z)
  /-- The spatial map fixes both end collars. -/
  spatial_fixed : ∀ t : ℝ, t ≤ 1 / 4 ∨ 3 / 4 ≤ t → ∀ z, spatial t z = z
  /-- The change of ordered normal coordinates at each level. -/
  normal : ℝ → E2 ≃L[ℝ] E2
  /-- The normal coordinate change is smooth jointly in time and normal coordinates. -/
  normal_smooth : ContDiff ℝ ∞ (fun z : ℝ × E2 => normal z.1 z.2)
  /-- The normal coordinate change fixes both end collars. -/
  normal_fixed : ∀ t : ℝ, t ≤ 1 / 4 ∨ 3 / 4 ≤ t → ∀ n, normal t n = n

namespace CollaredProjectionIsotopy

/-- The depth-preserving lift with the original ordered normal coordinates
is a special case (F l.596–605). -/
def ofPlanar (A : CollaredPlanarIsotopy) : CollaredProjectionIsotopy where
  planar := A
  spatial := A.spatial
  spatial_smooth := A.spatial_smooth
  plane_spatial := A.plane_spatial
  spatial_fixed _ := A.spatial_fixed
  normal _ := ContinuousLinearEquiv.refl ℝ E2
  normal_smooth := contDiff_snd
  normal_fixed _ _ _ := rfl

/-- The entire defining equation is pulled back to the moving point and
changed in the ordered normal coordinates (F l.596–605, 692–700). -/
@[expose] def trace (A : CollaredProjectionIsotopy) (S : SurfaceData E3) :
    SurfaceData (SlabSpace E3) :=
  ⟨{z | (A.spatial z.1).symm z.2 ∈ S.carrier},
    fun z => A.normal z.1 (S.f ((A.spatial z.1).symm z.2))⟩

/-- Restricting to an end collar recovers the entire original defining
equation, as well as the spatial carrier (F l.587–601, 692–700). -/
theorem sectionAt_eq_of_collar (A : CollaredProjectionIsotopy) (S : SurfaceData E3) {t : ℝ}
    (h : t ≤ 1 / 4 ∨ 3 / 4 ≤ t) : sectionAt (A.trace S) t = S := by
  have hi (z : E3) : (A.spatial t).symm z = z :=
    (A.spatial t).symm_apply_eq.mpr (A.spatial_fixed t h z).symm
  cases S
  simp only [sectionAt, trace, hi, A.normal_fixed t h, preimage_ofPred_eq, ofPred_mem_eq]

/-- The special lift retains the original geometric trace
(F l.596–605, 692–700). -/
theorem ofPlanar_trace (A : CollaredPlanarIsotopy) (S : SurfaceData E3) :
    (ofPlanar A).trace S = A.trace S := by
  unfold trace ofPlanar CollaredPlanarIsotopy.trace
  rfl

end CollaredProjectionIsotopy

end ExoticS4.Movie.SmoothSphericalCrossings

namespace ExoticS4.Movie.SmoothSphericalCrossings.RegularPort

open CategoryTheory Set Gl2.Tangle

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {L : FramedLink} {p : LinkPole L}
  {K : projectionVertices L p → Set (ℝ × ℝ)}
  {hK : ∀ v, IsVertexSquare L p v (K v)}
  (hdisj : Pairwise (fun v w => Disjoint (K v) (K w)))
  {i : Fin (Nat.card (projectionVertices L p))} (g : RegularPort hK i)
  {R : Type} [CommRing R] (P : Gl2.Pigments R) (k : Type)
  [CommRing k] [Algebra k R] [Invertible (2 : R)]

local notation "B" => MorseModel.closedBoundary
local notation "D" s => g.framed hdisj P k (Prod.fst s) (Prod.snd s)
/-- The spatial carrier and its full ordered normal equation in the pole
coordinates (F l.596–598, 1276–1279). -/
@[expose] def projectionProfile (L : FramedLink) (p : LinkPole L) : SurfaceData E3 :=
  ⟨range (point L p), normalEquation L p⟩

local notation "profile" => projectionProfile L p

/-- On a regular subband the planar isotopy carries the labelled disks and
exterior, with the original crossing order. The displayed expressions differ
by the chosen subdivisions on the two sides of the regular port (F l.596–605). -/
inductive PlanarIsotopyClip :
    {C : Type} → (boundary : DiagramBoundary C) → AdditionalKind Empty →
    FramedDiagram P k boundary → FramedDiagram P k boundary → Type
  | band (A : CollaredProjectionIsotopy) (l r : ℝ) (ordered : l ≤ r) (s t : Bool × Bool) :
      PlanarIsotopyClip B .planarIsotopy (D s) (D t)

/-- Interpret the clip as its spatial isotopy with the full ordered normal
equation, restricted to the specified closed interval (F l.587–601, 692–700). -/
def PlanarIsotopyClip.trace {C : Type} {B' : DiagramBoundary C} {kind : AdditionalKind Empty}
    {X Y : FramedDiagram P k B'} :
    PlanarIsotopyClip hdisj g P k B' kind X Y → SurfaceData (SlabSpace E3)
  | .band A l r _ _ _ => traceOn (A.trace profile) (Icc l r)

/-- The elementary planar-isotopy clips at the regular port (F l.596–605). -/
def planarIsotopyTemplates : LocalTemplates P k Empty where
  additional := PlanarIsotopyClip hdisj g P k
  morse _ _ _ _ := Empty
  exterior _ := Empty

/-- With the original crossing order fixed by the planar isotopy, the map
removes the source subdivisions and inserts the target subdivisions using
the signed cylinders of the actual reglued webs (F l.1272–1283). -/
def PlanarIsotopyClip.recut {C : Type} {B' : DiagramBoundary C} {kind : AdditionalKind Empty}
    {X Y : FramedDiagram P k B'} :
    PlanarIsotopyClip hdisj g P k B' kind X Y → MovieTool.Recut X.diagram Y.diagram
  | .band _ _ _ _ s t => (g.translatedSubdivision hdisj P k s).reverse.then
      (g.translatedSubdivision hdisj P k t)

/-- Evaluate these geometric clips by the computed recut cylinders
(F l.599–605, 1272–1283). -/
def planarIsotopyEvaluator : (g.planarIsotopyTemplates hdisj P k).SignedEvaluator :=
  fun e => e.model.recut.iso.hom

local notation "eval" => LocalTemplates.SignedEvaluator.eventMap
  (g.planarIsotopyEvaluator hdisj P k)
local notation "T" => g.planarIsotopyTemplates hdisj P k

/-- Read any finite subdivision of the actual band, marking each shared
still once for both adjacent clips (F l.596–605, 692–700). -/
def planarIsotopyMovie (A : CollaredProjectionIsotopy) (mark : ℝ → Bool × Bool) :
    {l r : ℝ} → FramedMovie.ProductCuts l r → (s t : Bool × Bool) → FramedMovie T (D s) (D t)
  | l, r, .single h, s, t => .additional .planarIsotopy
      ⟨g.transport hdisj P k s.1 s.2 t.1 t.2, .band A l r h s t⟩
  | _, _, .split (m := m) left right, s, t =>
      (planarIsotopyMovie A mark left s (mark m)).then (planarIsotopyMovie A mark right (mark m) t)

/-- Paste the ambient traces of the same clips at their common height
levels (F l.596–605, 692–700). -/
def planarIsotopyMovieTrace (A : CollaredProjectionIsotopy) (mark : ℝ → Bool × Bool) :
    {l r : ℝ} → FramedMovie.ProductCuts l r → (s t : Bool × Bool) → SurfaceData (SlabSpace E3)
  | l, r, .single h, s, t => (PlanarIsotopyClip.band A l r h s t :
      PlanarIsotopyClip hdisj g P k B .planarIsotopy (D s) (D t)).trace
  | _, _, .split (m := m) left right, s, t =>
      pasteAt m (planarIsotopyMovieTrace A mark left s (mark m))
        (planarIsotopyMovieTrace A mark right (mark m) t)

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- All finite cuttings paste to the same carrier and full defining equation
on the closed interval, including near every new seam (F l.596–605, 692–700). -/
theorem planarIsotopyMovieTrace_eq (A : CollaredProjectionIsotopy) (mark : ℝ → Bool × Bool)
    {l r : ℝ} (cuts : FramedMovie.ProductCuts l r) (s t : Bool × Bool) :
    g.planarIsotopyMovieTrace hdisj P k A mark cuts s t = traceOn (A.trace profile) (Icc l r) := by
  induction cuts generalizing s t with
  | single => rfl
  | split left right ihl ihr =>
    simp only [planarIsotopyMovieTrace, ihl, ihr, pasteAt, traceOn, SurfaceData.restrictRegion,
      ite_self, ← inter_union_distrib_left, ← preimage_union,
      Icc_union_Icc_eq_Icc left.ordered right.ordered]

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- One supported spatial motion realizes every finite cutting, rebased
at the actual lower section of its band (F l.587–605, 692–700). -/
theorem planarIsotopyMovie_realized (A : CollaredPlanarIsotopy) :
    ∃ motion : SpatialTransport E3 0 (∅ : Set E3),
      ∀ (mark : ℝ → Bool × Bool) {l r : ℝ} (cuts : FramedMovie.ProductCuts l r)
        (s t : Bool × Bool), Nonempty (RelativeSlabRealization
          (productTrace (sectionAt (motion.movingTrace profile) l) (Icc l r))
          (g.planarIsotopyMovieTrace hdisj P k (.ofPlanar A) mark cuts s t) (univ ×ˢ ∅)) := by
  obtain ⟨motion, hm⟩ := A.exists_spatialTransport profile (BandTranslation.compact_range_point L p)
  refine ⟨motion, fun mark l r cuts s t => ?_⟩
  obtain ⟨realization⟩ := motion.exists_realization_recut profile l r
  rw [g.planarIsotopyMovieTrace_eq hdisj P k (.ofPlanar A) mark cuts s t]
  rw [CollaredProjectionIsotopy.ofPlanar_trace]
  exact ⟨{ realization with germ := (traceOn_sameGerm hm (Icc l r)).trans realization.germ }⟩

/-- The elementary cylinders cancel on the signed chain complexes at every
shared still (F l.599–605, 1272–1283). -/
theorem planarIsotopyMovie_rawMap (A : CollaredProjectionIsotopy) (mark : ℝ → Bool × Bool)
    {l r : ℝ} (cuts : FramedMovie.ProductCuts l r) (s t : Bool × Bool) :
    (g.planarIsotopyMovie hdisj P k A mark cuts s t).rawMap eval =
      (g.translatedSubdivision hdisj P k s).iso.inv ≫
        (g.translatedSubdivision hdisj P k t).iso.hom := by
  induction cuts generalizing s t with
  | single => rfl
  | split left right ihl ihr =>
    simp only [planarIsotopyMovie, FramedMovie.rawMap_then, ihl, ihr, Category.assoc,
      Iso.hom_inv_id_assoc]

/-- The two actual decorated words have common endpoint diagrams and
attaching words. Their factorizations are valid for every evaluator
(F l.596–605). -/
def planarIsotopyLocalMove (A A' : CollaredProjectionIsotopy) {l r : ℝ}
    (left right : FramedMovie.ProductCuts l r) (markLeft markRight : ℝ → Bool × Bool)
    (s t : Bool × Bool) {X Z : FramedDiagram P k B} (before : FramedMovie T X (D s))
    (after : FramedMovie T (D t) Z) :
    SphericalLocalMove
      (before.then ((g.planarIsotopyMovie hdisj P k A markLeft left s t).then after))
      (before.then ((g.planarIsotopyMovie hdisj P k A' markRight right s t).then after)) where
  Port := Empty
  exterior := .hole
  source := (D s).diagram
  target := (D t).diagram
  left := (g.planarIsotopyMovie hdisj P k A markLeft left s t).toAlgebra
  right := (g.planarIsotopyMovie hdisj P k A' markRight right s t).toAlgebra
  before := before.toAlgebra
  after := after.toAlgebra
  left_word _ := rfl
  right_word _ := rfl

/-- The signed local words are chain homotopic on the common endpoint
complexes. This is the local comparison used by the spherical evaluator
(F l.599–605, 1272–1283). -/
theorem planarIsotopyLocalMove_homotopic (A A' : CollaredProjectionIsotopy) {l r : ℝ}
    (left right : FramedMovie.ProductCuts l r) (markLeft markRight : ℝ → Bool × Bool)
    (s t : Bool × Bool) {X Z : FramedDiagram P k B} (before : FramedMovie T X (D s))
    (after : FramedMovie T (D t) Z) :
    let move := g.planarIsotopyLocalMove hdisj P k A A' left right markLeft markRight s t before
      after
    Cx.Homotopic (move.left.map eval) (move.right.map eval) :=
  Cx.Homotopic.of_eq ((g.planarIsotopyMovie_rawMap hdisj P k A markLeft left s t).trans
    (g.planarIsotopyMovie_rawMap hdisj P k A' markRight right s t).symm)

/-- At any cut height the subdivision marks are transported as actual
points on the same labelled spatial strands (F l.596–605, 1272–1279). -/
def planarMarkedPoints (A : CollaredProjectionIsotopy) (a : ℝ)
    (s : Bool × Bool) : Set E3 :=
  (fun x => A.spatial a (point L p x)) '' (g.markedBand hdisj a a s.1 s.2).2

/-- Each marked subdivision point belongs to the actual moving section
(F l.596–605, 1272–1279). -/
theorem planarMarkedPoints_subset (A : CollaredProjectionIsotopy) (a : ℝ) (s : Bool × Bool) :
    g.planarMarkedPoints hdisj A a s ⊆ (sectionAt (A.trace profile) a).carrier := by
  rintro _ ⟨x, _, rfl⟩
  exact ⟨x, ((A.spatial a).symm_apply_apply (point L p x)).symm⟩

private theorem planarMarkedPoints_union (A : CollaredProjectionIsotopy) (a : ℝ)
    (s t : Bool × Bool) :
    g.planarMarkedPoints hdisj A a (s.1 || t.1, s.2 || t.2) =
      g.planarMarkedPoints hdisj A a s ∪ g.planarMarkedPoints hdisj A a t := by
  obtain ⟨si, so⟩ := s
  obtain ⟨ti, tout⟩ := t
  cases si <;> cases so <;> cases ti <;> cases tout <;>
    simp [planarMarkedPoints, markedBand, union_comm]

/-- Two planar-isotopy readings of the same framed germ with the same
labelled subdivision points admit a decorated common refinement. At each
shared level keep the union of the marked subdivisions. Both comparisons
retain the full germ and supply the local word factorizations for task 21
(F l.596–605, 692–700, 1272–1283). -/
theorem planarIsotopyCommonRefinement (A A' : CollaredProjectionIsotopy) {l r : ℝ}
    (hgerm : (traceOn (A'.trace profile) (Icc l r)).SameGerm
      (traceOn (A.trace profile) (Icc l r)))
    (hmark : ∀ a side, A'.spatial a (point L p (g.cutParameter hdisj side)) =
      A.spatial a (point L p (g.cutParameter hdisj side)))
    (left right : FramedMovie.ProductCuts l r) (markLeft markRight : ℝ → Bool × Bool)
    (s t : Bool × Bool) {X Z : FramedDiagram P k B} (before : FramedMovie T X (D s))
    (after : FramedMovie T (D t) Z) :
    let mark := fun a => ((marksAt left markLeft a).1 || (marksAt right markRight a).1,
      (marksAt left markLeft a).2 || (marksAt right markRight a).2)
    ∃ cuts : FramedMovie.ProductCuts l r,
      cuts.cutHeights = left.cutHeights ∪ right.cutHeights ∧
      (∀ a ∈ cuts.cutHeights, g.planarMarkedPoints hdisj A a (mark a) =
        g.planarMarkedPoints hdisj A a (marksAt left markLeft a) ∪
          g.planarMarkedPoints hdisj A' a (marksAt right markRight a)) ∧
      (g.planarIsotopyMovieTrace hdisj P k A markLeft left s t).SameGerm
        (g.planarIsotopyMovieTrace hdisj P k A mark cuts s t) ∧
      (g.planarIsotopyMovieTrace hdisj P k A' markRight right s t).SameGerm
        (g.planarIsotopyMovieTrace hdisj P k A mark cuts s t) ∧
      Nonempty (SphericalLocalMove
        (before.then ((g.planarIsotopyMovie hdisj P k A markLeft left s t).then after))
        (before.then ((g.planarIsotopyMovie hdisj P k A mark cuts s t).then after))) ∧
      Nonempty (SphericalLocalMove
        (before.then ((g.planarIsotopyMovie hdisj P k A' markRight right s t).then after))
        (before.then ((g.planarIsotopyMovie hdisj P k A mark cuts s t).then after))) := by
  dsimp only
  obtain ⟨cuts, hc⟩ := left.exists_commonRefinement right
  let mark := fun a => ((marksAt left markLeft a).1 || (marksAt right markRight a).1,
    (marksAt left markLeft a).2 || (marksAt right markRight a).2)
  have hpoints (a : ℝ) (m : Bool × Bool) :
      g.planarMarkedPoints hdisj A' a m = g.planarMarkedPoints hdisj A a m := by
    obtain ⟨mi, mo⟩ := m
    cases mi <;> cases mo <;> simp [planarMarkedPoints, markedBand, hmark]
  have href := g.planarIsotopyMovieTrace_eq hdisj P k A mark cuts s t
  refine ⟨cuts, hc, ?_, ?_, ?_,
    ⟨g.planarIsotopyLocalMove hdisj P k A A left cuts markLeft mark s t before after⟩,
    ⟨g.planarIsotopyLocalMove hdisj P k A' A right cuts markRight mark s t before after⟩⟩
  · intro a _
    rw [hpoints a]
    exact g.planarMarkedPoints_union hdisj A a (marksAt left markLeft a) (marksAt right markRight a)
  · rw [g.planarIsotopyMovieTrace_eq hdisj P k A markLeft left s t, href]
  · rwa [g.planarIsotopyMovieTrace_eq hdisj P k A' markRight right s t, href]

end ExoticS4.Movie.SmoothSphericalCrossings.RegularPort
