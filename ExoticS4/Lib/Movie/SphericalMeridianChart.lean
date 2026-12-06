module

public import ExoticS4.Lib.Movie.PoleMeridian
public import ExoticS4.Lib.Movie.PoleExteriorPlacement
import TauCeti.Analysis.Calculus.ImplicitFunction.Basic
import TauCeti.Geometry.Manifold.Diffeomorph.Germ

/-!
# A straight meridian in the actual spherical link chart

The normal coordinates are the original ordered defining map. A complement
to its two derivatives supplies the tangent coordinate. Extend the local
coordinate germ to the whole pole-free chart, then choose a ball on which
the actual link is exactly the straight axis. See F l.589–598 and MWW
Lemma 4.11.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set Filter Function Metric TauCeti
open scoped Manifold ContDiff Topology

local instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by simp⟩
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "Sphere" => sphere (0 : E4) 1

/-- The ordered normal coordinates in the straightened three-space. -/
def meridianNormal (x : E3) : E2 := WithLp.toLp 2 ![x 1, x 2]

private def normalAndTangent : (E2 × ℝ) ≃L[ℝ] E3 :=
  (show (E2 × ℝ) ≃ₗ[ℝ] E3 from
    { toFun z := WithLp.toLp 2 ![z.2, z.1 0, z.1 1]
      invFun z := (meridianNormal z, z 0)
      left_inv z := by
        refine Prod.ext ?_ rfl
        ext j
        fin_cases j <;> simp [meridianNormal]
      right_inv z := by
        ext j
        fin_cases j <;> simp [meridianNormal]
      map_add' x y := by
        ext j
        fin_cases j <;> rfl
      map_smul' a x := by
        ext j
        fin_cases j <;> rfl }).toContinuousLinearEquiv

private theorem meridianNormal_normalAndTangent (z : E2 × ℝ) :
    meridianNormal (normalAndTangent z) = z.1 :=
  congrArg Prod.fst (normalAndTangent.left_inv z)

/-- A straightened chart on the entire complement of the original reference
pole. In its local ball it reads the full frame in its ordered coordinates.
F l.589–598 and MWW Lemma 4.11. -/
structure SphericalMeridianChart {L : FramedLink} (p : LinkPole L) (x : p.support) where
  /-- The straightening diffeomorphism of `E3`. -/
  coordinates : E3 ≃ₘ⟮𝓘(ℝ, E3), 𝓘(ℝ, E3)⟯ E3
  centered : coordinates x = 0
  /-- The radius of the local ball on which the frame is read. -/
  radius : ℝ
  radius_pos : 0 < radius
  normal_on_ball : ∀ z ∈ ball 0 radius,
    p.equation (coordinates.symm z) = meridianNormal z
  support_on_ball : ∀ z ∈ ball 0 radius,
    coordinates.symm z ∈ p.support ↔ meridianNormal z = 0

namespace SphericalMeridianChart

variable {L : FramedLink} {p : LinkPole L} {x : p.support}

private theorem exists_coordinates (p : LinkPole L) (x : p.support) :
    ∃ Φ : E3 ≃ₘ⟮𝓘(ℝ, E3), 𝓘(ℝ, E3)⟯ E3, Φ x = 0 ∧
      ∀ᶠ y in 𝓝 (x : E3), meridianNormal (Φ y) = p.equation y := by
  let D := fderiv ℝ p.equation x
  obtain ⟨q, e, he⟩ := ContinuousLinearMap.exists_isInvertible_prod_ker_of_surjective
    (p.surjective_fderiv_equation x.property)
  have hdim : Module.finrank ℝ D.ker = 1 := by
    have h : 3 = 2 + Module.finrank ℝ D.ker := by
      simpa only [Module.finrank_prod, finrank_euclideanSpace_fin] using e.toLinearEquiv.finrank_eq
    omega
  let k : D.ker ≃L[ℝ] ℝ :=
    (LinearEquiv.ofFinrankEq _ _ (hdim.trans (Module.finrank_self ℝ).symm)).toContinuousLinearEquiv
  let A := (e.trans ((ContinuousLinearEquiv.refl ℝ E2).prodCongr k)).trans normalAndTangent
  let g : E3 → E3 := fun y => normalAndTangent (p.equation y, k (q (y - x)))
  have hD : HasFDerivAt g (A : E3 →L[ℝ] E3) x := by
    have hLinear : (A : E3 →L[ℝ] E3) = (normalAndTangent : (E2 × ℝ) →L[ℝ] E3).comp
        (D.prod ((k : D.ker →L[ℝ] ℝ).comp q)) := by
      ext y : 1
      change normalAndTangent ((e y).1, k (e y).2) = normalAndTangent (D y, k (q y))
      rw [show e y = (D y, q y) from congrArg (fun M : E3 →L[ℝ] E2 × D.ker => M y) he]
    rw [hLinear]
    exact normalAndTangent.hasFDerivAt.comp (x : E3)
      (((p.contDiffAt_equation x.property).differentiableAt (by simp)).hasFDerivAt.prodMk
        (k.hasFDerivAt.comp (x : E3) (q.hasFDerivAt.comp (x : E3)
          ((hasFDerivAt_id (x : E3)).sub_const (x : E3)))))
  have hSmooth : ∀ᶠ y in 𝓝 (x : E3), ContDiffAt ℝ ∞ g y := by
    obtain ⟨V, hV, hcone, hfn⟩ := eventually_nhdsSet_iff_exists.mp L.smooth
    have hnear := p.contDiff_lift.continuous.continuousAt.eventually
      (hV.mem_nhds (hcone x.property.1))
    refine hnear.mono fun y hy => normalAndTangent.contDiff.contDiffAt.comp y ?_
    exact ((hfn _ hy).comp y p.contDiff_lift.contDiffAt).prodMk
      (k.contDiff.contDiffAt.comp y (q.contDiff.contDiffAt.comp y
        (contDiff_id.contDiffAt.sub contDiffAt_const)))
  have hDet : (fderiv ℝ g x).det ≠ 0 := by
    rw [hD.fderiv]
    exact (LinearEquiv.isUnit_det' A.toLinearEquiv).ne_zero
  obtain ⟨Φ, _, _, _, hΦ⟩ := exists_diffeomorph_eventuallyEq_of_det_fderiv_ne_zero
    (by simp : (1 : ℕ∞) ≤ ⊤) hSmooth hDet
  have hzero : p.equation x = 0 := L.f_eq_zero _ x.property.1
  refine ⟨Φ, ?_, hΦ.mono fun y hy => ?_⟩
  · rw [hΦ.self_of_nhds]
    simp [g, hzero, normalAndTangent]
  · rw [hy]
    exact meridianNormal_normalAndTangent _

/-- Every point of an actual framed link admits a straightened meridian
chart, keeping both normal coordinates on an open ball (F l.589–598). -/
theorem exists_at (p : LinkPole L) (x : p.support) : Nonempty (SphericalMeridianChart p x) := by
  obtain ⟨Φ, h₀, hΦ⟩ := exists_coordinates p x
  obtain ⟨U, hU⟩ := p.exists_equation_open
  let V : Set E3 := interior {y | meridianNormal (Φ y) = p.equation y} ∩ U
  have hV : IsOpen V := isOpen_interior.inter U.isOpen
  have hxV : (x : E3) ∈ V :=
    ⟨mem_interior_iff_mem_nhds.mpr hΦ, ((hU x).mp x.property).1⟩
  obtain ⟨ρ, hρ, hρV⟩ := Metric.isOpen_iff.mp (Φ.toHomeomorph.isOpenMap _ hV) 0
    ⟨x, hxV, h₀⟩
  have hpre (z : E3) (hz : z ∈ ball 0 ρ) : Φ.symm z ∈ V := by
    rcases hρV hz with ⟨y, hy, rfl⟩
    change Φ.symm (Φ y) ∈ V
    rwa [Φ.symm_apply_apply]
  have hNormal (z : E3) (hz : z ∈ ball 0 ρ) :
      p.equation (Φ.symm z) = meridianNormal z := by
    simpa only [Φ.apply_symm_apply] using (interior_subset (hpre z hz).1).symm
  exact ⟨⟨Φ, h₀, ρ, hρ, hNormal, fun z hz => by
    rw [hU, hNormal z hz]
    exact ⟨And.right, fun hz' => ⟨(hpre z hz).2, hz'⟩⟩⟩⟩

/-- Lift a point of the straightened chart to the original sphere. -/
def lift (C : SphericalMeridianChart p x) (z : E3) : Sphere :=
  (stereographic' 3 p.point).symm (C.coordinates.symm z)

/-- The lifted straightened chart is smooth and retains distinct points. -/
theorem contMDiff_lift (C : SphericalMeridianChart p x) :
    ContMDiff (𝓡 3) (𝓡 3) ∞ C.lift :=
  (isSmoothEmbedding_stereographic'_symm p.point).contMDiff.comp C.coordinates.symm.contMDiff

/-- The finite source chart gives no identification of distinct points. -/
theorem lift_injective (C : SphericalMeridianChart p x) : Injective C.lift :=
  (isSmoothEmbedding_stereographic'_symm (n := 3) (k := ∞) p.point).isEmbedding.injective.comp
    C.coordinates.symm.injective

/-- The entire framed link in the straightened source coordinates, including
its arbitrary exterior and the original ordered defining equation. -/
def sourceData (C : SphericalMeridianChart p x) : SurfaceData E3 where
  carrier := {z | (C.lift z : E4) ∈ linkSupport L}
  f z := L.f (C.lift z)

/-- The straightened chart retains the compactness of the whole link. -/
theorem isCompact_source (C : SphericalMeridianChart p x) : IsCompact C.sourceData.carrier := by
  have h : C.sourceData.carrier = C.coordinates '' p.support := by
    ext z
    change C.coordinates.symm z ∈ p.support ↔ z ∈ C.coordinates '' p.support
    exact ⟨fun hz => ⟨C.coordinates.symm z, hz, C.coordinates.apply_symm_apply z⟩,
      fun ⟨y, hy, he⟩ => he ▸ ((C.coordinates.symm_apply_apply y).symm ▸ hy)⟩
  rw [h]
  exact p.isCompact_support.image C.coordinates.continuous

/-- Every actual link point occurs in the straightened source chart. -/
theorem exists_sourcePoint (C : SphericalMeridianChart p x) (u : linkSupport L) :
    ∃ z ∈ C.sourceData.carrier, (C.lift z : E4) = u := by
  let z := C.coordinates (p.project u)
  have hz : (C.lift z : E4) = u := by
    change p.lift (C.coordinates.symm (C.coordinates (p.project u))) = u
    rw [C.coordinates.symm_apply_apply, p.lift_project]
  exact ⟨z, show (C.lift z : E4) ∈ linkSupport L from hz.symm ▸ u.property, hz⟩

/-- The normal values in the ball are the original spherical values. -/
theorem lift_normal (C : SphericalMeridianChart p x) {z : E3} (hz : z ∈ ball 0 C.radius) :
    L.f (C.lift z) = meridianNormal z :=
  C.normal_on_ball z hz

/-- The ball around the centre contains only the straight strand of the
actual link and includes every point of that strand in the ball. -/
theorem lift_mem_link_iff (C : SphericalMeridianChart p x) {z : E3}
    (hz : z ∈ ball 0 C.radius) :
    (C.lift z : E4) ∈ linkSupport L ↔ meridianNormal z = 0 :=
  C.support_on_ball z hz

private theorem norm_normal_plane (w : E2) :
    ‖(WithLp.toLp 2 ![0, w 0, w 1] : E3)‖ = ‖w‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two]

/-- Any smaller round disk in the straightened normal plane lifts to a
positive meridian of the actual framed link (MWW Lemma 4.11).
On the entire disk its two defining values are exactly the scaled coordinates. -/
theorem exists_positiveDisk (C : SphericalMeridianChart p x) {r : ℝ} (hr : 0 < r)
    (hsmall : r < C.radius) :
    ∃ M : PositiveMeridianDisk L,
      ∀ w, M.disk w = C.lift (WithLp.toLp 2 ![0, (r • w) 0, (r • w) 1]) := by
  let z : E2 → E3 := fun w => normalAndTangent (r • w, 0)
  have hz (w : E2) : z w = WithLp.toLp 2 ![0, (r • w) 0, (r • w) 1] := rfl
  have hball (w : E2) (hw : w ∈ closedBall 0 1) : z w ∈ ball 0 C.radius := by
    rw [mem_ball_zero_iff, hz, norm_normal_plane, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    exact (mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.mp hw)).trans_lt hsmall
  have hnormal : (fun w : E2 => L.f (C.lift (z w))) =ᶠ[𝓝 (0 : E2)] (fun w => r • w) :=
    Filter.mem_of_superset (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) fun w hw =>
      (C.lift_normal (hball w (ball_subset_closedBall hw))).trans
        (meridianNormal_normalAndTangent _)
  have hinj : Injective z := fun a b hab =>
    (smul_right_injective E2 hr.ne') (congrArg Prod.fst (normalAndTangent.injective hab))
  have hderiv : fderiv ℝ (fun w : E2 => L.f (C.lift (z w))) 0 =
      r • ContinuousLinearMap.id ℝ E2 :=
    hnormal.fderiv_eq.trans (((ContinuousLinearMap.id ℝ E2).hasFDerivAt).const_smul r).fderiv
  refine ⟨{
    disk := fun w => C.lift (z w)
    smooth := (isSmoothEmbedding_stereographic'_symm p.point).contMDiff.comp
      (C.coordinates.symm.contMDiff.comp
        (normalAndTangent.contDiff.contMDiff.comp
          ((contDiff_id.const_smul r).prodMk contDiff_const).contMDiff))
    injective := fun a _ b _ hab => hinj (C.coordinates.symm.injective
      ((isSmoothEmbedding_stereographic'_symm (n := 3) (k := ∞) p.point).isEmbedding.injective hab))
    meets := fun w hw => (C.lift_mem_link_iff (hball w hw)).trans (by
      change meridianNormal (normalAndTangent (r • w, 0)) = 0 ↔ w = 0
      rw [meridianNormal_normalAndTangent, smul_eq_zero]
      simp [hr.ne'])
    positive := by
      rw [hderiv]
      change 0 < LinearMap.det (r • LinearMap.id)
      simpa using pow_pos hr (Module.finrank ℝ E2)
  }, fun w => congrArg C.lift (hz w)⟩

/-- F l.590–598 and MWW Definition 4.10. Every finite source point
away from the moving pole reads with the actual carrier and full normal
values of the spherical cylinder. This includes off-link points. -/
theorem fixedLinkTrace_at_source (C : SphericalMeridianChart p x)
    {S : TopologicalSpace.Opens ℝ} (A : PolePlacement S) (q : LinkPole L)
    (t : S) {z : E3} (hz : C.lift z ≠ A.pole q.point t) :
    let y := (t, A.project q.point (t, C.lift z))
    (y ∈ (A.fixedLinkTrace q).carrier ↔ z ∈ C.sourceData.carrier) ∧
      (A.fixedLinkTrace q).f y = C.sourceData.f z :=
  A.fixedLinkTrace_at_project q t (C.lift z) hz

/-- The placed source projection is jointly smooth off the moving pole. -/
theorem contMDiffAt_project_source (C : SphericalMeridianChart p x)
    {S : TopologicalSpace.Opens ℝ} (A : PolePlacement S) (q : LinkPole L)
    (y : S × E3) (hy : C.lift y.2 ≠ A.pole q.point y.1) :
    ContMDiffAt ((𝓘(ℝ, ℝ)).prod (𝓡 3)) (𝓡 3) ∞
      (fun z : S × E3 => A.project q.point (z.1, C.lift z.2)) y :=
  (A.contMDiffAt_project q.point (y.1, C.lift y.2) hy).comp
    (f := fun z : S × E3 => (z.1, C.lift z.2)) y
    (contMDiff_fst.prodMk (C.contMDiff_lift.comp contMDiff_snd)).contMDiffAt

open PolePlacement

/-- F l.590–598 and MWW Definition 4.10. In the straightened chart, the
actual sphere motion can be chosen with the round meridian as its pole.
The input to the punctured cylinder is the original spherical link. -/
theorem exists_round_pole (C : SphericalMeridianChart p x) {r : ℝ} (hr : 0 < r)
    (hsmall : r < C.radius) :
    ∃ M : PositiveMeridianDisk L, ∀ t,
      M.placement.pole M.base.point t = C.lift (meridianPole r t) := by
  obtain ⟨M, hM⟩ := C.exists_positiveDisk hr hsmall
  refine ⟨M, fun t => ?_⟩
  rw [M.pole_placement, M.track_eq_disk, hM]
  rfl

local notation "AllTimes" => (⊤ : TopologicalSpace.Opens ℝ)

/-- Change from the inversion coordinates to the actual moving spherical
chart on their common finite part (MWW Definition 4.10). -/
def inversionToSphereReading (C : SphericalMeridianChart p x)
    (M : PositiveMeridianDisk L) (r : ℝ) (y : AllTimes × E3) : AllTimes × E3 :=
  (y.1, M.placement.project M.base.point (y.1, C.lift (meridianUnread r y.1 y.2)))

variable (C : SphericalMeridianChart p x) (M : PositiveMeridianDisk L) {r : ℝ}

private theorem unread_avoids (hp : ∀ t : AllTimes,
    M.placement.pole M.base.point t = C.lift (meridianPole r t))
    {y : AllTimes × E3} (hy : y.2 ≠ 0) :
    C.lift (meridianUnread r y.1 y.2) ≠ M.placement.pole M.base.point y.1 := by
  rw [hp]
  intro h
  have h' := congrArg (meridianRead r (y.1 : ℝ)) (C.lift_injective h)
  rw [meridianRead_unread] at h'
  exact hy (h'.trans (by simp [meridianRead, sweepAxes]))

/-- The coordinates change smoothly throughout the actual punctured
cylinder wherever the fixed reference chart is finite. -/
theorem contMDiffAt_inversionToSphereReading
    (hp : ∀ t : AllTimes, M.placement.pole M.base.point t = C.lift (meridianPole r t))
    {y : AllTimes × E3} (hy : y.2 ≠ 0) :
    ContMDiffAt ((𝓘(ℝ, ℝ)).prod (𝓡 3)) ((𝓘(ℝ, ℝ)).prod (𝓡 3)) ∞
      (C.inversionToSphereReading M r) y := by
  have h := (contDiffAt_meridianUnread_joint (r := r) (p := ((y.1 : ℝ), y.2)) hy).contMDiffAt
  have hg : ContMDiffAt ((𝓘(ℝ, ℝ)).prod (𝓡 3)) (𝓡 3) ∞
      (fun z : AllTimes × E3 => meridianUnread r z.1 z.2) y :=
    h.comp (f := fun z : AllTimes × E3 => ((z.1 : ℝ), z.2)) y
      ((contMDiff_subtypeVal.comp contMDiff_fst).prodMk_space contMDiff_snd).contMDiffAt
  exact contMDiffAt_fst.prodMk
    ((C.contMDiffAt_project_source M.placement M.base (y.1, meridianUnread r y.1 y.2)
      (C.unread_avoids M hp hy)).comp
        (f := fun z : AllTimes × E3 => (z.1, meridianUnread r z.1 z.2)) y
        (contMDiffAt_fst.prodMk hg))

/-- At every finite point, the inversion model reads the actual sphere
trace with its full defining equation (F l.590–598). -/
theorem inversionToSphereReading_agrees
    (hp : ∀ t : AllTimes, M.placement.pole M.base.point t = C.lift (meridianPole r t))
    {y : AllTimes × E3} (hy : y.2 ≠ 0) :
    (C.inversionToSphereReading M r y ∈ (M.placement.fixedLinkTrace M.base).carrier ↔
      ((y.1 : ℝ), y.2) ∈ (meridianTrace C.sourceData r).carrier) ∧
    (M.placement.fixedLinkTrace M.base).f (C.inversionToSphereReading M r y) =
      (meridianTrace C.sourceData r).f ((y.1 : ℝ), y.2) := by
  simpa [inversionToSphereReading, meridianTrace, hy] using
    C.fixedLinkTrace_at_source M.placement M.base y.1 (C.unread_avoids M hp hy)

/-- The exact comparison covers the entire actual projected link cylinder.
The fixed reference pole avoids every original link point (MWW Definition 4.10). -/
theorem inversionToSphereReading_covers
    (hp : ∀ t : AllTimes, M.placement.pole M.base.point t = C.lift (meridianPole r t)) :
    (C.inversionToSphereReading M r) ''
      {y | ((y.1 : ℝ), y.2) ∈ (meridianTrace C.sourceData r).carrier} =
        (M.placement.fixedLinkTrace M.base).carrier := by
  apply Subset.antisymm
  · rintro _ ⟨y, hy, rfl⟩
    exact (C.inversionToSphereReading_agrees M hp (show y.2 ≠ 0 from hy.1)).1.mpr hy
  · rw [M.placement.fixedLinkTrace_eq_projectedCylinder M.base
      (fun t => M.pole_placement t ▸ M.avoids_track t)]
    rintro _ ⟨⟨t, u⟩, rfl⟩
    obtain ⟨z, hz, hLift⟩ := C.exists_sourcePoint ⟨u.val, u.property⟩
    have hSphere : C.lift z = u.val := Subtype.ext hLift
    have hne : z ≠ meridianPole r t := fun h =>
      M.avoids_track t (by
        rw [← M.pole_placement t, hp t, ← h, hSphere]
        exact u.property)
    refine ⟨(t, meridianRead r t z), (meridianTrace_at_read C.sourceData hne).1.mpr hz, ?_⟩
    simp [inversionToSphereReading, hSphere]

end SphericalMeridianChart

end ExoticS4.Movie
