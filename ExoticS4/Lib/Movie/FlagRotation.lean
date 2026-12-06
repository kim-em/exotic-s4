module

public import ExoticS4.Lib.Movie.BallMovieAtlas
import ExoticS4.Lib.Movie.BallChartMotion
public import ExoticS4.Lib.Movie.PolePlacement
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import TauCeti.Analysis.InnerProductSpace.LinearIsometry
import TauCeti.Analysis.InnerProductSpace.Reflection
import TauCeti.Geometry.Manifold.Sard.Basic
public import TauCeti.Geometry.Manifold.Instances.Icc.CollaredSmoothTransition

/-!
# Inverse rotation of a reading ball

F l.585–601. A passive change from the chart β to β ∘ R reads the physical
point β z at the coordinate R⁻¹ z. A radial clock realizes this motion in an
inner ball while fixing an outer neighbourhood. The shell retains its actual
transported normal equation.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set Function Filter Metric TauCeti
open scoped Manifold ContDiff Topology

/-- A path of reading frames relative to the starting axes (F l.596–598).
The parameter is extended to the real line for the fixed-flag family reader. -/
structure ReadingRotation where
  /-- The forward reading axes in the physical coordinates at each parameter. -/
  frame : ℝ → E4 ≃ₗᵢ[ℝ] E4
  smooth : ContDiff ℝ ∞ (fun z : ℝ × E4 => frame z.1 z.2)
  initial : frame 0 = LinearIsometryEquiv.refl ℝ E4

namespace ReadingRotation

variable (R : ReadingRotation)

/-- Every frame along the path preserves the original ball orientation
(F l.585–598). Its determinant starts positive and cannot vanish. -/
theorem det_pos (t : ℝ) : 0 < LinearMap.det (R.frame t).toLinearEquiv.toLinearMap := by
  let d := fun s => LinearMap.det (R.frame s).toLinearEquiv.toLinearMap
  have hf : ContDiff ℝ ∞ (fun s => (R.frame s).toContinuousLinearEquiv.toContinuousLinearMap) :=
    contDiff_clm_apply_iff.mpr (fun _ => R.smooth.comp (contDiff_id.prodMk contDiff_const))
  have hd : Continuous d := ContinuousLinearMap.continuous_det.comp hf.continuous
  have h₀ : 0 ≤ d 0 := by simp [d, R.initial]
  by_contra! h
  obtain ⟨s, hs⟩ := intermediate_value_univ₂ hd (continuous_const (y := (0 : ℝ))) h h₀
  exact (LinearEquiv.det (R.frame s).toLinearEquiv).ne_zero ((LinearEquiv.coe_det _).trans hs)

/-- An admissible oriented reading ball stays an oriented ball at every time
along the chosen frame path (F l.585–598). -/
theorem reframe_chart {X : ClosedSmooth4} {o : X.Orientation} {β : E4 → X}
    (hβ : IsBallChart o β) (s : ℝ) : IsBallChart o (β ∘ R.frame s) :=
  isBallChart_reframe hβ (R.frame s) (R.det_pos s)

/-- Any prescribed positive orthogonal endpoint (determinant one) is
reachable in the *unrestricted* frame space with stationary end bands.
Admission on a protected patch is an additional condition (F l.596–598). -/
theorem exists_with_end_bands (Q : E4 ≃ₗᵢ[ℝ] E4)
    (hQ : (LinearEquiv.det Q.toLinearEquiv : ℝ) = 1) :
    ∃ R : ReadingRotation, (∀ s ≤ (1 / 4 : ℝ), R.frame s = LinearIsometryEquiv.refl ℝ E4) ∧
      ∀ s ≥ (3 / 4 : ℝ), R.frame s = Q :=
  let ⟨T, hT, h₀, h₁⟩ := Q.exists_contDiff_path_of_det_eq_one hQ
  have e₀ : T 0 = LinearIsometryEquiv.refl ℝ E4 := LinearIsometryEquiv.ext h₀
  have e₁ : T 1 = Q := LinearIsometryEquiv.ext h₁
  have hu := contDiff_collaredSmoothTransition (n := ∞) le_rfl
  ⟨⟨fun s => T (collaredSmoothTransition s),
      (hT.of_le (by simp)).comp ((hu.comp contDiff_fst).prodMk contDiff_snd),
      (congrArg T (collaredSmoothTransition_eq_zero_of_le (by norm_num))).trans e₀⟩,
    fun _ hs => (congrArg T (collaredSmoothTransition_eq_zero_of_le hs)).trans e₀,
    fun _ hs => (congrArg T (collaredSmoothTransition_eq_one_of_ge hs)).trans e₁⟩

/-- The same frame path acts on the actual sphere used by GM.4. For the
passive reading the physical pole is R(s)p (F l.590–598). -/
def polePlacement (J : TopologicalSpace.Opens ℝ) : PolePlacement J :=
  PolePlacement.ofLinearIsometries J R.frame R.smooth

/-- Re-expressing the very same physical point in the moving chart
(F l.585–586). The chart can be nonlinear. -/
theorem chart_inverse {X : Type*} (β : E4 → X) (s : ℝ) (x : E4) :
    (β ∘ R.frame s) ((R.frame s).symm x) = β x :=
  congrArg β ((R.frame s).apply_symm_apply x)

/-- A rigid rotation agreeing with the unchanged exterior on the entire
gluing sphere has to fix every vector (F l.596–601). -/
theorem eq_id_of_fixes_sphere (Q : E4 ≃ₗᵢ[ℝ] E4)
    (h : ∀ x ∈ sphere (0 : E4) 1, Q x = x) (x : E4) : Q x = x :=
  if hx : x = 0 then hx ▸ Q.map_zero else
    let a := ‖x‖⁻¹
    have ha : a ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr hx)
    have e := h (a • x) (mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (𝕜 := ℝ) hx))
    (smul_right_injective _ ha) ((Q.map_smul a x).symm.trans e)

/-- Smooth radial clock. The cutoffs a and b are *squared* radii.
F l.589–598 allows room between the moving chart and the exterior. -/
def clock (a b s : ℝ) (x : E4) : ℝ :=
  s * Real.smoothTransition ((b - ‖x‖ ^ 2) / (b - a))

/-- Joint smoothness of the radial clock on the centre and both shell boundaries. -/
theorem smooth_clock (a b : ℝ) :
    ContDiff ℝ ∞ (fun z : ℝ × E4 => clock a b z.1 z.2) :=
  contDiff_fst.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub ((contDiff_norm_sq ℝ).comp contDiff_snd)).div_const _))

/-- Inverse rotation run at the radial clock. At every time its inverse is
the forward rotation at the same clock, since radii are preserved. -/
def slice (R : ReadingRotation) (a b s : ℝ) : E4 ≃ₘ⟮𝓡 4, 𝓡 4⟯ E4 where
  toFun x := (R.frame (clock a b s x)).symm x
  invFun x := R.frame (clock a b s x) x
  left_inv x := by simp [clock]
  right_inv x := by simp [clock]
  contMDiff_toFun := (R.smooth.linearIsometryEquiv_symm_apply.comp
    (((smooth_clock a b).comp (contDiff_const.prodMk contDiff_id)).prodMk contDiff_id)).contMDiff
  contMDiff_invFun := (R.smooth.comp
    (((smooth_clock a b).comp (contDiff_const.prodMk contDiff_id)).prodMk contDiff_id)).contMDiff

/-- Joint smoothness of the inverse-rotated coordinates including the shell. -/
theorem smooth_slice (a b : ℝ) :
    ContDiff ℝ ∞ (fun z : ℝ × E4 => R.slice a b z.1 z.2) :=
  R.smooth.linearIsometryEquiv_symm_apply.comp ((smooth_clock a b).prodMk contDiff_snd)

/-- The shell is an actual ambient diffeotopy of the reading coordinates.
The argument of a slice runs backwards in the given frame path (F l.596–598). -/
def motion (R : ReadingRotation) (a b : ℝ) : Diffeotopy (𝓡 4) ∞ E4 where
  toDiffeomorph :=
    { toFun := fun p => (p.1, R.slice a b p.1 p.2)
      invFun := fun p => (p.1, (R.slice a b p.1).symm p.2)
      left_inv := fun p => Prod.ext rfl ((R.slice a b p.1).symm_apply_apply p.2)
      right_inv := fun p => Prod.ext rfl ((R.slice a b p.1).apply_symm_apply p.2)
      contMDiff_toFun := contMDiff_fst.prodMk ((R.smooth_slice a b).contMDiff.comp
        ((contMDiff_subtypeVal_Icc.comp contMDiff_fst).prodMk_space contMDiff_snd))
      contMDiff_invFun := contMDiff_fst.prodMk
        ((R.smooth.comp ((smooth_clock a b).prodMk contDiff_snd)).contMDiff.comp
          ((contMDiff_subtypeVal_Icc.comp contMDiff_fst).prodMk_space contMDiff_snd)) }
  fst_apply _ := rfl
  snd_apply_zero' x :=
    show (R.frame (clock a b 0 x)).symm x = x from by simp [clock, R.initial]; rfl

/-- On the inner closed ball the supported motion is the literal inverse
rotation of every sheet and every ambient normal offset (F l.589–598). -/
theorem slice_inner {a b : ℝ} (hab : a < b) (s : ℝ) {x : E4} (hx : ‖x‖ ^ 2 ≤ a) :
    R.slice a b s x = (R.frame s).symm x :=
  show (R.frame (clock a b s x)).symm x = _ from by
    simp [clock, Real.smoothTransition.one_of_one_le
    ((one_le_div (sub_pos.mpr hab)).mpr (sub_le_sub_left hx b))]

/-- The original exterior is fixed pointwise, also when the moving frame
does not fix the sphere pointwise (F l.599–601). -/
theorem slice_outer {a b : ℝ} (hab : a < b) (s : ℝ) {x : E4} (hx : b ≤ ‖x‖ ^ 2) :
    R.slice a b s x = x :=
  show (R.frame (clock a b s x)).symm x = _ from by
    simp [clock, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sub_nonneg.mpr hab.le)), R.initial]; rfl

/-- Full normal value pulled back through the actual shell on every offset,
including both interfaces (F l.590–598). -/
theorem normal_transport (F : SurfaceData E4) (a b s : ℝ) (x : E4) :
    (F.map (R.slice a b s).toEquiv).f (R.slice a b s x) = F.f x :=
  congrArg F.f ((R.slice a b s).symm_apply_apply x)

/-- Realize the inverse rotation through an actual Design B chart on the
ambient closed manifold. Inside any prescribed open neighbourhood of the
closed ball there is space for a full rotating collar and a transition shell.
Outside the chosen compact image the diffeotopy is identity at all times
(F l.585–601). The image filling is `move F Φ` with its dependent labels. -/
theorem exists_ambient_shell {X : ClosedSmooth4} {o : X.Orientation} {β : E4 → X}
    (hβ : IsBallChart o β) {V : Set X} (hV : IsOpen V) (hcover : β '' closedBall 0 1 ⊆ V) :
    ∃ u w : ℝ, 1 < u ∧ u < w ∧ IsCompact (β '' closedBall 0 w) ∧ β '' closedBall 0 w ⊆ V ∧
      ∃ Φ : Diffeotopy (𝓡 4) ∞ X,
        (∀ t z, z ∈ closedBall 0 u → Φ (t, β z) = β ((R.frame t).symm z)) ∧
        (∀ t z, z ∈ closedBall 0 w → Φ (t, β z) = β (R.slice (u ^ 2) (w ^ 2) t z)) ∧
        ∀ t x, x ∉ β '' closedBall 0 w → Φ (t, x) = x :=
  let ⟨U, hU, hBU, hinj, hloc⟩ := hβ
  have hc : ContinuousOn β U :=
    fun z hz => (hloc z hz).1.contMDiffAt.continuousAt.continuousWithinAt
  let ⟨_, hr, hrU⟩ := exists_larger_ball (hc.isOpen_inter_preimage hU hV)
    (fun z hz => ⟨hBU hz, hcover ⟨z, hz, rfl⟩⟩)
  let ⟨w, hw, hwr⟩ := exists_between hr
  let ⟨u, hu, huw⟩ := exists_between hw
  let K := closedBall (0 : E4) w
  have hKU : K ⊆ U ∩ β ⁻¹' V := (closedBall_subset_ball hwr).trans hrU
  have hsq : u ^ 2 < w ^ 2 := (sq_lt_sq₀ (zero_le_one.trans hu.le)
    (zero_le_one.trans hw.le)).mpr huw
  have hfix (t : unitInterval) (z : E4) (hz : z ∉ K) :
      R.motion (u ^ 2) (w ^ 2) (t, z) = z :=
    R.slice_outer hsq t (pow_le_pow_left₀ (zero_le_one.trans hw.le)
      (le_of_not_ge (fun h => hz (mem_closedBall_zero_iff.mpr h))) 2)
  let ⟨Φ, hΦ, hout⟩ := exists_motion_in_ballChart (U := ⟨U, hU⟩) hinj (fun z hz => (hloc z hz).1)
    (R.motion (u ^ 2) (w ^ 2)) (isCompact_closedBall 0 w) (hKU.trans inter_subset_left) hfix
  have shell (t : unitInterval) (z : E4) (hz : z ∈ K) :
      Φ (t, β z) = β (R.slice (u ^ 2) (w ^ 2) t z) := hΦ t z (hKU hz).1
  ⟨u, w, hu, huw, (isCompact_closedBall _ _).image_of_continuousOn
    (hc.mono (hKU.trans inter_subset_left)), fun _ ⟨_, hz, he⟩ => he ▸ (hKU hz).2,
    Φ, fun t z hz => (shell t z (closedBall_subset_closedBall huw.le hz)).trans
      (congrArg β (R.slice_inner hsq t (pow_le_pow_left₀ (norm_nonneg z)
        (mem_closedBall_zero_iff.mp hz) 2))), shell, hout⟩

local instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by simp⟩

/-- On the seam, the physical lift used by GM.4 followed by the supported
inverse rotation is exactly the reference stereographic lift (F l.590–598). -/
theorem slice_pole_lift {a b : ℝ} (ha : 1 ≤ a) (hab : a < b)
    {J : TopologicalSpace.Opens ℝ} (p : sphere (0 : E4) 1) (t : J)
    (w : EuclideanSpace ℝ (Fin 3)) :
    R.slice a b t ((R.polePlacement J).lift p (t, w)) = ((stereographic' 3 p).symm w : E4) :=
  let y := (R.polePlacement J).lift p (t, w)
  have hy : ‖(y : E4)‖ = 1 := mem_sphere_zero_iff_norm.mp y.property
  (R.slice_inner hab t (show ‖(y : E4)‖ ^ 2 ≤ a by simpa only [hy, one_pow] using ha)).trans
    ((congrArg (R.frame t).symm (LinearIsometryEquiv.coe_unitSphereEquiv_apply
      (R.frame t) ((stereographic' 3 p).symm w))).trans ((R.frame t).symm_apply_apply _))

/-- The transported shell and the punctured spherical reading use the
same full ordered equation on the gluing sphere, at every spatial offset
in the pole chart (F l.590–598). -/
theorem pole_equation_eq_shell {a b : ℝ} (ha : 1 ≤ a) (hab : a < b)
    {J : TopologicalSpace.Opens ℝ} (L : FramedLink) (p : sphere (0 : E4) 1) (t : J)
    (w : EuclideanSpace ℝ (Fin 3)) :
    (L.toSurfaceData.map (R.slice a b t).toEquiv).f ((stereographic' 3 p).symm w) =
      (R.polePlacement J).equation L p (t, w) :=
  (congrArg (L.toSurfaceData.map (R.slice a b t).toEquiv).f
    (R.slice_pole_lift ha hab p t w).symm).trans
    (R.normal_transport L.toSurfaceData a b t ((R.polePlacement J).lift p (t, w)))

/-- Reference poles whose prescribed frame path hits the physical link
form a null set. The whole inverse sweep is the image of a two-dimensional
manifold in the three-sphere (F l.590–598). -/
theorem isNullSet_bad_poles (L : FramedLink) :
    IsNullSet (𝓡 3) {p : sphere (0 : E4) 1 | ∃ s : ℝ, R.frame s p ∈ linkSupport L} :=
  letI := framedLinkChartedSpace L
  letI := isManifold_framedLink L
  let point := fun x : linkSupport L => (⟨x.val, x.property.2⟩ : sphere (0 : E4) 1)
  have hp : ContMDiff 𝓘(ℝ, Fin 1 → ℝ) (𝓡 3) ∞ point :=
    (isSmoothEmbedding_framedLink L).contMDiff.codRestrict_sphere (fun x => x.property.2)
  let sweep := fun z : ℝ × linkSupport L => (R.frame z.1).symm.unitSphereEquiv (point z.2)
  have hs : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin 1 → ℝ)) (𝓡 3) ∞ sweep :=
    contMDiff_unitSphereEquiv_apply (R := fun t => (R.frame t).symm)
      R.smooth.linearIsometryEquiv_symm_apply contMDiff_fst (hp.comp contMDiff_snd)
  (hs.mdifferentiable (by simp) |>.isNullSet_range_of_finrank_lt_finrank (by simp)).mono
    (fun p ⟨s, hx⟩ => ⟨(s, ⟨_, hx⟩), Subtype.ext
      ((LinearIsometryEquiv.coe_unitSphereEquiv_apply _ _).trans ((R.frame s).symm_apply_apply p))⟩)

/-- A dense set of common reference poles works for all the input links
of a filling, throughout the prescribed path. Each link can even have its
own frame path (F l.590–598). -/
theorem dense_common_poles {ι : Type*} [Countable ι] (frames : ι → ReadingRotation)
    (links : ι → FramedLink) : Dense {p : sphere (0 : E4) 1 |
      ∀ i s, (frames i).frame s p ∉ linkSupport (links i)} :=
  let bad := fun i =>
    {p : sphere (0 : E4) 1 | ∃ s : ℝ, (frames i).frame s p ∈ linkSupport (links i)}
  have hd : Dense (⋃ i, bad i)ᶜ :=
    (IsNullSet.iUnion (fun i => (frames i).isNullSet_bad_poles (links i))).dense_compl
  Dense.mono (s₁ := (⋃ i, bad i)ᶜ) (fun _ hp i s hs => hp (mem_iUnion.mpr ⟨i, s, hs⟩)) hd

/-- With the pole free to choose, the prescribed reading frames give GM.4's
actual supported spherical transport. Any closed spatial exterior clear of
the chosen projected track is fixed (F l.590–598). -/
theorem exists_framed_poleTransport {J : TopologicalSpace.Opens ℝ} {L : FramedLink}
    (p₀ : LinkPole L) {l a b r : ℝ} (hla : l < a) (hab : a ≤ b) (hbr : b < r)
    (hJ : Icc l r ⊆ J) :
    ∃ p : sphere (0 : E4) 1, (∀ s : ℝ, R.frame s p ∉ linkSupport L) ∧
      let A := R.polePlacement J
      ∀ (C : Set (EuclideanSpace ℝ (Fin 3))), IsClosed C →
        (∀ t x, A.project p (t, PolePlacement.spherePoint p₀ x) ∉ C) →
        ∃ P : SpatialTransport (EuclideanSpace ℝ (Fin 3)) a C,
          (∀ t : J, (t : ℝ) ∈ Icc a b → ∀ x,
            P.motion t (A.project p (⟨a, hJ ⟨hla.le, hab.trans hbr.le⟩⟩,
              PolePlacement.spherePoint p₀ x)) = A.project p (t, PolePlacement.spherePoint p₀ x)) ∧
          ∀ᶠ z in 𝓝ˢ ({t : J | (t : ℝ) ∈ Icc a b} ×ˢ range (fun x =>
              A.project p (⟨a, hJ ⟨hla.le, hab.trans hbr.le⟩⟩, PolePlacement.spherePoint p₀ x))),
            A.equation L p (z.1, P.motion z.1 z.2) =
              A.equation L p (⟨a, hJ ⟨hla.le, hab.trans hbr.le⟩⟩, z.2) :=
  letI : Nonempty (sphere (0 : E4) 1) := ⟨p₀.point⟩
  let ⟨p, hp⟩ := (R.isNullSet_bad_poles L).dense_compl.nonempty
  have avoid (s : ℝ) : R.frame s p ∉ linkSupport L := fun h => hp ⟨s, h⟩
  have seam (t : J) : ((R.polePlacement J).pole p t : E4) = R.frame t p :=
    LinearIsometryEquiv.coe_unitSphereEquiv_apply _ _
  ⟨p, avoid, fun _ hC hExt => (R.polePlacement J).exists_framedTransport p₀ p hla hab hbr hJ
    (fun t x he => avoid t ((congrArg (fun z : sphere (0 : E4) 1 => (z : E4)) he).trans
      (seam t) ▸ x.property)) hC hExt⟩

end ReadingRotation

end ExoticS4.Movie
