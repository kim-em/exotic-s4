/-
A framing-adapted reading ball at a regular sheet contact (F l.587–601).
-/
module

public import ExoticS4.Lib.Movie.GraphEndpointAdmission
public import ExoticS4.Lib.Movie.ReadingProductCollars
public import ExoticS4.Lib.Movie.LocalGraphPasting
import TauCeti.Geometry.Manifold.MFDeriv.Localized
import TauCeti.Topology.Algebra.Module.FiniteDimension
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# A reading ball at a ball-free sheet contact

The two sheet coordinates become the first still coordinate and movie
height. The full ordered framing becomes the second still coordinate and
omitted depth, with the same positive rescaling throughout a padded ball.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.AdaptedReadingBall

open Set Filter Function Metric TauCeti
open TauCeti.Manifold.Orientation
open scoped Manifold ContDiff Topology

/-- Group the ordinary flag axes into the two tangent and two normal
directions in their given orders (F l.587–598). -/
def axes : E4 ≃L[ℝ] E2 × E2 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z => (WithLp.toLp 2 ![z 0, z 2], WithLp.toLp 2 ![z 1, z 3])
      invFun := fun p => WithLp.toLp 2 ![p.1 0, p.2 0, p.1 1, p.2 1]
      left_inv := fun z => by ext i; fin_cases i <;> rfl
      right_inv := fun p => Prod.ext (by ext i; fin_cases i <;> rfl)
        (by ext i; fin_cases i <;> rfl)
      map_add' := fun a b => Prod.ext (by ext i; fin_cases i <;> rfl)
        (by ext i; fin_cases i <;> rfl)
      map_smul' := fun t a => Prod.ext (by ext i; fin_cases i <;> rfl)
        (by ext i; fin_cases i <;> rfl) }

/-- Correct the orientation using only the tangent plane. Both ordered
normal coordinates are unchanged on the entire ball (F l.596–598). -/
theorem exists_reversing_axes :
    ∃ R : E4 ≃L[ℝ] E4, LinearMap.det R.toLinearEquiv.toLinearMap < 0 ∧
      ∀ z, (axes (R z)).2 = (axes z).2 :=
  let ⟨A, hA⟩ := TauCeti.exists_det_neg (F := E2)
  let T := A.toContinuousLinearEquiv.prodCongr (ContinuousLinearEquiv.refl ℝ E2)
  let R := (axes.trans T).trans axes.symm
  have hd : LinearMap.det R.toLinearEquiv.toLinearMap =
      LinearMap.det T.toLinearEquiv.toLinearMap :=
    LinearMap.det_conj T.toLinearEquiv.toLinearMap axes.symm.toLinearEquiv
  have hp : LinearMap.det T.toLinearEquiv.toLinearMap < 0 := by
    change LinearMap.det (A.toLinearEquiv.toLinearMap.prodMap (LinearMap.id : E2 →ₗ[ℝ] E2)) < 0
    rw [LinearMap.det_prodMap, LinearMap.det_id, mul_one]
    exact hA
  ⟨R, hd ▸ hp, fun z => calc
    (axes (R z)).2 = (T (axes z)).2 := congrArg Prod.snd (axes.apply_symm_apply _)
    _ = _ := rfl⟩

variable {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation} {c : SurfaceData X}

/-- Complete the two given framing functions to an actual inverse chart at
a regular point off the holes. The equalities hold on an open ambient
germ, including points off the sheet (F l.587–598). -/
theorem exists_framed_germ (F : Filling H X o c) {x : X} (hx : x ∈ F.surface.carrier)
    {V : Set X} (hV : IsOpen V) (hxV : x ∈ V)
    (clear : ∀ y ∈ V, y ∉ ⋃ i, F.chart i '' ball (0 : E4) 1) :
    ∃ β : E4 → X, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ β 0 ∧ β 0 = x ∧
      ∀ᶠ z in 𝓝 0, β z ∈ V ∧ (β z ∈ F.surface.carrier ↔ (axes z).2 = 0) ∧
        F.surface.f (β z) = (axes z).2 := by
  obtain ⟨A, hA⟩ := ContinuousLinearMap.exists_isInvertible_prod_of_surjective
    (F := E2) (F.isFramedSurface.submersion x hx) (by simp)
  obtain ⟨t, ht, -, -, ht0, hdt⟩ :=
    exists_contMDiff_hasCompactSupport_mvfderiv_eq (I := 𝓡 4) x 0 A Filter.univ_mem
  let g (y : X) := (t y, F.surface.f y)
  obtain ⟨U, hU, hcU, hgerm⟩ := F.isFramedSurface.exists_open_germ
  have hg : ContMDiffOn (𝓡 4) 𝓘(ℝ, E2 × E2) ∞ g U :=
    ht.contMDiffOn.prodMk_space fun y hy => (hgerm y hy).1.contMDiffWithinAt
  have hdg : mfderiv (𝓡 4) 𝓘(ℝ, E2 × E2) g x =
      A.prod (mfderiv (𝓡 4) 𝓘(ℝ, E2) F.surface.f x) :=
    ContinuousLinearMap.ext fun v => by
      change mvfderiv (𝓡 4) g x v = _
      rw [show mvfderiv (𝓡 4) g x v = _ from
        ((ht x).mdifferentiableAt (by simp)).mvfderiv_prodMk_apply
          ((hgerm x (hcU hx)).1.mdifferentiableAt (by simp)) v, hdt]
      rfl
  obtain ⟨e, he⟩ := hA
  obtain ⟨Φ, hxΦ, hread⟩ := isLocalDiffeomorphAt_of_mfderiv_eq hg hU (hcU hx)
    BoundarylessManifold.isInteriorPoint (by simp) (he.trans hdg.symm)
  have h0 : Φ x = 0 := (hread hxΦ).symm.trans (Prod.ext ht0 (F.isFramedSurface.f_eq_zero _ hx))
  have h0Φ : (0 : E2 × E2) ∈ Φ.target := h0 ▸ Φ.map_source hxΦ
  let β := Φ.symm ∘ axes
  have hb : β 0 = x := (congrArg Φ.symm ((map_zero axes).trans h0.symm)).trans (Φ.left_inv hxΦ)
  have hd : IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ β 0 :=
    (axes.toDiffeomorph.isLocalDiffeomorph 0).comp (hg :=
      Φ.symm.isLocalDiffeomorphAt _ _ _ (show axes 0 ∈ Φ.target by simpa only [map_zero] using h0Φ))
  refine ⟨β, hd, hb, ?_⟩
  filter_upwards [axes.continuous.continuousAt.eventually
    (Φ.open_target.mem_nhds (show axes 0 ∈ Φ.target by simpa using h0Φ)),
    hd.contMDiffAt.continuousAt.eventually
      ((hU.inter hV).mem_nhds (show β 0 ∈ U ∩ V from hb ▸ ⟨hcU hx, hxV⟩))] with z hz hβ
  have eqn : F.surface.f (β z) = (axes z).2 :=
    congrArg Prod.snd ((hread (Φ.map_target hz)).trans (Φ.right_inv hz))
  exact ⟨hβ.2, ⟨fun h => eqn.symm.trans (F.isFramedSurface.f_eq_zero _ h),
    fun h => ((hgerm _ hβ.1).2 (eqn.trans h)).resolve_right (clear _ hβ.2)⟩, eqn⟩

/-- Orient a framing-adapted germ without changing its normal coordinates
or introducing any height dependence (F l.596–598). -/
theorem orient_germ {β : E4 → X} (hd : IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ β 0)
    (o : X.Orientation) :
    ∃ R : E4 ≃L[ℝ] E4, IsOrientationPreservingAt stdOrientation o (β ∘ R) 0 ∧
      ∀ z, (axes (R z)).2 = (axes z).2 := by
  rcases hd.isOrientationPreservingAt_or_isOrientationReversingAt (by simp) stdOrientation o with
    h | h
  · exact ⟨ContinuousLinearEquiv.refl ℝ E4, h, fun _ => rfl⟩
  · obtain ⟨R, hr, hn⟩ := exists_reversing_axes
    exact ⟨R, isOrientationPreservingAt_comp_of_det_neg
      (show IsOrientationReversingAt stdOrientation o β (R 0) by
        simpa only [map_zero] using h) hr, hn⟩

/-- Every regular sheet contact in a ball-free open set has an oriented
reading ball centered on it. The formula holds on the ball of radius two
in reading coordinates, so the protected region can include the whole
closed unit sphere (F l.587–598). -/
theorem exists_adapted_ball (F : Filling H X o c) {x : X} (hx : x ∈ F.surface.carrier)
    {V : Set X} (hV : IsOpen V) (hxV : x ∈ V)
    (clear : ∀ y ∈ V, y ∉ ⋃ i, F.chart i '' ball (0 : E4) 1) :
    ∃ (β : E4 → X) (r : ℝ), IsBallChart o β ∧ β 0 = x ∧ 0 < r ∧
      ∀ z ∈ ball (0 : E4) 2, β z ∈ V ∧ (β z ∈ F.surface.carrier ↔ (axes z).2 = 0) ∧
        F.surface.f (β z) = r • (axes z).2 := by
  obtain ⟨γ, hd, hxγ, hnear⟩ := exists_framed_germ F hx hV hxV clear
  obtain ⟨R, ho, hR⟩ := orient_germ hd o
  let α := γ ∘ R
  have hdα : IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ α 0 :=
    (R.toDiffeomorph.isLocalDiffeomorph 0).comp (hg := (map_zero R).symm ▸ hd)
  obtain ⟨Φ, hΦ, heq⟩ := hdα
  have hlim : Tendsto R (𝓝 0) (𝓝 0) := by simpa only [map_zero] using R.continuous.tendsto (0 : E4)
  have hread : ∀ᶠ z in 𝓝 0, α z ∈ V ∧ (α z ∈ F.surface.carrier ↔ (axes z).2 = 0) ∧
      F.surface.f (α z) = (axes z).2 :=
    (hlim.eventually hnear).mono fun z hz => ⟨hz.1, hz.2.1.trans (congrArg (· = 0) (hR z)).to_iff,
      hz.2.2.trans (hR z)⟩
  have hα₀ : IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ α 0 := ⟨Φ, hΦ, heq⟩
  have hsource : ∀ᶠ z in 𝓝 0, z ∈ Φ.source := Φ.open_source.mem_nhds hΦ
  obtain ⟨d, hdpos, hball⟩ := Metric.mem_nhds_iff.mp
    (hsource.and ((eventually_isOrientationPreservingAt
      (hα₀.contMDiffAt.of_le (by simp)) ho).and hread))
  let r := d / 2
  have hr : 0 < r := half_pos hdpos
  let β := α ∘ scaleDiffeo r hr
  have small {z : E4} (hz : z ∈ ball (0 : E4) 2) : r • z ∈ ball (0 : E4) d := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr.le]
    exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hz) hr).trans_eq
      (div_mul_cancel₀ _ two_ne_zero)
  have hβ0 : β 0 = x := by
    simpa only [β, α, comp_apply, scaleDiffeo_apply, smul_zero, map_zero] using hxγ
  have inj : InjOn α Φ.source := Φ.toOpenPartialHomeomorph.injOn.congr heq.symm
  refine ⟨β, r, ⟨ball 0 2, isOpen_ball, closedBall_subset_ball (by norm_num), ?_, ?_⟩,
    hβ0, hr, ?_⟩
  · exact inj.comp (scaleDiffeo r hr).injective.injOn (fun _ hz => (hball (small hz)).1)
  · intro z hz
    have h := hball (small hz)
    exact ⟨((scaleDiffeo r hr).isLocalDiffeomorph z).comp (hg := ⟨Φ, h.1, heq⟩),
      h.2.1.comp (isOrientationPreservingAt_scaleDiffeo _ hr z)⟩
  · intro z hz
    simpa only [β, comp_apply, scaleDiffeo_apply, map_smul, Prod.smul_snd, smul_eq_zero,
      hr.ne', false_or] using (hball (small hz)).2.2


/-- The ordered spatial normal of the straight strand (F l.589–598). -/
def spatialNormal : FlagProjectionSpace →L[ℝ] E2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 ![v.2.1, v.2.2]
      map_add' := fun _ _ => by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ => by ext i; fin_cases i <;> rfl }

private def profile (r : ℝ) : SurfaceData FlagProjectionSpace :=
  ⟨{v | spatialNormal v = 0}, (r • spatialNormal : FlagProjectionSpace →L[ℝ] E2)⟩

private theorem straight_ordinary {r : ℝ} (hr : 0 < r) :
    OrdinaryProtectedProfiles {u | u.profile = profile r ∧
      ballSpatialCoordinates u.point ∈ u.profile.carrier} := by
  let L : FlagProjectionSpace →L[ℝ] E2 := r • spatialNormal
  have norm_eq {u : ProtectedProfilePoint} (h : u.profile = profile r) : u.normal = L := by
    unfold ProtectedProfilePoint.normal
    rw [h]
    exact L.fderiv
  have depth_eq {u : ProtectedProfilePoint} (h : u.profile = profile r ∧
      ballSpatialCoordinates u.point ∈ u.profile.carrier) : u.point 3 = 0 := by
    have hc := h.2
    rw [h.1] at hc
    exact congrArg (fun w : E2 => w 1) (show spatialNormal _ = 0 from hc)
  have hinj {u w : ProtectedProfilePoint}
      (hu : u.profile = profile r ∧ ballSpatialCoordinates u.point ∈ u.profile.carrier)
      (hw : w.profile = profile r ∧ ballSpatialCoordinates w.point ∈ w.profile.carrier)
      (hp : u.projected = w.projected) : u.point = w.point := by
    ext i
    fin_cases i
    · exact congrArg Prod.fst hp
    · exact congrArg (fun p : FlagProjectionSpace => p.2.1) hp
    · exact congrArg (fun p : FlagProjectionSpace => p.2.2) hp
    · exact (depth_eq hu).trans (depth_eq hw).symm
  refine ⟨?_, ?_, fun _ hu _ hw hne hp => (hne (hinj hu hw hp)).elim,
    fun _ hu _ hw _ _ hp _ hne _ => (hne (hinj hu hw hp)).elim⟩
  · intro u hu
    obtain ⟨he, _⟩ := hu
    rw [norm_eq he, he]
    refine ⟨L.contDiff.contDiffAt, fun w => ?_⟩
    let a := r⁻¹ • w
    have ha : spatialNormal (0, a 0, a 1) = a := by ext i; fin_cases i <;> rfl
    exact ⟨(0, a 0, a 1), (congrArg (r • ·) ha).trans (smul_inv_smul₀ hr.ne' _)⟩
  · intro u hu v hv h₀ h₁
    rw [norm_eq hu.1] at hv
    have hn : spatialNormal v = 0 :=
      (smul_eq_zero.mp (show r • spatialNormal v = 0 from hv)).resolve_left hr.ne'
    exact Prod.ext h₀ (Prod.ext h₁ (congrArg (fun w : E2 => w 1) hn))


/-- Two adapted readings give the same ordered normal value at each
common physical point throughout their padded balls (F l.596–598). -/
theorem normal_eq_on_overlap {F : Filling H X o c} {β γ : E4 → X} {r s : ℝ}
    (hβ : ∀ z ∈ ball 0 2, F.surface.f (β z) = r • (axes z).2)
    (hγ : ∀ w ∈ ball 0 2, F.surface.f (γ w) = s • (axes w).2)
    {z w : E4} (hz : z ∈ ball 0 2) (hw : w ∈ ball 0 2) (same : β z = γ w) :
    r • (axes z).2 = s • (axes w).2 :=
  (hβ z hz).symm.trans ((congrArg F.surface.f same).trans (hγ w hw))

private theorem straight_core {F : Filling H X o c} {β : E4 → X}
    (h : ∀ z ∈ ball 0 2, β z ∈ F.surface.carrier ↔ (axes z).2 = 0) :
    ∃ K : Set FlagSourcePlane, IsCompact K ∧ readingGraph (fun _ => 0) (fun _ => 0) '' K =
      ballFlagCoordinates '' (readingSurface β F).carrier := by
  let plane : Set E4 := closedBall 0 1 ∩ {z | (axes z).2 = 0}
  let tang (z : E4) : FlagSourcePlane := (z 0, z 2)
  have hc : IsCompact plane :=
    (isCompact_closedBall (0 : E4) 1).inter_right
      (isClosed_eq (continuous_snd.comp axes.continuous) continuous_const)
  have ht : Continuous tang := by unfold tang; fun_prop
  have hplane : plane = (readingSurface β F).carrier := by
    ext z
    change (_ ∧ _) ↔ (_ ∧ _)
    exact and_congr_right fun hz => (h z (closedBall_subset_ball (by norm_num) hz)).symm
  refine ⟨tang '' plane, hc.image ht, ?_⟩
  rw [← hplane, image_image]
  apply image_congr
  intro z hz
  have h₁ : z 1 = 0 := congrArg (fun w : E2 => w 0) hz.2
  have h₃ : z 3 = 0 := congrArg (fun w : E2 => w 1) hz.2
  change ((z 0, (0 : ℝ), z 2), (0 : ℝ)) = ((z 0, z 1, z 2), z 3)
  rw [h₁, h₃]

/-- In the chart constructed by `exists_adapted_ball`, every choice of
protected collar has finite jointly ordinary patches. Replacing the
patches gives an admitted first endpoint with the same chart, collars and
exterior label predicate (F l.587–598). -/
theorem exists_admission {S : Syntax (Filling H X o c)} (b : BallReadingContext S)
    (F : Filling H X o c) (compatible : b.compatible F) {r : ℝ} (hr : 0 < r)
    (model : ∀ z ∈ ball 0 2, (b.chart.val z ∈ F.surface.carrier ↔ (axes z).2 = 0) ∧
      F.surface.f (b.chart.val z) = r • (axes z).2) :
    ∃ (patches : Finset BallProductPatch)
      (ho : OrdinaryProtectedProfiles (protectedProfilePoints
        (closedBall 0 1 ∩ b.chart.val ⁻¹' closure (b.collars : Set X)) patches)),
      let B : BallReadingContext S := { b with productPatches := patches, ordinaryProfiles := ho }
      B.admissible F := by
  obtain ⟨ps, hp, hcover⟩ := b.exists_finite_protectedPatches F (fun P => P.profile = profile r)
    (fun z hz _ _ => by
      let P : BallProductPatch := ⟨z 2 - 1, z 2 + 1, ⊤, profile r⟩
      have hzP : z ∈ P.tube := ⟨⟨sub_lt_self _ zero_lt_one, lt_add_of_pos_right _ zero_lt_one⟩,
        Set.mem_univ _⟩
      obtain ⟨Q, hQ, hzQ, hsub⟩ := P.exists_subpatch hzP
        (isOpen_ball.mem_nhds (closedBall_subset_ball (by norm_num : (1 : ℝ) < 2) hz))
      refine ⟨Q, hzQ, ?_, hQ⟩
      intro w hw
      rw [show Q.profile = profile r from hQ]
      exact model w (hsub hw).1)
  have ho : OrdinaryProtectedProfiles (protectedProfilePoints
      (closedBall 0 1 ∩ b.chart.val ⁻¹' closure (b.collars : Set X)) ps) :=
    (straight_ordinary hr).mono fun _ ⟨_, hc, P, hP, _, he⟩ => ⟨he.symm.trans (hp P hP).2, hc⟩
  let B : BallReadingContext S := { b with productPatches := ps, ordinaryProfiles := ho }
  have prod : B.HasProductCollars F := ⟨hcover, fun P hP => (hp P hP).1⟩
  obtain ⟨K, hK, he⟩ := straight_core (fun z hz => (model z hz).1)
  exact ⟨ps, ho, B.admissible_of_readingGraph compatible prod hK contDiff_const contDiff_const he⟩


/-- Finitely many centered reading balls cover any compact portion of the
regular ball-free sheet by their interiors, with all padded models inside
the prescribed open set (F l.587–598). -/
theorem exists_finite_adapted_cover (F : Filling H X o c) {K V : Set X} (hK : IsCompact K)
    (hs : K ⊆ F.surface.carrier) (hV : IsOpen V) (hKV : K ⊆ V)
    (clear : ∀ y ∈ V, y ∉ ⋃ i, F.chart i '' ball (0 : E4) 1) :
    ∃ (s : Finset K) (β : s → E4 → X) (r : s → ℝ),
      (∀ i, IsBallChart o (β i) ∧ β i 0 = i.val.val ∧ 0 < r i ∧
        ∀ z ∈ ball 0 2, β i z ∈ V ∧ (β i z ∈ F.surface.carrier ↔ (axes z).2 = 0) ∧
          F.surface.f (β i z) = r i • (axes z).2) ∧
      ∀ x ∈ K, ∃ i, x ∈ interior (β i '' ball 0 1) := by
  choose β r hb h0 hr hmodel using fun x : K =>
    exists_adapted_ball F (hs x.prop) hV (hKV x.prop) clear
  have center (x : K) : x.val ∈ interior (β x '' ball 0 1) := by
    obtain ⟨_, _, hU, _, hloc⟩ := hb x
    obtain ⟨Φ, hΦ, he⟩ := (hloc 0 (hU (mem_closedBall_self zero_le_one))).1
    let D := Φ.source ∩ ball (0 : E4) 1
    have hD : D ∈ 𝓝 0 := inter_mem (Φ.open_source.mem_nhds hΦ) (ball_mem_nhds _ zero_lt_one)
    rw [mem_interior_iff_mem_nhds, ← h0 x, he hΦ]
    apply mem_of_superset (Φ.toOpenPartialHomeomorph.image_mem_nhds hΦ hD)
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, hz.2, he hz.1⟩
  obtain ⟨s, hcover⟩ := hK.elim_finite_subcover (fun x : K => interior (β x '' ball 0 1))
    (fun _ => isOpen_interior) (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, center ⟨x, hx⟩⟩)
  exact ⟨s, fun i => β i, fun i => r i, fun i => ⟨hb i, h0 i, hr i, hmodel i⟩,
    fun x hx => let ⟨i, hi, hm⟩ := mem_iUnion₂.mp (hcover hx); ⟨⟨i, hi⟩, hm⟩⟩

/-- A motion supported inside an adapted chart which fixes a padded
protected collar admits both actual endpoints in one reading. The second
sheet can leave the straight model (F l.587–601). -/
theorem exists_common_admission {S : Syntax (Filling H X o c)} (b : BallReadingContext S)
    {F G : Filling H X o c} (hF : b.compatible F) (hG : b.compatible G)
    {r : ℝ} (hr : 0 < r) (model : ∀ z ∈ ball 0 2,
      (b.chart.val z ∈ F.surface.carrier ↔ (axes z).2 = 0) ∧
        F.surface.f (b.chart.val z) = r • (axes z).2)
    {W : Set X} (hW : IsOpen W) (room : closure (b.collars : Set X) ⊆ W)
    (motion : RelativeBallIsotopic b.chart.val W F G) :
    ∃ B : BallReadingContext S, B.chart = b.chart ∧ B.collars = b.collars ∧
      B.admissible F ∧ B.admissible G ∧ RelativeBallIsotopic B.chart.val B.collars F G := by
  obtain ⟨ps, ho, hfirst⟩ := exists_admission b F hF hr model
  let B : BallReadingContext S := { b with productPatches := ps, ordinaryProfiles := ho }
  obtain ⟨qs, hq, hm⟩ := B.exists_common_admission_refining_patches hW room motion hfirst hG
  exact ⟨B.refinePatches qs hq, rfl, rfl, hm⟩

end ExoticS4.Movie.AdaptedReadingBall
