/-
The actual spherical link of a transverse reading cut (F l.589–601).
-/
module

public import ExoticS4.Lib.Movie.LinkPole
public import ExoticS4.Lib.Movie.ActualCutBands
import ExoticS4.Lib.Movie.ReadingSphereCollar
import ExoticS4.Lib.Lasagna.Ball
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-!
# The framed link on a regular reading sphere

The unit sphere in the reading coordinates carries the original ordered
normal equation. Extend it radially to the framed link used by the pole
and sphere transport constructions.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set Filter Function Metric TauCeti
open scoped Manifold ContDiff Topology Pointwise

local instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by simp⟩

private abbrev ReadingSphere := sphere (0 : E4) 1

private def normalizeToSphere (x : puncturedSpace E4) : ReadingSphere :=
  ⟨NormedSpace.normalize (x : E4), mem_sphere_zero_iff_norm.mpr
    (NormedSpace.norm_normalize (mem_puncturedSpace.mp x.property))⟩

private theorem contMDiff_normalizeToSphere :
    ContMDiff (𝓡 4) (𝓡 3) ∞ normalizeToSphere :=
  contMDiff_normalize_sphere

private theorem cutCone_inter_sphere (K : Set ReadingSphere) :
    (NormedSpace.normalize ⁻¹' (Subtype.val '' K)) ∩ sphere 0 1 = Subtype.val '' K := by
  ext x
  constructor
  · rintro ⟨hx, hs⟩
    simpa only [mem_preimage, NormedSpace.normalize_eq_self_of_norm_eq_one
      (mem_sphere_zero_iff_norm.mp hs)] using hx
  · rintro ⟨p, hp, rfl⟩
    exact ⟨show NormedSpace.normalize (p : E4) ∈ Subtype.val '' K from
      (NormedSpace.normalize_eq_self_of_norm_eq_one (norm_eq_of_mem_sphere p)).symm ▸
        ⟨p, hp, rfl⟩, p.property⟩

/-- A closed, regularly framed zero set on the unit sphere gives an actual
`FramedLink`, with the original ordered equation at every spherical point
(F l.589–598, 698–701). -/
@[no_expose] def framedLinkOfSphere
    (K : Set (sphere (0 : E4) 1)) (f : sphere (0 : E4) 1 → E2)
    (hK : IsClosed K) (hzero : ∀ p ∈ K, f p = 0)
    (hlocal : ∀ p ∈ K, ∀ᶠ q in 𝓝 p,
      ContMDiffAt (𝓡 3) (𝓡 2) ∞ f q ∧ (f q = 0 → q ∈ K))
    (hreg : ∀ p ∈ K, IsRegularPoint (𝓡 3) (𝓡 2) f p) : FramedLink := by
  let cone := NormedSpace.normalize ⁻¹' (Subtype.val '' K)
  have ne_zero {x : E4} (hx : x ∈ cone) : x ≠ 0 :=
    fun h => let ⟨p, _, hz⟩ := hx
      ne_zero_of_mem_unit_sphere p (hz.trans (by simp [h]))
  have read {x : E4} (hx : x ∈ cone) :
      normalizeToSphere ⟨x, mem_puncturedSpace.mpr (ne_zero hx)⟩ ∈ K :=
    let ⟨p, hp, he⟩ := hx
    (show p = normalizeToSphere ⟨x, mem_puncturedSpace.mpr (ne_zero hx)⟩ from
      Subtype.ext he) ▸ hp
  have smooth {x : E4} (hx : x ∈ cone) : ContDiffAt ℝ ∞ (sphereExtend f) x :=
    contDiffAt_sphereExtend (ne_zero hx) ((hlocal _ (read hx)).self_of_nhds.1)
  have radialNear {x : E4} (hx : x ∈ cone)
      (P : puncturedSpace E4 → Prop) (Q : E4 → Prop)
      (hP : ∀ᶠ y in 𝓝 (⟨x, mem_puncturedSpace.mpr (ne_zero hx)⟩ : puncturedSpace E4), P y)
      (hPQ : ∀ y, P y → Q y) : ∀ᶠ y in 𝓝 x, Q y := by
    rw [← (puncturedSpace E4).isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq
      (⟨x, mem_puncturedSpace.mpr (ne_zero hx)⟩ : puncturedSpace E4)]
    exact hP.mono hPQ
  have near {x : E4} (hx : x ∈ cone) :
      ∀ᶠ y in 𝓝 (⟨x, mem_puncturedSpace.mpr (ne_zero hx)⟩ : puncturedSpace E4),
        ContMDiffAt (𝓡 3) (𝓡 2) ∞ f (normalizeToSphere y) ∧
          (f (normalizeToSphere y) = 0 → normalizeToSphere y ∈ K) :=
    contMDiff_normalizeToSphere.continuous.continuousAt.eventually (hlocal _ (read hx))
  refine ⟨cone, sphereExtend f, fun t ht x => ?_, fun _ ht => sphereExtend_smul_of_pos f ht,
    fun h => ne_zero h rfl, ?_, fun x hx => ?_, ?_, ?_, fun x hx => ?_⟩
  · change NormedSpace.normalize (t • x) ∈ Subtype.val '' K ↔
      NormedSpace.normalize x ∈ Subtype.val '' K
    rw [NormedSpace.normalize_smul_of_pos ht]
  · rw [show cone ∩ sphere 0 1 = Subtype.val '' K from cutCone_inter_sphere K]
    exact (hK.isCompact.image continuous_subtypeVal).isClosed
  · exact (sphereExtend_of_ne_zero f (ne_zero hx)).trans (hzero _ (read hx))
  · exact eventually_nhdsSet_iff_forall.mpr fun x hx =>
      radialNear hx _ _ (near hx) fun y hy =>
        contDiffAt_sphereExtend (mem_puncturedSpace.mp y.property) hy.1
  · exact eventually_nhdsSet_iff_forall.mpr fun x hx =>
      radialNear hx _ _ (near hx) fun y hy h0 =>
        ⟨normalizeToSphere y, hy.2 ((sphereExtend_of_ne_zero f
          (mem_puncturedSpace.mp y.property)).symm ▸ h0), rfl⟩
  · let p := normalizeToSphere ⟨x, mem_puncturedSpace.mpr (ne_zero hx)⟩
    let lift := fun q : ReadingSphere => ‖x‖ • (q : E4)
    have hLift : lift p = x := by
      change ‖x‖ • (‖x‖⁻¹ • x) = x
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (ne_zero hx)), one_smul]
    have hm : MDifferentiableAt (𝓡 3) (𝓡 4) lift p :=
      ((contMDiff_const (I := 𝓡 3) (I' := 𝓘(ℝ, ℝ)) (c := ‖x‖)).smul
        (contMDiff_coe_sphere (m := ∞))).mdifferentiableAt (by simp)
    have he : sphereExtend f ∘ lift = f := funext fun q =>
      (sphereExtend_smul_of_pos f (norm_pos_iff.mpr (ne_zero hx)) (q : E4)).trans
        (sphereExtend_coe f q)
    have hd := (smooth hx).differentiableAt (by simp)
    have hd' : MDifferentiableAt (𝓡 4) (𝓡 2) (sphereExtend f) (lift p) :=
      hLift.symm ▸ hd.mdifferentiableAt
    have hdcomp := mfderiv_comp p hd' hm
    have hs := isRegularPoint_iff.mp (hreg p (read hx))
    rw [← he, hdcomp, hLift, mfderiv_eq_fderiv] at hs
    exact Function.Surjective.of_comp hs

/-- The prescribed spherical zero set is the carrier of its radial extension
(F l.589–598, 698–701). -/
theorem linkSupport_framedLinkOfSphere (K : Set (sphere (0 : E4) 1))
    (f : sphere (0 : E4) 1 → E2) (hK : IsClosed K) (hzero : ∀ p ∈ K, f p = 0)
    (hlocal : ∀ p ∈ K, ∀ᶠ q in 𝓝 p,
      ContMDiffAt (𝓡 3) (𝓡 2) ∞ f q ∧ (f q = 0 → q ∈ K))
    (hreg : ∀ p ∈ K, IsRegularPoint (𝓡 3) (𝓡 2) f p) :
    linkSupport (framedLinkOfSphere K f hK hzero hlocal hreg) = Subtype.val '' K :=
  cutCone_inter_sphere K

/-- Restriction of the radial framing to the sphere recovers the original
ordered normal equation (F l.589–598, 698–701). -/
theorem framedLinkOfSphere_equation (K : Set (sphere (0 : E4) 1))
    (f : sphere (0 : E4) 1 → E2) (hK : IsClosed K) (hzero : ∀ p ∈ K, f p = 0)
    (hlocal : ∀ p ∈ K, ∀ᶠ q in 𝓝 p,
      ContMDiffAt (𝓡 3) (𝓡 2) ∞ f q ∧ (f q = 0 → q ∈ K))
    (hreg : ∀ p ∈ K, IsRegularPoint (𝓡 3) (𝓡 2) f p) (p : sphere (0 : E4) 1) :
    (framedLinkOfSphere K f hK hzero hlocal hreg).f p = f p :=
  sphereExtend_coe f p

variable {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation} {c : SurfaceData X}

/-- An oriented unit-ball reading chart whose sphere cuts the actual filling
transversely and clears its closed input balls (F l.589–598, 698–701). -/
structure TransverseReadingSphere (F : Filling H X o c) where
  /-- The oriented reading chart with the cut at its unit sphere (F l.589–598). -/
  chart : E4 → X
  isBallChart : IsBallChart o chart
  /-- The ambient defining function whose zero level is the cut (F l.692–701). -/
  height : X → ℝ
  smooth_height : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ height
  regular_height : IsRegularValue (𝓡 4) 𝓘(ℝ, ℝ) height 0
  level_eq : height ⁻¹' {0} = chart '' sphere 0 1
  clear : Disjoint (height ⁻¹' {0}) (closedInputRegion F)
  transverse : ∀ x ∈ F.surface.carrier, height x = 0 →
    Surjective ((mfderiv (𝓡 4) 𝓘(ℝ, E2) F.surface.f x).prod
      (mfderiv (𝓡 4) 𝓘(ℝ, ℝ) height x))

namespace TransverseReadingSphere

variable {F : Filling H X o c} (C : TransverseReadingSphere F)

private def embed (p : ReadingSphere) : X := C.chart p

private theorem local_chart (p : ReadingSphere) :
    IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ C.chart (p : E4) :=
  let ⟨_, _, hball, _, hloc⟩ := C.isBallChart
  (hloc p (hball (sphere_subset_closedBall p.property))).1

private theorem contMDiff_embed : ContMDiff (𝓡 3) (𝓡 4) ∞ C.embed :=
  fun p => (C.local_chart p).contMDiffAt.comp p (contMDiff_coe_sphere p)

private theorem height_embed (p : ReadingSphere) : C.height (C.embed p) = 0 :=
  show C.embed p ∈ C.height ⁻¹' {0} from
    C.level_eq.symm ▸ (show C.embed p ∈ C.chart '' sphere 0 1 from ⟨p, p.property, rfl⟩)

private theorem regular_equation (p : ReadingSphere) (hp : C.embed p ∈ F.surface.carrier) :
    IsRegularPoint (𝓡 3) (𝓡 2) (F.surface.f ∘ C.embed) p := by
  have hj := C.transverse (C.embed p) hp (C.height_embed p)
  have hd := (C.contMDiff_embed p).mdifferentiableAt (by simp)
  have hi : Injective (mfderiv (𝓡 3) (𝓡 4) C.embed p) := by
    rw [show C.embed = C.chart ∘ Subtype.val from rfl,
      mfderiv_comp p ((C.local_chart p).contMDiffAt.mdifferentiableAt (by simp))
        ((contMDiff_coe_sphere (m := ∞) p).mdifferentiableAt (by simp))]
    exact ((C.local_chart p).isInvertible_mfderiv (by simp)).injective.comp
      (injective_mvfderiv_subtypeVal_sphere p)
  have hrange := (C.regular_height.isRegularPoint (C.height_embed p)).range_mfderiv_eq_ker_mfderiv
    (.of_forall C.height_embed) hi (by simp)
  rw [isRegularPoint_iff,
    mfderiv_comp p ((F.isFramedSurface.contMDiffAt hp).mdifferentiableAt (by simp)) hd]
  intro a
  obtain ⟨v, hv⟩ := hj (a, 0)
  have hker : v ∈ (mfderiv (𝓡 4) 𝓘(ℝ, ℝ) C.height (C.embed p)).ker :=
    LinearMap.mem_ker.mpr (congrArg Prod.snd hv)
  obtain ⟨w, hw⟩ := LinearMap.mem_range.mp (hrange.symm ▸ hker)
  exact ⟨w, (congrArg _ hw).trans (congrArg Prod.fst hv)⟩

/-- The framed link on the reading sphere is the actual intersection,
with the ordered normal equation pulled back through the chart
(F l.589–598, 692–701). -/
@[no_expose] def framedLink : FramedLink := by
  refine framedLinkOfSphere (C.embed ⁻¹' F.surface.carrier) (F.surface.f ∘ C.embed)
    (F.isFramedSurface.isClosed.preimage C.contMDiff_embed.continuous)
    (fun p hp => F.isFramedSurface.f_eq_zero (C.embed p) hp) ?_
    (fun p hp => C.regular_equation p hp)
  intro p hp
  have hsmooth := eventually_nhdsSet_iff_forall.mp F.isFramedSurface.smooth (C.embed p) hp
  have hzero := eventually_nhdsSet_iff_forall.mp F.isFramedSurface.zeros (C.embed p) hp
  refine (C.contMDiff_embed.continuous.continuousAt.eventually (hsmooth.and hzero)).mono
    (fun q hq => ⟨hq.1.comp q (C.contMDiff_embed q), fun hz => ?_⟩)
  apply (hq.2 hz).resolve_right
  intro hhole
  obtain ⟨i, hi⟩ := mem_iUnion.mp hhole
  exact Set.disjoint_left.mp C.clear (C.height_embed q)
    (mem_iUnion.mpr ⟨i, image_mono ball_subset_closedBall hi⟩)

/-- The spherical support consists of precisely the points on the original
filling in the unit-sphere chart (F l.589–598, 692–701). -/
theorem linkSupport_eq : linkSupport C.framedLink =
    sphere (0 : E4) 1 ∩ C.chart ⁻¹' F.surface.carrier := by
  rw [show linkSupport C.framedLink =
    (NormedSpace.normalize ⁻¹' (Subtype.val '' (C.embed ⁻¹' F.surface.carrier))) ∩
      sphere (0 : E4) 1 from rfl, cutCone_inter_sphere]
  exact Set.ext fun y => ⟨fun ⟨q, hq, hy⟩ => hy ▸ ⟨q.property, hq⟩,
    fun ⟨hy, hF⟩ => ⟨⟨y, hy⟩, hF, rfl⟩⟩

/-- The physical image of the constructed link is the transverse level
intersection of the actual filling (F l.692–701). -/
theorem image_linkSupport : C.chart '' linkSupport C.framedLink =
    F.surface.carrier ∩ C.height ⁻¹' {0} := by
  rw [C.linkSupport_eq, C.level_eq]
  exact Set.ext fun x => ⟨fun ⟨y, ⟨hy, hyF⟩, hxy⟩ => ⟨hxy ▸ hyF, ⟨y, hy, hxy⟩⟩,
    fun ⟨hxF, y, hy, hxy⟩ => ⟨y,
      ⟨hy, show C.chart y ∈ F.surface.carrier from hxy.symm ▸ hxF⟩, hxy⟩⟩

/-- The complete ordered normal equation agrees on the entire sphere
(F l.589–598). -/
theorem framedLink_equation (p : sphere (0 : E4) 1) :
    C.framedLink.f p = F.surface.f (C.chart p) :=
  sphereExtend_coe (F.surface.f ∘ C.embed) p

/-- There is a pole off the actual cut link (F l.590–591). -/
theorem nonempty_pole : Nonempty (LinkPole C.framedLink) :=
  nonempty_linkPole C.framedLink

/-- An admissible pole maps to a point outside the original filling
(F l.590–591). -/
theorem pole_avoids (p : LinkPole C.framedLink) : C.chart p.point ∉ F.surface.carrier :=
  fun h => p.avoids (C.linkSupport_eq.symm ▸
    (show (p.point : E4) ∈ sphere 0 1 ∩ C.chart ⁻¹' F.surface.carrier from
      ⟨p.point.property, h⟩))

/-- The pole reading sees exactly the points of the original filling
in its stereographic coordinates (F l.590–591, 596–601). -/
theorem pole_support (p : LinkPole C.framedLink) :
    p.support = (C.chart ∘ p.lift) ⁻¹' F.surface.carrier := by
  rw [LinkPole.support, C.linkSupport_eq]
  exact Set.ext fun x => ⟨And.right, fun hx =>
    ⟨mem_sphere_zero_iff_norm.mpr (p.norm_lift x), hx⟩⟩

/-- Both ordered framing coordinates pull back unchanged in the pole
reading (F l.590–591, 596–601). -/
theorem pole_equation (p : LinkPole C.framedLink) (x : EuclideanSpace ℝ (Fin 3)) :
    p.equation x = F.surface.f (C.chart (p.lift x)) :=
  C.framedLink_equation ⟨p.lift x, mem_sphere_zero_iff_norm.mpr (p.norm_lift x)⟩

/-- A ball-free shell in an oriented chart supplies an actual transverse
reading sphere and hence its framed link and pole readings
(F l.589–598, 692–701). -/
theorem exists_inShell (F : Filling H X o c) {β : E4 → X} {U : Set E4} {a b : ℝ}
    (ha : 1 ≤ a) (hab : a < b) (hU : IsOpen U) (hball : closedBall (0 : E4) b ⊆ U)
    (hinj : InjOn β U)
    (hloc : ∀ z ∈ U, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ β z ∧
      TauCeti.Manifold.Orientation.IsOrientationPreservingAt stdOrientation o β z)
    (hclear : Disjoint (β '' {z | a < ‖z‖ ∧ ‖z‖ < b}) (closedInputRegion F)) :
    ∃ r ∈ Ioo a b, ∃ C : TransverseReadingSphere F, C.chart = fun z => β (r • z) := by
  obtain ⟨r, hr, height, hsmooth, hlevel, hdisj, hregular, htrans⟩ :=
    exists_transverse_readingSphere F ha hab hU hball hinj (fun z hz => (hloc z hz).1) hclear
  have hpos : 0 < r := zero_lt_one.trans (ha.trans_lt hr.1)
  let scale := scaleDiffeo r hpos
  let γ := β ∘ scale
  have hγ : IsBallChart o γ := by
    refine ⟨scale ⁻¹' U, hU.preimage scale.toHomeomorph.continuous, ?_,
      hinj.comp scale.injective.injOn (fun _ hz => hz), fun z hz => ?_⟩
    · intro z hz
      exact hball (closedBall_subset_closedBall hr.2.le
        (mem_closedBall_zero_iff.mpr (by
          simpa only [scale, scaleDiffeo_apply, norm_smul, Real.norm_of_nonneg hpos.le]
            using mul_le_of_le_one_right hpos.le (mem_closedBall_zero_iff.mp hz))))
    · exact ⟨(scale.isLocalDiffeomorph z).comp (hg := (hloc (scale z) hz).1),
        (hloc (scale z) hz).2.comp (isOrientationPreservingAt_scaleDiffeo r hpos z)⟩
  have hsphere : scale '' sphere (0 : E4) 1 = sphere 0 r := by
    change r • sphere (0 : E4) 1 = sphere 0 r
    simpa only [smul_zero,
      Real.norm_of_nonneg hpos.le, mul_one] using smul_sphere' hpos.ne' (0 : E4) 1
  have hγlevel : height ⁻¹' {0} = γ '' sphere 0 1 := by
    rw [hlevel, show γ '' sphere 0 1 = β '' (scale '' sphere 0 1) from image_comp .., hsphere]
  exact ⟨r, hr, ⟨γ, hγ, height, hsmooth, hregular, hγlevel, hdisj, htrans⟩, rfl⟩

end TransverseReadingSphere

end ExoticS4.Movie
