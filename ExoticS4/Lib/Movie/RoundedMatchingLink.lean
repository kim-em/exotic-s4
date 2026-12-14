/- Spherical framed links from rounded matchings (F l.1203–1206, 1296–1300). -/
module

public import ExoticS4.Lib.Movie.RoundedMatchingArcs
public import ExoticS4.Lib.Movie.ReadingCutLink
public import ExoticS4.Lib.Movie.SmoothLinkCrossings

/-!
# The framed spherical rounding

Put the planar rounding in a specified stereographic chart. The ordered
normal equation consists of the planar equation and the transverse height.
Its regular zero locus lifts to a framed spherical link with the actual
projected carrier and framing.
-/

public noncomputable section

namespace ExoticS4.Movie.RoundedMatching

open Set Metric Function Filter TauCeti SmoothSphericalCrossings
open scoped Manifold ContDiff EuclideanSpace Topology

local notation "S3" => sphere (0 : E4) 1
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by simp⟩

variable {m : ℕ}

/-- The projection pole for the planar rounding (F l.1203–1206, 1296–1300).
This point belongs to the separately prescribed equatorial unknot. -/
@[expose] def point : S3 := ⟨EuclideanSpace.single 0 1, by simp⟩

/-- Place the planar rounded carrier at height zero in the pole chart
(F l.1203–1206, 1296–1300). -/
@[expose] def spatialCarrier (a b : Matching m) (s : ℝ) : Set E3 :=
  (fun p => planeLift (p.1 + s, p.2)) '' carrier a b

/-- The ordered normal equation in the stereographic chart
(F l.1203–1206, 1296–1300). -/
def normalEquation (a b : Matching m) (s : ℝ) (z : E3) : E2 :=
  !₂[equation a b ((plane z).1 - s, (plane z).2), height z]

private theorem height_planeLift (p : ℝ × ℝ) : height (planeLift p) = 0 := by
  simp [height, planeLift, EuclideanSpace.proj, EuclideanSpace.single]

private theorem plane_vertical : plane (EuclideanSpace.single 2 1 : E3) = 0 := by
  simp [plane, EuclideanSpace.proj, EuclideanSpace.single]

private theorem height_vertical : height (EuclideanSpace.single 2 1 : E3) = 1 := by
  simp [height, EuclideanSpace.proj]

/-- The normal equation cuts out precisely the embedded planar rounding in
three-space (F l.1203–1206, 1296–1300). -/
theorem normalEquation_eq_zero_iff (a b : Matching m) (s : ℝ) (z : E3) :
    normalEquation a b s z = 0 ↔ z ∈ spatialCarrier a b s := by
  constructor
  · intro hz
    have h₀ : equation a b ((plane z).1 - s, (plane z).2) = 0 :=
      congrArg (fun w : E2 => w 0) hz
    have h₁ : height z = 0 := congrArg (fun w : E2 => w 1) hz
    refine ⟨_, (equation_eq_zero_iff _ _ _).mp h₀, point_eq_of_plane_height_eq ?_ ?_⟩
    · rw [rightInverse_plane]
      simp
    · rw [height_planeLift, h₁]
  · rintro ⟨p, hp, rfl⟩
    have h₀ : equation a b p = 0 := (equation_eq_zero_iff _ _ _).mpr hp
    apply PiLp.ext
    intro i
    fin_cases i
    · change equation a b ((plane (planeLift (p.1 + s, p.2))).1 - s,
        (plane (planeLift (p.1 + s, p.2))).2) = 0
      rw [rightInverse_plane]
      simpa only [add_sub_cancel_right] using h₀
    · exact height_planeLift _

private theorem contDiff_normalEquation (a b : Matching m) (s : ℝ) :
    ContDiff ℝ ∞ (normalEquation a b s) := by
  have hplane : ContDiff ℝ ∞ (fun z : E3 => ((plane z).1 - s, (plane z).2)) := by
    exact (plane.contDiff.fst.sub contDiff_const).prodMk plane.contDiff.snd
  apply contDiff_euclidean.mpr
  intro i
  fin_cases i
  · exact (contDiff_equation a b).comp hplane
  · exact height.contDiff

private theorem surjective_fderiv_normalEquation (a b : Matching m) (s : ℝ) {z : E3}
    (hz : z ∈ spatialCarrier a b s) : Surjective (fderiv ℝ (normalEquation a b s) z) := by
  let p := ((plane z).1 - s, (plane z).2)
  let F := fderiv ℝ (equation a b) p
  have hz0 := (normalEquation_eq_zero_iff a b s z).mpr hz
  have hp : p ∈ carrier a b := (equation_eq_zero_iff _ _ _).mp (congrArg (fun w : E2 => w 0) hz0)
  have hF : F ≠ 0 := fderiv_equation_ne_zero hp
  obtain ⟨u, hu⟩ : ∃ u, F u ≠ 0 := by
    by_contra! hu
    exact hF (ContinuousLinearMap.ext hu)
  have ht : HasFDerivAt (fun x : E3 => ((plane x).1 - s, (plane x).2)) plane z := by
    convert (plane.hasFDerivAt (x := z)).sub_const (s, (0 : ℝ)) using 1
    exact funext fun x => Prod.ext rfl (sub_zero _).symm
  have hplan := ((contDiff_equation a b).differentiable (by simp) p).hasFDerivAt.comp z ht
  let D := fderiv ℝ (normalEquation a b s) z
  have h0 : (EuclideanSpace.proj 0).comp D = F.comp plane := by
    exact (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt.comp z
      ((contDiff_normalEquation a b s).differentiable (by simp) z).hasFDerivAt).fderiv).symm.trans
        hplan.fderiv
  have h1 : (EuclideanSpace.proj 1).comp D = height := by
    exact (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt.comp z
      ((contDiff_normalEquation a b s).differentiable (by simp) z).hasFDerivAt).fderiv).symm.trans
        height.hasFDerivAt.fderiv
  intro w
  let v : E3 := planeLift ((w 0 / F u) • u) + w 1 • EuclideanSpace.single 2 1
  refine ⟨v, PiLp.ext fun i => ?_⟩
  fin_cases i
  · change (D v) 0 = w 0
    have h := DFunLike.congr_fun h0 v
    change (D v) 0 = F (plane v) at h
    rw [h]
    simp [v, rightInverse_plane u, plane_vertical, smul_eq_mul, hu]
  · change (D v) 1 = w 1
    have h := DFunLike.congr_fun h1 v
    change (D v) 1 = height v at h
    rw [h]
    simp [v, height_planeLift, height_vertical]

/-- Inverse stereographic image of the rounded carrier (F l.1203–1206, 1296–1300). -/
@[expose] def sphereCarrier (a b : Matching m) (s : ℝ) : Set S3 :=
  (stereographic' 3 point).symm '' spatialCarrier a b s

private def sphereEquation (a b : Matching m) (s : ℝ) : S3 → E2 :=
  normalEquation a b s ∘ stereographic' 3 point

private theorem isCompact_spatialCarrier (a b : Matching m) (s : ℝ) :
    IsCompact (spatialCarrier a b s) :=
  (isCompact_carrier a b).image
    (planeLift.continuous.comp ((continuous_fst.add continuous_const).prodMk continuous_snd))

private theorem isClosed_sphereCarrier (a b : Matching m) (s : ℝ) :
    IsClosed (sphereCarrier a b s) :=
  ((isCompact_spatialCarrier a b s).image
    (isSmoothEmbedding_stereographic'_symm point (k := ∞)).contMDiff.continuous).isClosed

private theorem mem_source_of_mem_sphereCarrier {a b : Matching m} {s : ℝ} {p : S3}
    (hp : p ∈ sphereCarrier a b s) : p ∈ (stereographic' 3 point).source := by
  obtain ⟨z, _, rfl⟩ := hp
  exact (stereographic' 3 point).map_target (by simp)

private theorem sphereEquation_eq_zero_iff {a b : Matching m} {s : ℝ} {p : S3}
    (hp : p ∈ (stereographic' 3 point).source) :
    sphereEquation a b s p = 0 ↔ p ∈ sphereCarrier a b s := by
  rw [sphereEquation, Function.comp_apply, normalEquation_eq_zero_iff]
  exact ⟨fun h => ⟨_, h, (stereographic' 3 point).left_inv hp⟩, fun ⟨z, hz, he⟩ =>
    (congrArg (stereographic' 3 point) he).symm ▸
      ((stereographic' 3 point).right_inv (by simp) ▸ hz)⟩

private theorem contMDiffAt_sphereEquation {a b : Matching m} {s : ℝ} {p : S3}
    (hp : p ∈ (stereographic' 3 point).source) :
    ContMDiffAt (𝓡 3) (𝓡 2) ∞ (sphereEquation a b s) p :=
  ((contDiff_normalEquation a b s).contMDiff.contMDiffAt).comp p
    ((contMDiffOn_of_mem_maximalAtlas (stereographic'_mem_maximalAtlas point)).contMDiffAt
      ((stereographic' 3 point).open_source.mem_nhds hp))

private theorem isRegularPoint_sphereEquation {a b : Matching m} {s : ℝ} {p : S3}
    (hp : p ∈ sphereCarrier a b s) : IsRegularPoint (𝓡 3) (𝓡 2) (sphereEquation a b s) p := by
  obtain ⟨z, hz, rfl⟩ := hp
  let lift := (stereographic' 3 point).symm
  have he : sphereEquation a b s ∘ lift = normalEquation a b s :=
    funext fun x => congrArg (normalEquation a b s) ((stereographic' 3 point).right_inv (by simp))
  have hd := (contMDiffAt_sphereEquation (a := a) (b := b) (s := s)
    ((stereographic' 3 point).map_target
      (show z ∈ (stereographic' 3 point).target by simp))).mdifferentiableAt (by simp)
  have hl := (isSmoothEmbedding_stereographic'_symm point (k := ∞)).contMDiff.mdifferentiable
    (by simp) z
  have hcomp := mfderiv_comp z hd hl
  rw [he] at hcomp
  have hreg : IsRegularPoint (𝓡 3) (𝓡 2) (normalEquation a b s) z :=
    isRegularPoint_iff_surjective_fderiv.mpr (surjective_fderiv_normalEquation a b s hz)
  exact isRegularPoint_iff.mpr (Function.Surjective.of_comp (hcomp ▸ isRegularPoint_iff.mp hreg))

/-- The framed rounding of two noncrossing matchings at arity at least two
with the given horizontal translation (F l.1203–1206, 1296–1300). -/
def sphericalLink (a b : Matching (m + 2)) (s : ℝ) : FramedLink :=
  framedLinkOfSphere (sphereCarrier a b s) (sphereEquation a b s) (isClosed_sphereCarrier a b s)
    (fun _ hp => (sphereEquation_eq_zero_iff (mem_source_of_mem_sphereCarrier hp)).mpr hp)
    (fun _ hp => by
      filter_upwards [(stereographic' 3 point).open_source.mem_nhds
        (mem_source_of_mem_sphereCarrier hp)] with q hq
      exact ⟨contMDiffAt_sphereEquation hq, (sphereEquation_eq_zero_iff hq).mp⟩)
    (fun _ hp => isRegularPoint_sphereEquation hp)

/-- The spherical carrier is exactly the inverse stereographic image of the
planar rounding (F l.1203–1206, 1296–1300). -/
theorem linkSupport_sphericalLink (a b : Matching (m + 2)) (s : ℝ) :
    linkSupport (sphericalLink a b s) = Subtype.val '' sphereCarrier a b s :=
  linkSupport_framedLinkOfSphere _ _ _ _ _ _

/-- The common projection point misses the rounded spherical carrier
(F l.1203–1206, 1296–1300). -/
theorem point_notMem_linkSupport (a b : Matching (m + 2)) (s : ℝ) :
    (point : E4) ∉ linkSupport (sphericalLink a b s) := by
  intro h
  rw [linkSupport_sphericalLink] at h
  obtain ⟨p, hp, he⟩ := h
  have hn := mem_source_of_mem_sphereCarrier hp
  rw [Subtype.ext he, stereographic'_source] at hn
  exact hn (mem_singleton _)

/-- The same pole is available for every spherical rounding
(F l.1203–1206, 1296–1300). -/
@[expose] def pole (a b : Matching (m + 2)) (s : ℝ) : LinkPole (sphericalLink a b s) :=
  ⟨point, point_notMem_linkSupport a b s⟩

/-- The actual carrier in the specified pole chart has no crossings
(F l.1203–1206, 1296–1300). -/
theorem pole_support (a b : Matching (m + 2)) (s : ℝ) :
    (pole a b s).support = spatialCarrier a b s := by
  ext z
  rw [LinkPole.support, mem_preimage, linkSupport_sphericalLink]
  constructor
  · rintro ⟨p, ⟨w, hw, hw'⟩, hp⟩
    have he : (stereographic' 3 point).symm w = (stereographic' 3 point).symm z :=
      hw'.trans (Subtype.ext hp)
    have he' := congrArg (stereographic' 3 point) he
    rw [(stereographic' 3 point).right_inv (by simp),
      (stereographic' 3 point).right_inv (by simp)] at he'
    exact he' ▸ hw
  · exact fun h => ⟨_, ⟨z, h, rfl⟩, rfl⟩

/-- The full normal framing in the specified pole chart is the ordered
planar equation and transverse coordinate (F l.1276–1279, 1296–1300). -/
theorem pole_equation (a b : Matching (m + 2)) (s : ℝ) (z : E3) :
    (pole a b s).equation z = normalEquation a b s z := by
  change (sphericalLink a b s).f ((stereographic' 3 point).symm z) = _
  exact (framedLinkOfSphere_equation _ _ _ _ _ _ ((stereographic' 3 point).symm z)).trans
    (congrArg (normalEquation a b s) ((stereographic' 3 point).right_inv (by simp)))

end ExoticS4.Movie.RoundedMatching
