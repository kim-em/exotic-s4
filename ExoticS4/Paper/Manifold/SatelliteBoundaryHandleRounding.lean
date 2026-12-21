import ExoticS4.Paper.Manifold.SatelliteBoundaryHandleCorners
import TauCeti.Geometry.Manifold.ContMDiff.Sqrt
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # Local rounding of the satellite foot graphs

X l.1445–1451. In the signed half-plane at an inner cuff, the original
radial depth is continuous and smooth off the corner. A smooth cutoff
sets this depth to zero near the corner and leaves it unchanged outside
a fixed small neighborhood. Substitution in the foot's angular coordinate
rounds the local graph while retaining its original angular coordinate
outside that neighborhood. No global gluing of the local foot disks is
asserted here.
-/

open Set Topology TopologicalSpace Manifold TauCeti Filter
open scoped unitInterval ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.BandDisk

open AnnulusEndpoint

local instance : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by simp⟩
open private InnerCorner.plane_nonneg from ExoticS4.Paper.Manifold.SatelliteInnerCorner

/-- Squared distance to the inner corner in its signed smooth half-plane
coordinates (X l.1445–1451). -/
def cornerNormSq (q : ℝ × EuclideanHalfSpace 1) : ℝ := q.1 ^ 2 + (q.2.val 0) ^ 2

private theorem cornerNormSq_smooth : ContMDiff footHalfPlaneModel 𝓘(ℝ) ∞ cornerNormSq :=
  (contMDiff_fst.pow 2).add
    (((EuclideanHalfSpace.contMDiff_val_zero (k := ∞)).comp contMDiff_snd).pow 2)

/-- The native radial depth recovered from the actual inner-cuff rounding
chart. It is nonnegative but need not be smooth at the corner
(X l.1445–1451). -/
def nativeCornerDepth (q : ℝ × EuclideanHalfSpace 1) : ℝ :=
  (InnerCorner.plane.symm (q.1, q.2.val 0)).1

/-- The native radial depth is nonnegative everywhere in the signed
half-plane (X l.1445–1451). -/
theorem nativeCornerDepth_nonneg (q : ℝ × EuclideanHalfSpace 1) :
    0 ≤ nativeCornerDepth q := by
  have h := (InnerCorner.plane_nonneg
    (InnerCorner.plane.symm (q.1, q.2.val 0)).1
    (InnerCorner.plane.symm (q.1, q.2.val 0)).2).mp (by
      rw [Prod.mk.eta, InnerCorner.plane.apply_symm_apply]
      exact q.2.property)
  exact h.1

/-- The local foot rounding freezes the radial depth near each corner
and retains it away from that corner (X l.1445–1451). -/
def roundedCornerDepth (q : ℝ × EuclideanHalfSpace 1) : ℝ :=
  Real.smoothTransition (1024 * cornerNormSq q - 1) * nativeCornerDepth q

/-- The modified depth vanishes on a whole neighborhood of the corner
(X l.1445–1451). -/
theorem roundedCornerDepth_eq_zero {q : ℝ × EuclideanHalfSpace 1}
    (hq : cornerNormSq q ≤ 1 / 1024) : roundedCornerDepth q = 0 := by
  rw [roundedCornerDepth, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]

/-- Outside the small rounding neighborhood the native depth is retained
exactly (X l.1445–1451). -/
theorem roundedCornerDepth_eq_native {q : ℝ × EuclideanHalfSpace 1}
    (hq : 1 / 512 ≤ cornerNormSq q) : roundedCornerDepth q = nativeCornerDepth q := by
  rw [roundedCornerDepth, Real.smoothTransition.one_of_one_le (by linarith), one_mul]

/-- The modified radial depth stays between zero and the native depth
(X l.1445–1451). -/
theorem roundedCornerDepth_bounds (q : ℝ × EuclideanHalfSpace 1) :
    0 ≤ roundedCornerDepth q ∧ roundedCornerDepth q ≤ nativeCornerDepth q :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (nativeCornerDepth_nonneg q),
    mul_le_of_le_one_left (nativeCornerDepth_nonneg q) (Real.smoothTransition.le_one _)⟩

/-- The frozen depth is smooth on the entire signed half-plane, including
its boundary origin (X l.1445–1451). -/
theorem roundedCornerDepth_smooth :
    ContMDiff footHalfPlaneModel 𝓘(ℝ) ∞ roundedCornerDepth := by
  intro q
  by_cases hq : cornerNormSq q = 0
  · have hn : cornerNormSq q < 1 / 1024 := by rw [hq]; norm_num
    have he : roundedCornerDepth =ᶠ[𝓝 q] fun _ ↦ (0 : ℝ) := by
      filter_upwards [(isOpen_lt cornerNormSq_smooth.continuous continuous_const).mem_nhds hn]
        with x hx
      exact roundedCornerDepth_eq_zero hx.le
    exact contMDiffAt_const.congr_of_eventuallyEq he
  · have hn : (q.1, q.2.val 0) ∈ ({(0, 0)} : Set (ℝ × ℝ))ᶜ := by
      intro he
      have h₁ := congrArg Prod.fst he
      have h₂ := congrArg Prod.snd he
      change q.1 = 0 at h₁
      change q.2.val 0 = 0 at h₂
      exact hq (by simp [cornerNormSq, h₁, h₂])
    have hp : ContMDiffAt footHalfPlaneModel 𝓘(ℝ, ℝ × ℝ) ∞
        (fun x : ℝ × EuclideanHalfSpace 1 ↦ (x.1, x.2.val 0)) q :=
      contMDiff_fst.contMDiffAt.prodMk_space
        (((EuclideanHalfSpace.contMDiff_val_zero (k := ∞)).comp contMDiff_snd).contMDiffAt)
    have hd : ContMDiffAt footHalfPlaneModel 𝓘(ℝ) ∞ nativeCornerDepth q :=
      (contDiff_fst.contMDiff.contMDiffAt.comp _
        (((InnerCorner.plane_smooth_off_corner.2.contMDiffOn _ hn).contMDiffAt
          (isOpen_compl_singleton.mem_nhds hn)).comp q hp))
    exact (Real.smoothTransition.contDiff.contMDiff.contMDiffAt.comp q
      ((contMDiff_const.mul cornerNormSq_smooth).sub contMDiff_const).contMDiffAt).mul hd

private def radialVector (i : Fin 2) (c : Bool) (d : ℝ) : ℂ :=
  ⟨(if c then -1 else 1) * √((1 / 4 + d) ^ 2 - (footLevel i).val ^ 2), (footLevel i).val⟩

private theorem radialVector_radicand_pos (i : Fin 2) {d : ℝ} (hd : 0 ≤ d) :
    0 < (1 / 4 + d) ^ 2 - (footLevel i).val ^ 2 := by
  have hy := (footLevel i).property
  nlinarith [mul_nonneg (show 0 ≤ (footLevel i).val + 1 / 8 by linarith [hy.1])
    (show 0 ≤ 1 / 8 - (footLevel i).val by linarith [hy.2])]

private theorem radialVector_norm (i : Fin 2) (c : Bool) {d : ℝ} (hd : 0 ≤ d) :
    ‖radialVector i c d‖ = 1 / 4 + d := by
  have hs := Real.sq_sqrt (radialVector_radicand_pos i hd).le
  have hn := Complex.sq_norm_sub_sq_re (radialVector i c d)
  have hre : (radialVector i c d).re ^ 2 =
      √((1 / 4 + d) ^ 2 - (footLevel i).val ^ 2) ^ 2 := by
    cases c <;> simp [radialVector]
  have him : (radialVector i c d).im = (footLevel i).val := rfl
  rw [hre, him] at hn
  exact (sq_eq_sq₀ (norm_nonneg _) (by linarith : 0 ≤ 1 / 4 + d)).mp (by nlinarith)

private def radialPoint (i : Fin 2) (c : Bool) (d : ℝ) (hd : 0 ≤ d) : puncturedSpace ℂ :=
  ⟨radialVector i c d, mem_puncturedSpace.mpr (norm_pos_iff.mp (by
    rw [radialVector_norm i c hd]
    linarith))⟩

/-- The angular coordinate of the native foot at radial depth `d`, before
or after substitution of the rounded depth (X l.1445–1451). -/
def footAngleAtDepth (i : Fin 2) (c : Bool) (d : ℝ) (hd : 0 ≤ d) : Circle :=
  (sphereProdRealDiffeomorph (n := 1) |>.symm (radialPoint i c d hd)).1

/-- The angular coordinate of the locally rounded actual foot graph
(X l.1445–1451). -/
def roundedFootAngle (i : Fin 2) (c : Bool) (q : ℝ × EuclideanHalfSpace 1) : Circle :=
  footAngleAtDepth i c (roundedCornerDepth q) (roundedCornerDepth_bounds q).1

/-- The local angular replacement is smooth on the entire signed
half-plane, including through the physical cuff corner (X l.1445–1451). -/
theorem roundedFootAngle_smooth (i : Fin 2) (c : Bool) :
    ContMDiff footHalfPlaneModel (𝓡 1) ∞ (roundedFootAngle i c) := by
  have hr : ContMDiff footHalfPlaneModel 𝓘(ℝ) ∞
      (fun q ↦ (1 / 4 + roundedCornerDepth q) ^ 2 - (footLevel i).val ^ 2) :=
    ((contMDiff_const.add roundedCornerDepth_smooth).pow 2).sub contMDiff_const
  have hs := hr.sqrt (fun q ↦ (radialVector_radicand_pos i (roundedCornerDepth_bounds q).1).ne')
  have hv : ContMDiff footHalfPlaneModel 𝓘(ℝ, ℂ) ∞
      (fun q ↦ radialVector i c (roundedCornerDepth q)) := by
    simp only [radialVector, Complex.mk_eq_add_mul_I]
    exact (Complex.ofRealCLM.contDiff.contMDiff.comp (contMDiff_const.mul hs)).add
      contMDiff_const
  have hp : ContMDiff footHalfPlaneModel 𝓘(ℝ, ℂ) ∞
      (fun q ↦ radialPoint i c (roundedCornerDepth q) (roundedCornerDepth_bounds q).1) :=
    (TauCeti.ContMDiff.subtypeVal_comp_iff (puncturedSpace ℂ) _).mp hv
  exact contMDiff_fst.comp ((sphereProdRealDiffeomorph (n := 1)).symm.contMDiff.comp hp)

/-- The rounded graph retains the original foot angle outside the chosen
corner neighborhood (X l.1445–1451). -/
theorem roundedFootAngle_eq_native (i : Fin 2) (c : Bool) {q : ℝ × EuclideanHalfSpace 1}
    (hq : 1 / 512 ≤ cornerNormSq q) :
    roundedFootAngle i c q = footAngleAtDepth i c (nativeCornerDepth q)
      (nativeCornerDepth_nonneg q) := by
  unfold roundedFootAngle
  congr 1
  exact roundedCornerDepth_eq_native hq

private theorem footAngleAtDepth_radial (i : Fin 2) (c : Bool) (d : ℝ) (hd : 0 ≤ d) :
    (1 / 4 + d) • (footAngleAtDepth i c d hd : ℂ) = radialVector i c d := by
  change (1 / 4 + d) •
    ((sphereProdRealDiffeomorph (n := 1) |>.symm (radialPoint i c d hd)).1 : ℂ) = _
  rw [coe_sphereProdRealDiffeomorph_symm_apply_fst]
  change (1 / 4 + d) • (‖radialVector i c d‖⁻¹ • radialVector i c d) = _
  rw [radialVector_norm i c hd, smul_smul, mul_inv_cancel₀ (by linarith : 1 / 4 + d ≠ 0),
    one_smul]

/-- At native radius `1/4 + d` the foot angle has exactly the original
normal ordinate, rather than only its homotopy class (X l.1445–1451). -/
theorem footAngleAtDepth_im (i : Fin 2) (c : Bool) (d : ℝ) (hd : 0 ≤ d) :
    (1 / 4 + d) * (footAngleAtDepth i c d hd : ℂ).im = (footLevel i).val := by
  simpa [radialVector] using congrArg Complex.im (footAngleAtDepth_radial i c d hd)

/-- At the cuff itself the normalized radial vector is the exact angle
of the actual foot corner (X l.1445–1451). -/
theorem footAngleAtDepth_zero (i : Fin 2) (c : Bool) :
    footAngleAtDepth i c 0 le_rfl = footCornerAngle i c := by
  have hv : radialVector i c 0 =
      arc (endpointHeight c).val (footLevel i).val - InnerCorner.holeCenter c := by
    cases c <;> apply Complex.ext <;>
      norm_num [radialVector, arc, endpointHeight, InnerCorner.holeCenter, lip]
    ring
  have h := footAngleAtDepth_radial i c 0 le_rfl
  apply Subtype.ext
  change (footAngleAtDepth i c 0 le_rfl : ℂ) =
    4 * (arc (endpointHeight c).val (footLevel i).val - InnerCorner.holeCenter c)
  rw [← hv]
  have hh := congrArg (fun z : ℂ ↦ (4 : ℝ) • z) h
  simpa [smul_smul, Complex.real_smul] using hh

/-- The rounding fixes the actual foot's meridian angle at its cuff
corner (X l.1445–1451). -/
theorem roundedFootAngle_zero (i : Fin 2) (c : Bool) :
    roundedFootAngle i c (0, 0) = footCornerAngle i c := by
  unfold roundedFootAngle
  have hz := roundedCornerDepth_eq_zero (q := (0, 0)) (by norm_num [cornerNormSq])
  simpa only [hz] using footAngleAtDepth_zero i c

private def roundedGraph (i : Fin 2) (c : Bool) (q : ℝ × EuclideanHalfSpace 1) :
    CornerSpace := ((roundedFootAngle i c q, q.1), q.2)

private theorem roundedGraph_smooth (i : Fin 2) (c : Bool) :
    ContMDiff footHalfPlaneModel CornerModel ∞ (roundedGraph i c) :=
  ((roundedFootAngle_smooth i c).prodMk contMDiff_fst).prodMk contMDiff_snd

/-- The local domain of the rounded foot graph in the original cuff
chart, with no new smooth atlas placed on the bar (X l.1445–1451). -/
def roundedFootDomain (p : ℕ) (hp : Odd p) (i : Fin 2) (c u : Bool) :
    Opens (ℝ × EuclideanHalfSpace 1) :=
  ⟨roundedGraph i c ⁻¹' (cornerCoordinates p hp c u).target,
    (cornerCoordinates p hp c u).open_target.preimage (roundedGraph_smooth i c).continuous⟩

/-- The modified local foot graph in the actual smooth bar. It retains
its normal ordinate outside the corner neighborhood (X l.1445–1451). -/
def roundedFoot (p : ℕ) (hp : Odd p) (i : Fin 2) (c u : Bool)
    (q : roundedFootDomain p hp i c u) : Bar p hp :=
  (cornerCoordinates p hp c u).symm (roundedGraph i c q.val)

/-- The rounded local foot has exactly the prescribed graph in the
existing smooth cuff chart (X l.1445–1451). -/
@[simp] theorem roundedFoot_coordinates (p : ℕ) (hp : Odd p) (i : Fin 2) (c u : Bool)
    (q : roundedFootDomain p hp i c u) :
    cornerCoordinates p hp c u (roundedFoot p hp i c u q) =
      ((roundedFootAngle i c q.val, q.val.1), q.val.2) :=
  (cornerCoordinates p hp c u).right_inv q.property

open private cornerCoordinates_symm_smooth corner_boundary_iff
  from ExoticS4.Paper.Manifold.SatelliteBoundaryHandleCorners

/-- The modified local foot is smooth through its cuff corner in the
original bar atlas (X l.1445–1451). -/
theorem roundedFoot_smooth (p : ℕ) (hp : Odd p) (i : Fin 2) (c u : Bool) :
    ContMDiff footHalfPlaneModel (𝓡∂ 3) ∞ (roundedFoot p hp i c u) := by
  intro q
  exact (cornerCoordinates_symm_smooth p hp c u q.property).comp q
    ((roundedGraph_smooth i c).comp contMDiff_subtypeVal).contMDiffAt

/-- The modified local foot is embedded, since projection to the two
half-plane coordinates is a left inverse in the cuff chart
(X l.1445–1451). -/
theorem roundedFoot_embedding (p : ℕ) (hp : Odd p) (i : Fin 2) (c u : Bool) :
    IsEmbedding (roundedFoot p hp i c u) := by
  let e := cornerCoordinates p hp c u
  let s : roundedFootDomain p hp i c u → e.target :=
    fun q ↦ ⟨roundedGraph i c q.val, q.property⟩
  have hg : IsEmbedding (roundedGraph i c) :=
    Function.LeftInverse.isEmbedding
      (f := fun q : CornerSpace ↦ (q.1.2, q.2)) (g := roundedGraph i c)
      (fun _ ↦ rfl) (by fun_prop) (roundedGraph_smooth i c).continuous
  have hs : IsEmbedding s := IsEmbedding.subtypeVal.of_comp_iff.mp
    (hg.comp IsEmbedding.subtypeVal)
  exact e.open_source.isOpenEmbedding_subtypeVal.isEmbedding.comp
    (e.toHomeomorphSourceTarget.symm.isEmbedding.comp hs)

/-- The rounded graph has rank two also on the intrinsic boundary
(X l.1445–1451). -/
theorem roundedFoot_immersive (p : ℕ) (hp : Odd p) (i : Fin 2) (c u : Bool)
    (q : roundedFootDomain p hp i c u) :
    Function.Injective (mfderiv footHalfPlaneModel (𝓡∂ 3) (roundedFoot p hp i c u) q) := by
  let proj : CornerSpace → ℝ × EuclideanHalfSpace 1 := fun z ↦ (z.1.2, z.2)
  have hproj : ContMDiff CornerModel footHalfPlaneModel ∞ proj :=
    (contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd
  have hg : Function.Injective (mfderiv footHalfPlaneModel CornerModel
      (roundedGraph i c) q.val) :=
    mfderiv_injective_of_leftInverse (hproj.mdifferentiableAt (by simp))
      ((roundedGraph_smooth i c).mdifferentiableAt (by simp)) (fun _ ↦ rfl)
  have hs : Function.Injective (mfderiv footHalfPlaneModel CornerModel
      (roundedGraph i c ∘ Subtype.val) q) :=
    injective_mfderiv_comp hg (bijective_mfderiv_subtype_val q).injective
  have hi : IsLocalDiffeomorphAt CornerModel (𝓡∂ 3) ∞
      (cornerCoordinates p hp c u).symm (roundedGraph i c q.val) :=
    isLocalDiffeomorphAt_of_eqOn (Φ := (cornerPartialDiffeomorph p hp c u).symm)
      q.property (fun _ _ ↦ rfl)
  exact injective_mfderiv_comp (hi.mfderivToContinuousLinearEquiv (by simp)).injective hs

/-- The rounded graph meets the intrinsic bar boundary exactly in its
half-plane boundary (X l.1445–1451). -/
theorem roundedFoot_mem_boundary_iff (p : ℕ) (hp : Odd p) (i : Fin 2) (c u : Bool)
    (q : roundedFootDomain p hp i c u) :
    roundedFoot p hp i c u q ∈ (𝓡∂ 3).boundary (Bar p hp) ↔ q.val.2.val 0 = 0 := by
  have hx := (cornerCoordinates p hp c u).map_target q.property
  have hl := cornerCoordinates_local p hp c u hx
  change (𝓡∂ 3).IsBoundaryPoint
    ((cornerCoordinates p hp c u).symm (roundedGraph i c q.val)) ↔ _
  rw [hl.isBoundaryPoint_iff (by simp), corner_boundary_iff,
    (cornerCoordinates p hp c u).right_inv q.property]
  rfl

/-- The local rounded foot domain contains the corresponding original
cuff corner (X l.1445–1451). -/
theorem roundedFootDomain_zero (p : ℕ) (hp : Odd p) (i : Fin 2) (c u : Bool) :
    (0, 0) ∈ roundedFootDomain p hp i c u := by
  obtain ⟨hs, he⟩ := cornerCoordinates_cuff p hp c u (footCornerAngle i c)
  change roundedGraph i c (0, 0) ∈ (cornerCoordinates p hp c u).target
  change ((roundedFootAngle i c (0, 0), 0), 0) ∈ _
  rw [roundedFootAngle_zero, ← he]
  exact (cornerCoordinates p hp c u).map_source hs

/-- Local rounding fixes the original physical foot corner pointwise
(X l.1445–1451). -/
theorem roundedFoot_zero_eq_foot (p : ℕ) (hp : Odd p) (i : Fin 2) (c u : Bool) :
    roundedFoot p hp i c u ⟨(0, 0), roundedFootDomain_zero p hp i c u⟩ =
      foot p hp i (endpointHeight c, endpointHeight u) := by
  have he : roundedFoot p hp i c u ⟨(0, 0), roundedFootDomain_zero p hp i c u⟩ =
      cornerDisk p hp c u (footCornerAngle i c)
        ⟨(0, 0), cornerDiskDomain_zero p hp c u (footCornerAngle i c)⟩ := by
    change (cornerCoordinates p hp c u).symm ((roundedFootAngle i c (0, 0), 0), 0) = _
    rw [roundedFootAngle_zero]
    rfl
  exact he.trans (cornerDisk_zero_eq_foot p hp i c u)

private theorem footAngleAtDepth_injective (c : Bool) (d : ℝ) (hd : 0 ≤ d) :
    Function.Injective (fun i ↦ footAngleAtDepth i c d hd) := by
  intro i j he
  change footAngleAtDepth i c d hd = footAngleAtDepth j c d hd at he
  have hi := footAngleAtDepth_im i c d hd
  have hj := footAngleAtDepth_im j c d hd
  rw [he] at hi
  have hy : (footLevel i).val = (footLevel j).val := hi.symm.trans hj
  fin_cases i <;> fin_cases j <;> norm_num [footLevel] at *

/-- The two rounded local foot graphs in any one cuff chart are disjoint
also throughout the interpolation annulus (X l.1448–1451). -/
theorem roundedFeet_disjoint (p : ℕ) (hp : Odd p) (c u : Bool) :
    Pairwise fun i j ↦ Disjoint (range (roundedFoot p hp i c u))
      (range (roundedFoot p hp j c u)) := by
  intro i j hij
  apply disjoint_range_iff.mpr
  intro a b he
  have hc := congrArg (cornerCoordinates p hp c u) he
  rw [roundedFoot_coordinates, roundedFoot_coordinates] at hc
  have hq : a.val = b.val :=
    Prod.ext (congrArg (fun z : CornerSpace ↦ z.1.2) hc)
      (congrArg (fun z : CornerSpace ↦ z.2) hc)
  have ha := congrArg (fun z : CornerSpace ↦ z.1.1) hc
  change footAngleAtDepth i c (roundedCornerDepth a.val) _ =
    footAngleAtDepth j c (roundedCornerDepth b.val) _ at ha
  simp only [← hq] at ha
  exact hij (footAngleAtDepth_injective c _ _ ha)

open private InnerCorner.radialPoint from ExoticS4.Paper.Manifold.SatelliteInnerCorner

/-- Away from the rounding neighborhood, the actual point of the rounded
local foot has precisely the original normal ordinate in the native pants
constituent. Its radial depth is the one recovered from the original
cuff chart (X l.1445–1451). -/
theorem roundedFoot_native_ordinate (p : ℕ) (hp : Odd p) (i : Fin 2) (c u : Bool)
    (q : roundedFootDomain p hp i c u) (hq : 1 / 512 ≤ cornerNormSq q.val) :
    ∃ x : InnerCorner.Block,
      InnerCorner.radialBlock p hp c u x = roundedFoot p hp i c u q ∧
      InnerCorner.depth x = nativeCornerDepth q.val ∧
      (InnerCorner.radialPoint c x : ℂ).im = (footLevel i).val := by
  have hx := (cornerCoordinates p hp c u).map_target q.property
  obtain ⟨x, hs, ht, he⟩ :=
    (InnerCorner.mem_chart_source_iff p hp c u _).mp hx.1
  have hc := (InnerCorner.chart_radialBlock p hp c u x hs ht).2
  have hg := congrArg (cornerCoordinates p hp c u) he
  rw [(cornerCoordinates p hp c u).right_inv q.property] at hg
  change smoothCornerCoordinates (InnerCorner.chart p hp c u
    (InnerCorner.radialBlock p hp c u x)) =
      ((roundedFootAngle i c q.val, q.val.1), q.val.2) at hg
  have ha : x.1 = roundedFootAngle i c q.val :=
    (congrArg (fun z : Circle × ℝ × ℝ ↦ z.1) hc).symm.trans
      (congrArg (fun z : CornerSpace ↦ z.1.1) hg)
  have h₁ : (InnerCorner.plane (InnerCorner.depth x, x.2.2.val)).1 = q.val.1 :=
    (congrArg (fun z : Circle × ℝ × ℝ ↦ z.2.1) hc).symm.trans
      (congrArg (fun z : CornerSpace ↦ z.1.2) hg)
  have hn := congrArg (fun z : CornerSpace ↦ z.2.val 0) hg
  change (EuclideanHalfSpace.normalRay
    ((InnerCorner.chart p hp c u (InnerCorner.radialBlock p hp c u x)).2.2 : ℝ)).val 0 =
      q.val.2.val 0 at hn
  change max ((InnerCorner.chart p hp c u (InnerCorner.radialBlock p hp c u x)).2.2 : ℝ) 0 =
    q.val.2.val 0 at hn
  have hnonneg : 0 ≤ ((InnerCorner.chart p hp c u
      (InnerCorner.radialBlock p hp c u x)).2.2 : ℝ) :=
    (InnerCorner.chart p hp c u (InnerCorner.radialBlock p hp c u x)).2.2.property
  have hn' := (max_eq_left hnonneg).symm.trans hn
  have h₂ : (InnerCorner.plane (InnerCorner.depth x, x.2.2.val)).2 = q.val.2.val 0 :=
    (congrArg (fun z : Circle × ℝ × ℝ ↦ z.2.2) hc).symm.trans hn'
  have hplane : InnerCorner.plane (InnerCorner.depth x, x.2.2.val) =
      (q.val.1, q.val.2.val 0) := Prod.ext h₁ h₂
  have hd := congrArg (fun z : ℝ × ℝ ↦ (InnerCorner.plane.symm z).1) hplane
  change (InnerCorner.plane.symm (InnerCorner.plane (InnerCorner.depth x, x.2.2.val))).1 =
    nativeCornerDepth q.val at hd
  rw [Homeomorph.symm_apply_apply] at hd
  change InnerCorner.depth x = nativeCornerDepth q.val at hd
  refine ⟨x, he, hd, ?_⟩
  have hcenter : (InnerCorner.holeCenter c).im = 0 := by
    cases c <;> norm_num [InnerCorner.holeCenter]
  change (InnerCorner.holeCenter c + ((1 / 4 + InnerCorner.depth x : ℝ) : ℂ) *
    (x.1 : ℂ)).im = _
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, hcenter, zero_add]
  rw [ha, roundedFootAngle_eq_native i c hq]
  simpa only [hd] using
    footAngleAtDepth_im i c (nativeCornerDepth q.val) (nativeCornerDepth_nonneg q.val)

open private gap_pos from ExoticS4.Paper.Manifold.SatelliteBoundaryHandleCut

private theorem native_mem_foot (p : ℕ) (hp : Odd p) (i : Fin 2) (z : Pants) (t : I)
    (hy : (z : ℂ).im = (footLevel i).val) (hx : (z : ℂ).re ∈ Ioo (0 : ℝ) 1) :
    fromPants p hp (z, t) ∈ range (foot p hp i) := by
  have hb : (z : ℂ).im ∈ Icc (-(1 / 8) : ℝ) (1 / 8) := hy ▸ (footLevel i).property
  have hs : lip (z : ℂ).im ^ 2 = 1 / 16 - (z : ℂ).im ^ 2 := Real.sq_sqrt (by
    nlinarith [mul_nonneg (show 0 ≤ (z : ℂ).im + 1 / 8 by linarith [hb.1])
      (show 0 ≤ 1 / 8 - (z : ℂ).im by linarith [hb.2])])
  have hl := Real.sqrt_nonneg (1 / 16 - (z : ℂ).im ^ 2)
  change 0 ≤ lip (z : ℂ).im at hl
  have hn₀ := z.property.1
  have hn₁ := z.property.2.1
  have hsq₀ := Complex.sq_norm_sub_sq_re (z : ℂ)
  have hsq₁ := Complex.sq_norm_sub_sq_re ((z : ℂ) - 1)
  have hz₀ := norm_nonneg (z : ℂ)
  have hz₁ := norm_nonneg ((z : ℂ) - 1)
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
    sub_zero] at hsq₁
  have hleft : lip (z : ℂ).im ≤ (z : ℂ).re := by
    apply (sq_le_sq₀ hl hx.1.le).mp
    nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 4) hn₀ 2]
  have hright : (z : ℂ).re ≤ 1 - lip (z : ℂ).im := by
    have h : lip (z : ℂ).im ≤ 1 - (z : ℂ).re := by
      apply (sq_le_sq₀ hl (by linarith [hx.2])).mp
      nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 4) hn₁ 2]
    linarith
  let v : I := ⟨(coordinates z).1,
    div_nonneg (sub_nonneg.mpr hleft) (gap_pos _).le,
    (div_le_one (gap_pos _)).mpr (by linarith)⟩
  refine ⟨(v, t), congrArg (fromPants p hp) (Prod.ext (Subtype.ext ?_) rfl)⟩
  change arc (coordinates z).1 (footLevel i).val = (z : ℂ)
  rw [← hy]
  exact arc_coordinates z

open private InnerCorner.wallHeight InnerCorner.depth_bounds InnerCorner.radialBlock_embedding
  from ExoticS4.Paper.Manifold.SatelliteInnerCorner

/-- Outside the chosen corner neighborhood, each point of the rounded
local foot belongs to the original foot in the actual bar
(X l.1445–1451). -/
theorem roundedFoot_mem_foot_away (p : ℕ) (hp : Odd p) (i : Fin 2) (c u : Bool)
    (q : roundedFootDomain p hp i c u) (hq : 1 / 512 ≤ cornerNormSq q.val) :
    roundedFoot p hp i c u q ∈ range (foot p hp i) := by
  obtain ⟨x, he, hd, hy⟩ := roundedFoot_native_ordinate p hp i c u q hq
  have hx := (cornerCoordinates p hp c u).map_target q.property
  have hx' : InnerCorner.radialBlock p hp c u x ∈ (InnerCorner.chart p hp c u).source :=
    he.symm ▸ hx.1
  obtain ⟨x', hs', ht', he'⟩ :=
    (InnerCorner.mem_chart_source_iff p hp c u _).mp hx'
  have hxx : x' = x :=
    (InnerCorner.radialBlock_embedding p hp c u).injective he'
  subst x'
  have hc := (InnerCorner.chart_radialBlock p hp c u x hs' ht').2
  have hg := congrArg (cornerCoordinates p hp c u) he
  rw [roundedFoot_coordinates] at hg
  have ha : x.1 = roundedFootAngle i c q.val :=
    (congrArg (fun z : Circle × ℝ × ℝ ↦ z.1) hc).symm.trans
      (congrArg (fun z : CornerSpace ↦ z.1.1) hg)
  have hd0 := (InnerCorner.depth_bounds x).1
  have hv : (1 / 4 + InnerCorner.depth x) • (x.1 : ℂ) =
      radialVector i c (InnerCorner.depth x) := by
    rw [ha, roundedFootAngle_eq_native i c hq]
    simpa only [hd] using
      footAngleAtDepth_radial i c (InnerCorner.depth x) hd0
  have hz : (InnerCorner.radialPoint c x : ℂ) =
      InnerCorner.holeCenter c + radialVector i c (InnerCorner.depth x) := by
    change InnerCorner.holeCenter c + _ = _
    rw [show ((1 / 4 + InnerCorner.depth x : ℝ) : ℂ) * (x.1 : ℂ) =
      (1 / 4 + InnerCorner.depth x) • (x.1 : ℂ) by simp [Complex.real_smul], hv]
  have hroot : 0 < √((1 / 4 + InnerCorner.depth x) ^ 2 - (footLevel i).val ^ 2) :=
    Real.sqrt_pos.mpr (radialVector_radicand_pos i hd0)
  have hroot_le : √((1 / 4 + InnerCorner.depth x) ^ 2 - (footLevel i).val ^ 2) ≤
      1 / 4 + InnerCorner.depth x := by
    calc
      _ ≤ √((1 / 4 + InnerCorner.depth x) ^ 2) :=
        Real.sqrt_le_sqrt (sub_le_self _ (sq_nonneg _))
      _ = _ := Real.sqrt_sq (by linarith)
  have hr : (InnerCorner.radialPoint c x : ℂ).re ∈ Ioo (0 : ℝ) 1 := by
    rw [hz]
    have hb := (InnerCorner.depth_bounds x).2
    cases c <;> simp only [InnerCorner.holeCenter, Bool.false_eq_true, ite_false,
      ite_true, zero_add, Complex.add_re, Complex.one_re, radialVector, neg_one_mul,
      one_mul] <;> constructor <;> linarith
  rw [← he]
  exact native_mem_foot p hp i (InnerCorner.radialPoint c x) (InnerCorner.wallHeight u x.2.2)
    hy hr

/-- All eight rounded local patches of the two feet are pairwise disjoint
in the actual bar, including across distinct cuff charts
(X l.1448–1451). -/
theorem roundedFootPatches_disjoint (p : ℕ) (hp : Odd p) :
    Pairwise fun a b : Fin 2 × (Bool × Bool) ↦
      Disjoint (range (roundedFoot p hp a.1 a.2.1 a.2.2))
        (range (roundedFoot p hp b.1 b.2.1 b.2.2)) := by
  intro a b hab
  by_cases hc : a.2 = b.2
  · have hi : a.1 ≠ b.1 := fun h ↦ hab (Prod.ext h hc)
    rcases a with ⟨i, c, u⟩
    rcases b with ⟨j, d, v⟩
    change (c, u) = (d, v) at hc
    cases hc
    exact roundedFeet_disjoint p hp c u hi
  · apply disjoint_range_iff.mpr
    intro x y he
    have hx : roundedFoot p hp a.1 a.2.1 a.2.2 x ∈
        (InnerCorner.chart p hp a.2.1 a.2.2).source :=
      ((cornerCoordinates p hp a.2.1 a.2.2).map_target x.property).1
    have hy : roundedFoot p hp b.1 b.2.1 b.2.2 y ∈
        (InnerCorner.chart p hp b.2.1 b.2.2).source :=
      ((cornerCoordinates p hp b.2.1 b.2.2).map_target y.property).1
    exact disjoint_left.mp (InnerCorner.disjoint_chart_sources p hp hc) hx (he ▸ hy)

end ExoticS4.KnotBar.Satellite.MarkedSatellite.BandDisk
