import ExoticS4.Paper.Manifold.SatelliteRimRectangleAmbientCorrection
import ExoticS4.Paper.Manifold.SatelliteNontriangularLiftSmoothing

/-!
# Smooth angular transitions for relative rim rectangles

The map fixing the angular coordinate and interpolating the heights is a smooth local
diffeomorphism at a point if both heights are smooth near the point, their signed-depth partial
derivatives are positive there, and the smooth angular cutoff takes a value in `[0, 1]` there.
Where the cutoff is locally zero or one, the smoothness and derivative conditions on the
selected height suffice. These local results support the boundary marking of Paper X, §2.2,
lines 652–656 and §2.4, lines 864–883.
-/

open TauCeti Set Filter Topology Manifold
open scoped ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.SignedDepth

private abbrev HeightPlane := ℝ × ℝ
private abbrev HeightModel := 𝓘(ℝ, HeightPlane)

open private inj_of_jac from ExoticS4.Paper.Manifold.SatelliteNontriangularLiftSmoothing

/-- At fixed angle, the depth derivative of the interpolation is the weighted
sum of the original and replacement depth derivatives
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem hasDerivAt_rimHeightBlend_depth {χ : ℝ → ℝ} {old new : HeightPlane → ℝ}
    {x t ko kn : ℝ} (ho : HasDerivAt (fun s ↦ old (x, s)) ko t)
    (hn : HasDerivAt (fun s ↦ new (x, s)) kn t) :
    HasDerivAt (fun s ↦ rimHeightInterpolation χ old new (x, s))
      ((1 - χ x) * ko + χ x * kn) t := by
  exact (ho.const_mul (1 - χ x)).add (hn.const_mul (χ x))

/-- The interpolation is smooth on any region where both height functions are smooth
and the angular cutoff is smooth (Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem contDiffOn_rimHeightBlend {χ : ℝ → ℝ} {old new : HeightPlane → ℝ} {S : Set HeightPlane}
    (hχ : ContDiff ℝ ∞ χ) (ho : ContDiffOn ℝ ∞ old S) (hn : ContDiffOn ℝ ∞ new S) :
    ContDiffOn ℝ ∞ (rimHeightInterpolation χ old new) S :=
  let hc := (hχ.comp contDiff_fst).contDiffOn
  ((contDiffOn_const.sub hc).mul ho).add (hc.mul hn)

/-- A map fixing the angular coordinate is locally a smooth diffeomorphism if its
height is smooth with positive partial derivative in signed depth
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem rimHeightGraph_local {S : Set HeightPlane} (hS : IsOpen S) {q : HeightPlane} (hq : q ∈ S)
    {f : HeightPlane → ℝ} (hf : ContDiffOn ℝ ∞ f S) {k : ℝ}
    (hk : HasDerivAt (fun s ↦ f (q.1, s)) k q.2) (hkpos : 0 < k) :
    IsLocalDiffeomorphAt HeightModel HeightModel ∞ (fun z ↦ (z.1, f z)) q := by
  let G (z : HeightPlane) := (z.1, f z)
  have hc : ContDiffOn ℝ ∞ G S := contDiff_fst.contDiffOn.prodMk hf
  have hd := (hf.contDiffAt (hS.mem_nhds hq)).differentiableAt (by simp)
  have hline : HasDerivAt (fun t : ℝ ↦ (q.1, t)) ((0, 1) : HeightPlane) q.2 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
  have hn := (hd.hasFDerivAt.comp_hasDerivAt q.2 hline).unique hk
  have hG := (hasFDerivAt_fst (𝕜 := ℝ) (p := q)).prodMk hd.hasFDerivAt
  have hj : 0 < jacobian (fderiv ℝ G q) := by
    rw [hG.fderiv]
    change 0 < 1 * (fderiv ℝ f q (0, 1)) - (fderiv ℝ f q (1, 0)) * 0
    simpa only [one_mul, mul_zero, sub_zero, hn] using hkpos
  apply isLocalDiffeomorphAt_of_injective_mfderiv hc.contMDiffOn hS hq
    BoundarylessManifold.isInteriorPoint (by simp) _ rfl
  rw [mfderiv_eq_fderiv]
  exact inj_of_jac hj

/-- For smooth heights and a smooth angular cutoff with value in `[0, 1]` at the
given angle, positivity of both depth partial derivatives gives a smooth local
inverse for the map with fixed angular coordinate and interpolated height
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem rimHeightBlend_local {S : Set HeightPlane} (hS : IsOpen S) {q : HeightPlane} (hq : q ∈ S)
    {χ : ℝ → ℝ} {old new : HeightPlane → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hrange : χ q.1 ∈ Icc 0 1) (ho : ContDiffOn ℝ ∞ old S) (hn : ContDiffOn ℝ ∞ new S)
    {ko kn : ℝ} (hdo : HasDerivAt (fun s ↦ old (q.1, s)) ko q.2)
    (hdn : HasDerivAt (fun s ↦ new (q.1, s)) kn q.2) (hpo : 0 < ko) (hpn : 0 < kn) :
    IsLocalDiffeomorphAt HeightModel HeightModel ∞
      (fun z ↦ (z.1, rimHeightInterpolation χ old new z)) q := by
  apply rimHeightGraph_local hS hq (contDiffOn_rimHeightBlend hχ ho hn)
    (hasDerivAt_rimHeightBlend_depth hdo hdn)
  rcases hrange.1.eq_or_lt with he | hp
  · simpa only [← he, sub_zero, one_mul, zero_mul, add_zero] using hpo
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hrange.2) hpo.le) (mul_pos hp hpn)

/-- Where the cutoff is identically zero near the angle, smoothness and a positive depth
partial derivative of the original height give a smooth local inverse for the map
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem rimHeightBlend_local_of_zero_germ {S : Set HeightPlane} (hS : IsOpen S)
    {q : HeightPlane} (hq : q ∈ S) {χ : ℝ → ℝ} {old new : HeightPlane → ℝ}
    (hχ : ∀ᶠ x in 𝓝 q.1, χ x = 0) (ho : ContDiffOn ℝ ∞ old S) {k : ℝ}
    (hk : HasDerivAt (fun s ↦ old (q.1, s)) k q.2) (hpos : 0 < k) :
    IsLocalDiffeomorphAt HeightModel HeightModel ∞
      (fun z ↦ (z.1, rimHeightInterpolation χ old new z)) q := by
  apply (rimHeightGraph_local hS hq ho hk hpos).congr_of_eventuallyEq
  filter_upwards [continuous_fst.continuousAt.eventually hχ] with z hz
  exact Prod.ext rfl (rimHeightInterpolation_eq_old hz)

/-- Where the cutoff is identically one near the angle, smoothness and a positive depth
partial derivative of the replacement height give a smooth local inverse for the map
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem rimHeightBlend_local_of_one_germ {S : Set HeightPlane} (hS : IsOpen S)
    {q : HeightPlane} (hq : q ∈ S) {χ : ℝ → ℝ} {old new : HeightPlane → ℝ}
    (hχ : ∀ᶠ x in 𝓝 q.1, χ x = 1) (hn : ContDiffOn ℝ ∞ new S) {k : ℝ}
    (hk : HasDerivAt (fun s ↦ new (q.1, s)) k q.2) (hpos : 0 < k) :
    IsLocalDiffeomorphAt HeightModel HeightModel ∞
      (fun z ↦ (z.1, rimHeightInterpolation χ old new z)) q := by
  apply (rimHeightGraph_local hS hq hn hk hpos).congr_of_eventuallyEq
  filter_upwards [continuous_fst.continuousAt.eventually hχ] with z hz
  exact Prod.ext rfl (rimHeightInterpolation_eq_new hz)

end ExoticS4.KnotBar.SignedDepth
