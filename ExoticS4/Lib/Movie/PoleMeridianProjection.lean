/- Projection of the meridional core (F l.590–598, MWW (3.1), l.433–437). -/
module

public import ExoticS4.Lib.Movie.PoleSweepCuts
public import ExoticS4.Lib.Lasagna.Surface
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Reading the meridional strand through the middle of a half-sweep

The fixed projection maps two subarcs onto the same interval at the quarter
turn. A height-dependent shear leaves at most one unordered pair at any
still of either open half-turn. The time-dependent version fixes the
entire spatial chart at each of the three cuts, so it can be used on the
continuation along with the core.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.PolePlacement

open Set
open scoped ContDiff

/-- The shear keeps height and depth and fixes the plane of the three cuts
in the right–left–right meridian model (F l.590–598). -/
def meridianReadingShear (ε : ℝ) (z : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (z.1 + ε * z.2.1 * z.2.2, z.2)

/-- The shear is smooth jointly in the coefficient and space. -/
theorem contDiff_meridianReadingShear :
    ContDiff ℝ ∞ (fun q : ℝ × (ℝ × ℝ × ℝ) => meridianReadingShear q.1 q.2) := by
  unfold meridianReadingShear
  fun_prop

/-- Negating the coefficient gives the inverse on the whole reading chart. -/
theorem meridianReadingShear_cancel (ε : ℝ) (z : ℝ × ℝ × ℝ) :
    meridianReadingShear (-ε) (meridianReadingShear ε z) = z := by
  exact Prod.ext (by dsimp only [meridianReadingShear]; ring) rfl

/-- The shear amplitude times the sine of the sweep angle. -/
def meridianSweepCoefficient (ε t : ℝ) : ℝ :=
  ε * Real.sin (2 * Real.pi * t)

/-- The ambient reading of the entire continued strand in the three spatial
coordinates of `meridianArc` (F l.590–598). The time factor makes the
change of coordinates the identity on the whole still at each cut. -/
def meridianSweepReading (ε : ℝ) : (ℝ × (ℝ × ℝ × ℝ)) ≃ (ℝ × (ℝ × ℝ × ℝ)) where
  toFun z := (z.1, meridianReadingShear (meridianSweepCoefficient ε z.1) z.2)
  invFun z := (z.1, meridianReadingShear (-(meridianSweepCoefficient ε z.1)) z.2)
  left_inv z := Prod.ext rfl (meridianReadingShear_cancel _ _)
  right_inv z := Prod.ext rfl (by
    simpa only [neg_neg] using
      meridianReadingShear_cancel (-(meridianSweepCoefficient ε z.1)) z.2)

/-- The chart change is jointly smooth in sweep time and the spatial coordinates. -/
theorem contDiff_meridianSweepReading (ε : ℝ) : ContDiff ℝ ∞ (meridianSweepReading ε) :=
  contDiff_fst.prodMk (contDiff_meridianReadingShear.comp
    ((show ContDiff ℝ ∞ (fun z : ℝ × (ℝ × ℝ × ℝ) => meridianSweepCoefficient ε z.1)
      from by unfold meridianSweepCoefficient; fun_prop).prodMk contDiff_snd))

private theorem sweepCoefficient_neg (ε t : ℝ) :
    meridianSweepCoefficient (-ε) t = -(meridianSweepCoefficient ε t) :=
  neg_mul _ _

/-- The inverse is the same jointly smooth chart change with opposite coefficient. -/
theorem meridianSweepReading_symm (ε : ℝ) :
    (meridianSweepReading ε).symm = meridianSweepReading (-ε) :=
  Equiv.ext fun z => Prod.ext rfl (congrArg (fun c => meridianReadingShear c z.2)
    (sweepCoefficient_neg ε z.1).symm)

private theorem sweepCoefficient_cuts (ε : ℝ) :
    meridianSweepCoefficient ε 0 = 0 ∧ meridianSweepCoefficient ε (1 / 2) = 0 ∧
      meridianSweepCoefficient ε 1 = 0 := by
  simp [meridianSweepCoefficient, show 2 * Real.pi * (2 : ℝ)⁻¹ = Real.pi by ring,
    Real.sin_two_pi]

/-- Every spatial point, including the continuation, is fixed on each of
the three cuts (F l.590–598). -/
theorem meridianSweepReading_cuts (ε : ℝ) (z : ℝ × ℝ × ℝ) :
    meridianSweepReading ε (0, z) = (0, z) ∧
    meridianSweepReading ε (1 / 2, z) = (1 / 2, z) ∧
    meridianSweepReading ε (1, z) = (1, z) := by
  rcases sweepCoefficient_cuts ε with ⟨h₀, hmid, h₁⟩
  change (0, meridianReadingShear (meridianSweepCoefficient ε 0) z) = (0, z) ∧
    (1 / 2, meridianReadingShear (meridianSweepCoefficient ε (1 / 2)) z) = (1 / 2, z) ∧
    (1, meridianReadingShear (meridianSweepCoefficient ε 1) z) = (1, z)
  simp only [h₀, hmid, h₁, meridianReadingShear, zero_mul, add_zero, Prod.mk.eta, and_self]

/-- Transport of the continued carrier and the complete ordered defining
equation in the new chart (F l.596–598). This holds off the carrier as well,
so two pieces using common continuation data use the same transported data. -/
theorem meridianSweepReading_map (ε : ℝ) (S : SurfaceData (ℝ × (ℝ × ℝ × ℝ)))
    (z : ℝ × (ℝ × ℝ × ℝ)) :
    (meridianSweepReading ε z ∈ (S.map (meridianSweepReading ε)).carrier ↔ z ∈ S.carrier) ∧
      (S.map (meridianSweepReading ε)).f (meridianSweepReading ε z) = S.f z := by
  simp [SurfaceData.map]

/-- F l.590–598 and MWW (3.1). On each of the three cuts the full spatial
coordinate change is the identity on the meridional strand. -/
theorem meridianReadingShear_cuts (ε r u : ℝ) :
    meridianReadingShear ε (meridianArc r u 0) = meridianArc r u 0 ∧
    meridianReadingShear ε (meridianArc r u (1 / 2)) = meridianArc r u (1 / 2) ∧
    meridianReadingShear ε (meridianArc r u 1) = meridianArc r u 1 := by
  obtain ⟨h₀, hmid, h₁⟩ := meridianArc_cuts r u
  simp only [h₁, h₀, hmid, meridianReadingShear, mul_zero, add_zero, and_self]

/-- Planar coordinates of the straight meridional strand after the shear. -/
def meridianProjection (ε r u t : ℝ) : ℝ × ℝ :=
  let q := meridianReadingShear ε (meridianArc r u t)
  (q.1, q.2.1)

/-- The planar coordinates in terms of the inversion denominator
(MWW (3.1), l.433–437). -/
theorem meridianProjection_eq_coords (ε r u t : ℝ) :
    meridianProjection ε r u t =
      (r * (Real.cos (2 * Real.pi * t) +
        ε * (u / (u ^ 2 + r ^ 2)) * Real.sin (2 * Real.pi * t)) / (u ^ 2 + r ^ 2),
        u / (u ^ 2 + r ^ 2)) := by
  unfold meridianProjection meridianReadingShear meridianArc
  exact Prod.ext (by dsimp; ring) rfl

/-- Equality of second coordinates on two meridional core parameters
(MWW (3.1), l.433–437). -/
theorem meridianProjection_snd_eq_iff {r u v : ℝ} (hr : 0 < r) :
    u / (u ^ 2 + r ^ 2) = v / (v ^ 2 + r ^ 2) ↔ u = v ∨ u * v = r ^ 2 := by
  rw [div_eq_div_iff (by positivity) (by positivity), ← sub_eq_zero]
  have h : u * (v ^ 2 + r ^ 2) - v * (u ^ 2 + r ^ 2) =
      (u - v) * (r ^ 2 - u * v) := by ring
  rw [h, mul_eq_zero, sub_eq_zero, sub_eq_zero, eq_comm (a := r ^ 2)]

private theorem meridianDenom_sub_ne {r u v : ℝ} (hr : 0 < r)
    (huv : u ≠ v) (hp : u * v = r ^ 2) :
    (v ^ 2 + r ^ 2) - (u ^ 2 + r ^ 2) ≠ 0 := by
  intro he
  have heq : (u - v) * (u + v) = 0 := by nlinarith
  have hz := (mul_eq_zero.mp heq).resolve_left (sub_ne_zero.mpr huv)
  nlinarith [sq_nonneg u]

/-- For distinct parameters, a double point must be a reciprocal pair.
The extra scalar equation selects its projected height. This is an exact
classification for the model core (F l.590–598, MWW (3.1)). -/
theorem meridianProjection_eq_iff {ε r u v t : ℝ} (hr : 0 < r) (huv : u ≠ v) :
    meridianProjection ε r u t = meridianProjection ε r v t ↔
      u * v = r ^ 2 ∧
        Real.cos (2 * Real.pi * t) +
          ε * (u / (u ^ 2 + r ^ 2)) * Real.sin (2 * Real.pi * t) = 0 := by
  let θ := 2 * Real.pi * t
  let d (x : ℝ) := x ^ 2 + r ^ 2
  have hd (x : ℝ) : d x ≠ 0 := by dsimp [d]; positivity
  have hh : u / d u = v / d v ↔ u * v = r ^ 2 := by
    simpa only [huv, false_or] using (meridianProjection_snd_eq_iff (u := u) (v := v) hr)
  rw [meridianProjection_eq_coords, meridianProjection_eq_coords, Prod.mk.injEq]
  change (r * (Real.cos θ + ε * (u / d u) * Real.sin θ) / d u =
    r * (Real.cos θ + ε * (v / d v) * Real.sin θ) / d v ∧ u / d u = v / d v) ↔ _
  constructor
  · intro h
    have hp := hh.mp h.2
    have hx := h.1
    rw [← h.2] at hx
    have hcross := (div_eq_div_iff (hd u) (hd v)).mp hx
    have hzero : r * (Real.cos θ + ε * (u / d u) * Real.sin θ) * (d v - d u) = 0 := by
      linear_combination hcross
    exact ⟨hp, (mul_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right
      (meridianDenom_sub_ne hr huv hp))).resolve_left hr.ne'⟩
  · rintro ⟨hp, hzero⟩
    have hy := hh.mpr hp
    exact ⟨by rw [← hy, show Real.cos θ + ε * (u / d u) * Real.sin θ = 0 from hzero,
      mul_zero, zero_div, zero_div], hy⟩

/-- Distinct parameters at a projected double point have distinct depth,
in both the fixed and the sheared reading (MWW (3.1), l.433–437). -/
theorem meridianProjection_double_depth_ne {ε r u v t : ℝ} (hr : 0 < r) (huv : u ≠ v)
    (h : meridianProjection ε r u t = meridianProjection ε r v t) :
    (meridianArc r u t).2.2 ≠ (meridianArc r v t).2.2 := by
  obtain ⟨hp, hz⟩ := (meridianProjection_eq_iff hr huv).mp h
  have hsin : Real.sin (2 * Real.pi * t) ≠ 0 := by
    intro hs
    have hc : Real.cos (2 * Real.pi * t) = 0 := by simpa only [hs, mul_zero, add_zero] using hz
    have hunit := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
    simp [hs, hc] at hunit
  intro he
  change r * Real.sin (2 * Real.pi * t) / (u ^ 2 + r ^ 2) =
    r * Real.sin (2 * Real.pi * t) / (v ^ 2 + r ^ 2) at he
  have hcross := (div_eq_div_iff (by positivity) (by positivity)).mp he
  apply meridianDenom_sub_ne hr huv hp
  apply (mul_eq_zero.mp (_ : r * Real.sin (2 * Real.pi * t) *
    ((v ^ 2 + r ^ 2) - (u ^ 2 + r ^ 2)) = 0)).resolve_left (mul_ne_zero hr.ne' hsin)
  linear_combination hcross

/-- Tangent of the projected meridional strand at a fixed height
(MWW (3.1), l.433–437). -/
theorem hasDerivAt_meridianProjection {ε r u t : ℝ} (hr : 0 < r) :
    let d := u ^ 2 + r ^ 2
    let dh := (r ^ 2 - u ^ 2) / d ^ 2
    let c := Real.cos (2 * Real.pi * t) + ε * (u / d) * Real.sin (2 * Real.pi * t)
    HasDerivAt (fun x => meridianProjection ε r x t)
      ((r * (ε * dh * Real.sin (2 * Real.pi * t)) * d - r * c * (2 * u)) / d ^ 2, dh)
      u := by
  let D (x : ℝ) := x ^ 2 + r ^ 2
  let dh := (r ^ 2 - u ^ 2) / D u ^ 2
  have hD : HasDerivAt D (2 * u) u := by
    simpa [D] using (hasDerivAt_pow 2 u).add_const (r ^ 2)
  have hDu : D u ≠ 0 := by unfold D; positivity
  have hh : HasDerivAt (fun x => x / D x) dh u := by
    convert (hasDerivAt_id u).div hD hDu using 1
    · rfl
    · unfold dh D
      simp only [id_eq]
      ring
  have hf := (((hh.const_mul ε).mul_const (Real.sin (2 * Real.pi * t))).const_add
    (Real.cos (2 * Real.pi * t))).const_mul r
  simpa only [meridianProjection_eq_coords, Pi.div_apply, D, dh] using (hf.div hD hDu).prodMk hh

/-- The tangent simplifies when the first planar coordinate is zero
(MWW (3.1), l.433–437). -/
theorem hasDerivAt_meridianProjection_at_zero {ε r u t : ℝ} (hr : 0 < r)
    (hz : Real.cos (2 * Real.pi * t) +
      ε * (u / (u ^ 2 + r ^ 2)) * Real.sin (2 * Real.pi * t) = 0) :
    let d := u ^ 2 + r ^ 2
    let dh := (r ^ 2 - u ^ 2) / d ^ 2
    HasDerivAt (fun x => meridianProjection ε r x t)
      (r * (ε * dh * Real.sin (2 * Real.pi * t)) / d, dh) u := by
  dsimp only
  have hcancel (a : ℝ) : a * (u ^ 2 + r ^ 2) / (u ^ 2 + r ^ 2) ^ 2 =
      a / (u ^ 2 + r ^ 2) := by field_simp
  simpa only [hz, mul_zero, zero_mul, sub_zero, hcancel] using
    (hasDerivAt_meridianProjection (ε := ε) (u := u) (t := t) hr)

/-- Every distinct pair in a still with nonzero shear coefficient gives
transverse projected tangents (MWW (3.1), l.433–437). -/
theorem meridianProjection_double_transverse {ε r u v t : ℝ} (hr : 0 < r)
    (hε : ε * Real.sin (2 * Real.pi * t) ≠ 0) (huv : u ≠ v)
    (h : meridianProjection ε r u t = meridianProjection ε r v t) :
    let U := deriv (fun x => meridianProjection ε r x t) u
    let V := deriv (fun x => meridianProjection ε r x t) v
    U.1 * V.2 - V.1 * U.2 ≠ 0 := by
  obtain ⟨hp, hu⟩ := (meridianProjection_eq_iff hr huv).mp h
  have hv := ((meridianProjection_eq_iff hr huv.symm).mp h.symm).2
  have hSq (x y : ℝ) (hxy : x ≠ y) (hprod : x * y = r ^ 2) : r ^ 2 - x ^ 2 ≠ 0 := by
    rw [← hprod, pow_two, ← mul_sub]
    exact mul_ne_zero (left_ne_zero_of_mul (hprod ▸ pow_ne_zero 2 hr.ne'))
      (sub_ne_zero.mpr hxy.symm)
  dsimp only
  rw [(hasDerivAt_meridianProjection_at_zero hr hu).deriv,
    (hasDerivAt_meridianProjection_at_zero hr hv).deriv]
  dsimp only
  intro hdet
  have hU : u ^ 2 + r ^ 2 ≠ 0 := by positivity
  have hV : v ^ 2 + r ^ 2 ≠ 0 := by positivity
  field_simp [hU, hV] at hdet
  have hzero : r * (ε * Real.sin (2 * Real.pi * t)) * (r ^ 2 - u ^ 2) *
      (r ^ 2 - v ^ 2) * ((v ^ 2 + r ^ 2) - (u ^ 2 + r ^ 2)) = 0 := by
    linear_combination hdet
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hr.ne' hε)
    (hSq u v huv hp)) (hSq v u huv.symm (by simpa only [mul_comm v u] using hp)))
    (meridianDenom_sub_ne hr huv hp)) hzero

/-- At the front quarter turn the unperturbed reading has a whole open
interval of doubled points in every straight core of half-length a > r.
This prevents reading a finite R10 word in the unperturbed projection
(F l.590–598, MWW (3.1), l.433–437). -/
theorem meridianProjection_doubled_core {r a u : ℝ} (hr : 0 < r) (hu : u ∈ Ioo r a) :
    ∃ v, v ∈ Ioo 0 r ∧
      meridianProjection 0 r u (1 / 4) = meridianProjection 0 r v (1 / 4) := by
  let v := r ^ 2 / u
  have hU : 0 < u := hr.trans hu.1
  have hV : v < r := (div_lt_iff₀ hU).mpr (by nlinarith [mul_pos hr (sub_pos.mpr hu.1)])
  refine ⟨v, ⟨div_pos (sq_pos_of_pos hr) hU, hV⟩, ?_⟩
  have hAngle : 2 * Real.pi * (1 / 4) = Real.pi / 2 := by ring
  apply (meridianProjection_eq_iff hr ((hV.trans hu.1).ne')).mpr
  exact ⟨by dsimp [v]; field_simp,
    by simpa only [hAngle, zero_mul, add_zero] using Real.cos_pi_div_two⟩

/-- The parameters above `r` give distinct projected points. Together
with `meridianProjection_doubled_core` this distinguishes the entire
interval of double points from a single multiple point (MWW l.433–437). -/
theorem meridianProjection_injOn_outer {r : ℝ} (hr : 0 < r) (ε t : ℝ) :
    InjOn (fun u => meridianProjection ε r u t) (Ioi r) := by
  intro u hu v hv h
  by_contra huv
  have hp := ((meridianProjection_eq_iff hr huv).mp h).1
  exact (mul_lt_mul_of_pos_right hu hr).trans
    (mul_lt_mul_of_pos_left hv (hr.trans hu)) |>.ne (by simpa only [← pow_two] using hp.symm)

/-- With the shear turned on at a non-cut time, there is at most one double
point in a still of the entire straight model. Two coincident pairs have
the same projected height, hence the same two reciprocal parameters. -/
theorem meridianProjection_unique_double {ε r t u v w z : ℝ} (hr : 0 < r)
    (hε : ε * Real.sin (2 * Real.pi * t) ≠ 0) (huv : u ≠ v) (hwz : w ≠ z)
    (h₁ : meridianProjection ε r u t = meridianProjection ε r v t)
    (h₂ : meridianProjection ε r w t = meridianProjection ε r z t) :
    (u = w ∧ v = z) ∨ (u = z ∧ v = w) := by
  obtain ⟨hp, hP⟩ := (meridianProjection_eq_iff hr huv).mp h₁
  obtain ⟨hq, hQ⟩ := (meridianProjection_eq_iff hr hwz).mp h₂
  have hzero : ε * Real.sin (2 * Real.pi * t) *
      (u / (u ^ 2 + r ^ 2) - w / (w ^ 2 + r ^ 2)) = 0 := by
    linear_combination hP - hQ
  have hHeight : u / (u ^ 2 + r ^ 2) = w / (w ^ 2 + r ^ 2) :=
    sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hε)
  have hu : u ≠ 0 := by
    intro h
    exact (pow_ne_zero 2 hr.ne') (by simpa [h] using hp.symm)
  have hw : w ≠ 0 := by
    intro h
    exact (pow_ne_zero 2 hr.ne') (by simpa [h] using hq.symm)
  rcases (meridianProjection_snd_eq_iff hr).mp hHeight with heq | heq
  · left
    exact ⟨heq, mul_left_cancel₀ hw (by simpa only [heq, hq] using hp)⟩
  · right
    exact ⟨mul_right_cancel₀ hw (by rw [heq, mul_comm z w, hq]),
      mul_left_cancel₀ hu (hp.trans heq.symm)⟩

/-- At a chosen end of a finite straight core, with `r < |u|`, the
reciprocal strand lies strictly inside that core. It crosses the join
in each open half-turn. The join can
therefore participate in the movie even after removing the simultaneous
double interval (F l.590–598, MWW (3.1), l.433–437). -/
theorem meridianSweepReading_join {r u : ℝ} (hr : 0 < r) (hu : r < |u|) (ε : ℝ) :
    ∃ v : ℝ, |v| < r ∧
      (∃ t ∈ Ioo 0 (1 / 2), meridianProjection (meridianSweepCoefficient ε t) r u t =
        meridianProjection (meridianSweepCoefficient ε t) r v t) ∧
      (∃ t ∈ Ioo (1 / 2) 1, meridianProjection (meridianSweepCoefficient ε t) r u t =
        meridianProjection (meridianSweepCoefficient ε t) r v t) := by
  let v := r ^ 2 / u
  have huAbs : 0 < |u| := hr.trans hu
  have hu₀ : u ≠ 0 := abs_pos.mp huAbs
  have hv : |v| < r := by
    rw [show |v| = r ^ 2 / |u| from (abs_div _ _).trans
      (congrArg (· / |u|) (abs_of_nonneg (sq_nonneg r))), div_lt_iff₀ huAbs, pow_two]
    exact mul_lt_mul_of_pos_left hu hr
  have huv : u ≠ v := fun h => (hv.trans hu).ne (congrArg abs h.symm)
  have hp : u * v = r ^ 2 := by dsimp [v]; field_simp
  let f (t : ℝ) := Real.cos (2 * Real.pi * t) +
    meridianSweepCoefficient ε t * (u / (u ^ 2 + r ^ 2)) * Real.sin (2 * Real.pi * t)
  have hf : Continuous f := by unfold f meridianSweepCoefficient; fun_prop
  obtain ⟨h₀, hmid, h₁⟩ := sweepCoefficient_cuts ε
  have hf₀ : f 0 = 1 := by simp [f, h₀]
  have hfm : f (1 / 2) = -1 := by
    simp only [f, hmid, zero_mul, add_zero,
      show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.cos_pi]
  have hf₁ : f 1 = 1 := by simp [f, h₁, Real.cos_two_pi]
  have hfront : (0 : ℝ) ∈ Ioo (f (1 / 2)) (f 0) := by rw [hfm, hf₀]; norm_num
  have hback : (0 : ℝ) ∈ Ioo (f (1 / 2)) (f 1) := by rw [hfm, hf₁]; norm_num
  obtain ⟨tf, htf, hzf⟩ := intermediate_value_Ioo' (by norm_num) hf.continuousOn hfront
  obtain ⟨tb, htb, hzb⟩ := intermediate_value_Ioo (by norm_num) hf.continuousOn hback
  exact ⟨v, hv, ⟨tf, htf, (meridianProjection_eq_iff hr huv).mpr ⟨hp, hzf⟩⟩,
    ⟨tb, htb, (meridianProjection_eq_iff hr huv).mpr ⟨hp, hzb⟩⟩⟩

end ExoticS4.Movie.PolePlacement
