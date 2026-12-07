import ExoticS4.Paper.Manifold.MarkedAnnulusAttachment
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # The band co-core in the compact satellite bar

X 857–867, 1445–1450. In the planar pants the horizontal arc between the
two inner cuffs is dual to the band added to the outer annulus. Cross the
arc with the height interval to obtain the rectangular co-core. Moving the
arc in the imaginary direction thickens it, with both ends on the strand
annuli at every normal parameter.
-/

open Set Topology
open scoped unitInterval ContDiff

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite

namespace BandDisk

/-- Real coordinate of the facing point on the first inner cuff at ordinate `y`. -/
def lip (y : ℝ) : ℝ := √(1 / 16 - y ^ 2)

/-- The horizontal segment between the facing inner cuffs, X 1445–1447. -/
def arc (u y : ℝ) : ℂ := ⟨lip y + u * (1 - 2 * lip y), y⟩

private theorem lip_sq {y : ℝ} (hy : |y| ≤ 1 / 8) : lip y ^ 2 = 1 / 16 - y ^ 2 :=
  Real.sq_sqrt (by
    nlinarith [mul_nonneg (sub_nonneg.mpr (abs_le.mp hy).2) (sub_nonneg.mpr (abs_le.mp hy).1)])

private theorem lip_le (y : ℝ) : lip y ≤ 1 / 4 :=
  (Real.sqrt_le_sqrt (sub_le_self (1 / 16) (sq_nonneg y))).trans (by norm_num)

private theorem re_bounds (u : I) (y : ℝ) :
    lip y ≤ (arc u y).re ∧ (arc u y).re ≤ 1 - lip y :=
  have h : 0 ≤ 1 - 2 * lip y := by linarith [lip_le y]
  ⟨le_add_of_nonneg_right (mul_nonneg u.property.1 h),
    by change lip y + u.val * (1 - 2 * lip y) ≤ 1 - lip y
       linarith [mul_le_mul_of_nonneg_right u.property.2 h]⟩

private theorem norm_sq (u y : ℝ) : ‖arc u y‖ ^ 2 = (arc u y).re ^ 2 + y ^ 2 := by
  simpa [arc] using (sub_eq_iff_eq_add.mp (Complex.sq_norm_sub_sq_re (arc u y))).trans
    (add_comm _ _)

private theorem sub_norm_sq (u y : ℝ) : ‖arc u y - 1‖ ^ 2 = ((arc u y).re - 1) ^ 2 + y ^ 2 := by
  simpa [arc] using (sub_eq_iff_eq_add.mp (Complex.sq_norm_sub_sq_re (arc u y - 1))).trans
    (add_comm _ _)

private theorem arc_bounds (u : I) {y : ℝ} (hy : |y| ≤ 1 / 8) :
    (1 / 4 : ℝ) ≤ ‖arc u y‖ ∧ 1 / 4 ≤ ‖arc u y - 1‖ ∧ ‖arc u y‖ < 2 :=
  let z := arc u y
  have hw : 0 ≤ lip y := Real.sqrt_nonneg _
  have h := re_bounds u y
  have h₀ : lip y ^ 2 ≤ z.re ^ 2 := pow_le_pow_left₀ hw h.1 2
  have h₁ : lip y ^ 2 ≤ (1 - z.re) ^ 2 :=
    pow_le_pow_left₀ hw (by linarith only [h.2]) 2
  have h₂ : z.re ^ 2 ≤ 1 ^ 2 :=
    pow_le_pow_left₀ (hw.trans h.1) (by linarith only [h.2, hw]) 2
  ⟨by nlinarith only [lip_sq hy, norm_sq u y, norm_nonneg z, h₀],
   by nlinarith only [lip_sq hy, sub_norm_sq u y, norm_nonneg (z - 1), h₁],
   by nlinarith only [lip_sq hy, sq_nonneg (lip y), norm_sq u y, h₂]⟩


/-- The inverse planar coordinates recover the arc parameter and its signed normal.
The remaining bar coordinate is the unchanged product height (X 1445–1450). -/
def coordinates (z : ℂ) : ℝ × ℝ := ((z.re - lip z.im) / (1 - 2 * lip z.im), z.im)

private theorem gap_ne (y : ℝ) : 1 - 2 * lip y ≠ 0 := by linarith [lip_le y]

theorem coordinates_arc (u y : ℝ) : coordinates (arc u y) = (u, y) := by
  simp [coordinates, arc, gap_ne]

theorem arc_coordinates (z : ℂ) : arc (coordinates z).1 (coordinates z).2 = z := by
  exact Complex.ext (by simp [coordinates, arc, gap_ne]) rfl

private theorem lip_smooth : ContDiffOn ℝ ∞ lip {y | 0 < 1 / 16 - y ^ 2} :=
  (contDiffOn_const.sub (contDiffOn_id.pow 2)).sqrt (fun _ h ↦ ne_of_gt h)

/-- The band chart and its inverse are smooth in Euclidean product coordinates on
an open strip containing the whole normal thickening. -/
theorem chart_smooth :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ ↦ arc q.1 q.2) {q | 0 < 1 / 16 - q.2 ^ 2} ∧
      ContDiffOn ℝ ∞ coordinates {z | 0 < 1 / 16 - z.im ^ 2} :=
  have hs : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ ↦ lip q.2) {q | 0 < 1 / 16 - q.2 ^ 2} :=
    lip_smooth.comp contDiff_snd.contDiffOn (fun _ h ↦ h)
  have hi : ContDiffOn ℝ ∞ (fun z : ℂ ↦ lip z.im) {z | 0 < 1 / 16 - z.im ^ 2} :=
    lip_smooth.comp Complex.imCLM.contDiff.contDiffOn (fun _ h ↦ h)
  have cast_smooth : ContDiff ℝ ∞ ((↑) : ℝ → ℂ) := Complex.ofRealCLM.contDiff
  ⟨by simp only [arc, Complex.mk_eq_add_mul_I]
      fun_prop (disch := assumption),
   ((Complex.reCLM.contDiff.contDiffOn.sub hi).div
     (contDiffOn_const.sub (contDiffOn_const.mul hi)) (fun z _ ↦ gap_ne z.im)).prodMk
     Complex.imCLM.contDiff.contDiffOn⟩

/-- Width coordinate of the closed co-core thickening. -/
abbrev Normal := ↥(Icc (-(1 / 8) : ℝ) (1 / 8))

private theorem normal_bound (y : Normal) : |y.val| ≤ 1 / 8 := abs_le.mpr y.property

/-- The compact cube lies in the actual planar pants product (X 861, 1445–1447).
The coordinates are arc parameter, product height, and signed normal. -/
def pantsBlock : C(I × I × Normal, Pants × I) where
  toFun q :=
    let h := arc_bounds q.1 (normal_bound q.2.2)
    (⟨arc q.1 q.2.2, h.1, h.2.1, h.2.2.le⟩, q.2.1)
  continuous_toFun := Continuous.prodMk (continuous_induced_rng.mpr
    (show Continuous (fun q : I × I × Normal ↦ arc q.1 q.2.2) from by
      simp only [arc, lip, Complex.mk_eq_add_mul_I]
      fun_prop)) (continuous_fst.comp continuous_snd)

private theorem arc_injective {u v y t : ℝ} (h : arc u y = arc v t) : u = v ∧ y = t :=
  have he : y = t := congrArg Complex.im h
  have hr : lip y + u * (1 - 2 * lip y) = lip y + v * (1 - 2 * lip y) :=
    congrArg Complex.re (h.trans (congrArg (arc v) he.symm))
  ⟨mul_right_cancel₀ (by linarith [lip_le y] : 1 - 2 * lip y ≠ 0) (add_left_cancel hr), he⟩

variable (p : ℕ) (hp : Odd p)

/-- Thickened additional band disk in the compact satellite pushout, X 1445–1450. -/
def thickening : C(I × I × Normal, Bar p hp) := (fromPants p hp).hom.comp pantsBlock

theorem thickening_closed : IsClosedEmbedding (thickening p hp) :=
  (thickening p hp).continuous.isClosedEmbedding fun _a _b h ↦
    have e := (fromPants_closed p hp).injective h
    have he := arc_injective (congrArg (fun q : Pants × I ↦ (q.1 : ℂ)) e)
    Prod.ext (Subtype.ext he.1) (Prod.ext (congrArg Prod.snd e) (Subtype.ext he.2))

/-- The rectangular co-core disk of the extra boundary handle in (2.6), before
rounding the edges at the top and bottom pants (X 1445–1450). -/
def coCore : C(I × I, Bar p hp) :=
  (thickening p hp).comp
    ⟨fun q ↦ (q.1, q.2, ⟨0, by constructor <;> norm_num⟩),
      continuous_fst.prodMk (continuous_snd.prodMk continuous_const)⟩

/-- The disk itself embeds in the compact satellite bar. -/
theorem coCore_closed : IsClosedEmbedding (coCore p hp) :=
  (coCore p hp).continuous.isClosedEmbedding fun _ _ h ↦
    congrArg (fun q : I × I × Normal ↦ (q.1, q.2.1)) ((thickening_closed p hp).injective h)

/-- The block misses the entire exterior constituent, including its attaching
annulus. Thus its local coordinate checks survive the quotient (X 861–867). -/
theorem thickening_disjoint_exterior :
    Disjoint (range (thickening p hp)) (range (fromExterior p hp)) :=
  Set.disjoint_range_iff.mpr fun a b h ↦
    let ⟨q, he, _⟩ := (bar_identify_iff p hp _ b).mp h
    have hrad := congrArg (fun x : Pants × I ↦ ‖(x.1 : ℂ)‖) he
    have hr : (2 : ℝ) = ‖arc a.1 a.2.2‖ := by
      simpa [pantsAnnulus, outerCuff, pantsBlock] using hrad
    (arc_bounds a.1 (normal_bound a.2.2)).2.2.ne hr.symm

/-- At the two moving ends the block lies exactly on the two radius-quarter
strand annuli, including at the co-core's central normal slice. -/
theorem arc_ends (y : Normal) : ‖arc 0 y‖ = 1 / 4 ∧ ‖arc 1 y - 1‖ = 1 / 4 :=
  have hw := lip_sq (normal_bound y)
  have h₀ := norm_sq 0 y
  have h₁ := sub_norm_sq 1 y
  have e₀ : (arc 0 y).re = lip y := by simp [arc]
  have e₁ : (arc 1 y).re = 1 - lip y := by simp [arc]; ring
  ⟨by nlinarith only [norm_nonneg (arc 0 y), e₀ ▸ h₀, hw],
   by nlinarith only [norm_nonneg (arc 1 y - 1), e₁ ▸ h₁, hw]⟩

/-- In every normal slice, only the two endpoints lie on the two inner cuff walls. -/
theorem arc_inner_walls (u : I) (y : Normal) :
    (‖arc u y‖ = 1 / 4 ↔ u = 0) ∧ (‖arc u y - 1‖ = 1 / 4 ↔ u = 1) := by
  have hlip : 0 ≤ lip y := Real.sqrt_nonneg _
  have hb := re_bounds u y
  have hs := lip_sq (normal_bound y)
  have hgap := gap_ne y
  constructor
  · refine ⟨fun h ↦ ?_, fun h ↦ h ▸ (arc_ends y).1⟩
    have hr : (arc u y).re = lip y := by
      nlinarith only [h ▸ norm_sq u y, hs, hlip, hb.1]
    change lip y + u.val * (1 - 2 * lip y) = lip y at hr
    exact Subtype.ext ((mul_eq_zero.mp (add_eq_left.mp hr)).resolve_right hgap)
  · refine ⟨fun h ↦ ?_, fun h ↦ h ▸ (arc_ends y).2⟩
    have hr : (arc u y).re = 1 - lip y := by
      nlinarith only [h ▸ sub_norm_sq u y, hs, hlip, hb.2]
    change lip y + u.val * (1 - 2 * lip y) = 1 - lip y at hr
    apply Subtype.ext
    apply mul_right_cancel₀ hgap
    change u.val * (1 - 2 * lip y) = 1 * (1 - 2 * lip y)
    linarith

/-- The middle of the thickening runs along the real segment from `1/4` to
`3/4`, X 1445–1447. -/
theorem arc_zero (u : ℝ) : arc u 0 = ((1 / 4 + u / 2 : ℝ) : ℂ) :=
  Complex.ext (by norm_num [arc, lip]; ring) rfl

/-- The meridian around the zero strand meets the central disk at exactly its
left endpoint. The arc direction there is real and the circle tangent imaginary
(X 861–868, 1445–1450). -/
theorem arc_meets_zero_meridian (u : I) (θ : Circle) :
    arc u 0 = (θ : ℂ) / 4 ↔ u = 0 ∧ θ = 1 :=
  ⟨fun h ↦
    have hn := congrArg norm ((arc_zero u).symm.trans h)
    have hpos : 0 ≤ 1 / 4 + u.val / 2 := by linarith [u.property.1]
    have hl : ‖((1 / 4 + u.val / 2 : ℝ) : ℂ)‖ = 1 / 4 + u.val / 2 :=
      (Complex.norm_real _).trans (Real.norm_of_nonneg hpos)
    have hr : ‖(θ : ℂ) / 4‖ = 1 / 4 := by norm_num
    have hu : u.val = 0 := by linarith only [hl.symm.trans (hn.trans hr)]
    have hz : (θ : ℂ) / 4 = 1 / 4 := by simp [← h, arc_zero, hu]
    ⟨Subtype.ext hu, Subtype.ext (by change (θ : ℂ) = 1; linear_combination 4 * hz)⟩,
   fun ⟨hu, ht⟩ ↦ by simp [hu, ht, arc_zero]⟩

end BandDisk
end ExoticS4.KnotBar.Satellite.MarkedSatellite
