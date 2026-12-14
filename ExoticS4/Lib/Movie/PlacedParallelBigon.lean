/- A fixed-collar parallel Reidemeister II band (F l.1272–1283). -/
module

public import ExoticS4.Lib.Movie.PlacedAntiparallelBigon
import TauCeti.Geometry.Manifold.SmoothEmbedding.LeftInverse

/-! # A parallel Reidemeister II band with stationary exterior -/

@[expose] public noncomputable section

namespace ExoticS4.Movie.SmoothSphericalCrossings.ParallelBigon

open Set
open scoped ContDiff Manifold

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "I" => Icc (-1 / 16 : ℝ) (1 / 16)

/-- The perturbation is supported on the left arc of each parameter
circle, away from the two stationary returns (F l.1272–1279). -/
def cutoff (v w : ℝ) : ℝ := AntiparallelBigon.cutoff v * Real.smoothTransition (-w)

/-- Put the two circles on opposite sides of the fold near their active
arcs, and leave the returns on their original sides (F l.1272–1279). -/
def horizontal (t v w : ℝ) : ℝ :=
  cutoff v w * (v ^ 2 - t) + (1 - cutoff v w) * (2 + w)

private theorem cutoff_mem (v w : ℝ) : cutoff v w ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
      (Real.smoothTransition.nonneg _) zero_le_one).trans_eq (one_mul 1)⟩

theorem horizontal_return (t v w : ℝ) (hw : 0 ≤ w) :
    horizontal t v w = 2 + w := by
  simp [horizontal, cutoff, Real.smoothTransition.zero_of_nonpos (neg_nonpos.mpr hw)]

theorem horizontal_collar (t v w : ℝ) (hv : 1 / 2 ≤ v ^ 2) :
    horizontal t v w = 2 + w := by
  simp [horizontal, cutoff, AntiparallelBigon.cutoff,
    Real.smoothTransition.zero_of_nonpos (by linarith : 2 - 4 * v ^ 2 ≤ 0)]

theorem horizontal_active (t : ℝ) {v w : ℝ} (hv : v ^ 2 ≤ 1 / 4) (hw : w ≤ -1) :
    horizontal t v w = v ^ 2 - t := by
  simp [horizontal, cutoff, AntiparallelBigon.cutoff,
    Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 - 4 * v ^ 2),
    Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ -w)]

/-- Perturbing neither return introduces a self-crossing within either
component (F l.1272–1279). -/
theorem horizontal_lt_return {t v w : ℝ} (ht : t ∈ I) (hw : w < 0) :
    horizontal t v w < horizontal t v (-w) := by
  rw [horizontal_return t v (-w) (neg_nonneg.mpr hw.le)]
  rcases le_or_gt (1 / 2) (v ^ 2) with hv | hv
  · rw [horizontal_collar _ _ _ hv]
    linarith
  · have hc := cutoff_mem v w
    have hs := mul_nonneg hc.1 (show 0 ≤ 1 - (v ^ 2 - t) by linarith [ht.1])
    have hq := mul_nonneg (sub_nonneg.mpr hc.2) (show 0 ≤ -w by linarith)
    have hb := mul_nonneg hc.1 (show 0 ≤ (2 : ℝ) - 1 by norm_num)
    unfold horizontal
    linarith

private theorem horizontal_bounds {t v w : ℝ} (ht : |t| ≤ 1) (hc : v ^ 2 + w ^ 2 = 4) :
    horizontal t v w ∈ Icc (-1 : ℝ) 5 := by
  have hw : -2 ≤ w ∧ w ≤ 2 := ⟨by nlinarith [sq_nonneg v], by nlinarith [sq_nonneg v]⟩
  have ht' := abs_le.mp ht
  have hm := cutoff_mem v w
  have ha := mul_nonneg hm.1 (show 0 ≤ v ^ 2 - t + 1 by linarith [sq_nonneg v])
  have hb := mul_nonneg (sub_nonneg.mpr hm.2) (show 0 ≤ 2 + w + 1 by linarith [hw.1])
  have hd := mul_nonneg hm.1 (show 0 ≤ 5 - (v ^ 2 - t) by linarith [sq_nonneg w])
  have he := mul_nonneg (sub_nonneg.mpr hm.2) (show 0 ≤ 5 - (2 + w) by linarith [hw.2])
  exact ⟨by unfold horizontal; linarith, by unfold horizontal; linarith⟩

private theorem horizontal_zero_iff {t v w : ℝ} (ht : t ∈ I)
    (hc : v ^ 2 + w ^ 2 = 4) :
    horizontal t v w = 0 ↔ w < 0 ∧ v ^ 2 = t := by
  rcases le_or_gt 0 w with h | h
  · rw [horizontal_return _ _ _ h]
    exact ⟨fun he => (show False by linarith).elim, fun he => (h.not_gt he.1).elim⟩
  · rcases le_or_gt (v ^ 2) (1 / 4) with hv | hv
    · have hw : w ≤ -1 := by
        by_contra! hn
        have hp := mul_nonneg (show 0 ≤ w + 1 by linarith) (show 0 ≤ 1 - w by linarith)
        nlinarith
      rw [horizontal_active _ hv hw, sub_eq_zero, and_iff_right h]
    · have hm := cutoff_mem v w
      have ha : 0 < v ^ 2 - t := by linarith [ht.2]
      have hb : 0 < 2 + w := by
        have hw : -2 ≤ w := by nlinarith [sq_nonneg v]
        refine lt_of_le_of_ne (by linarith) (fun he => ?_)
        have h' : w = -2 := by linarith
        rw [h'] at hc
        nlinarith
      have hp : 0 < horizontal t v w := by
        unfold horizontal
        rcases hm.1.eq_or_lt with he | he
        · rw [← he]; simpa using hb
        · exact add_pos_of_pos_of_nonneg (mul_pos he ha)
            (mul_nonneg (sub_nonneg.mpr hm.2) hb.le)
      exact ⟨fun he => (hp.ne' he).elim, fun he => (ha.ne' (sub_eq_zero.mpr he.2)).elim⟩

/-- In the two depth slabs the active branches are oriented with the
same increasing row coordinate. The upper branch is horizontally
reflected (F l.1272–1279). -/
def graph (b : ℝ) (upper : Bool) (z : ℝ × (ℝ × ℝ)) : SlabSpace E3 :=
  (z.1, WithLp.toLp 2 ![b + 100 + (if upper then -1 else 1) * horizontal z.1 z.2.1 z.2.2,
    z.2.1, (if upper then 10 else -10) + z.2.2])

/-- Preserve the full ordered normal equation from the parameter
circle in each depth slab (F l.1272–1279). -/
def normal (b : ℝ) (upper : Bool) (z : SlabSpace E3) : ℝ × ℝ :=
  let w := z.2 2 - (if upper then 10 else -10)
  ((if upper then -1 else 1) * (z.2 0 - (b + 100)) - horizontal z.1 (z.2 1) w,
    4 - (z.2 1) ^ 2 - w ^ 2)

theorem normal_collar (b t r : ℝ) (upper : Bool) (z : E3) (hz : 1 / 2 ≤ (z 1) ^ 2) :
    normal b upper (t, z) = normal b upper (r, z) := by
  simp only [normal, horizontal_collar _ _ _ hz]

/-- The two moving circles have disjoint carriers at every height
because their entire depth slabs are disjoint (F l.1272–1279). -/
theorem depth_ordered (b t v v' w w' : ℝ)
    (hc : v ^ 2 + w ^ 2 = 4) (hc' : v' ^ 2 + w' ^ 2 = 4) :
    (graph b false (t, v, w)).2 2 < (graph b true (t, v', w')).2 2 := by
  change -10 + w < 10 + w'
  have h : w ≤ 2 := by nlinarith [sq_nonneg v]
  have h' : -2 ≤ w' := by nlinarith [sq_nonneg v']
  linarith

/-- A projected intersection on a single circle requires equality of
the original circle parameters (F l.1272–1279). -/
theorem projected_injective (b : ℝ) (upper : Bool) {t : ℝ} (ht : t ∈ I) :
    InjOn (fun q : ℝ × ℝ => plane (graph b upper (t, q)).2)
      {q | q.1 ^ 2 + q.2 ^ 2 = 4} := by
  rintro ⟨v, w⟩ hw ⟨v', w'⟩ hw' he
  have hv : v = v' := congrArg (fun q : ℝ × ℝ => q.2) he
  subst v'
  change v ^ 2 + w ^ 2 = 4 at hw
  change v ^ 2 + w' ^ 2 = 4 at hw'
  have hh : horizontal t v w = horizontal t v w' := by
    have hx := congrArg Prod.fst he
    cases upper <;> simp [graph, plane] at hx ⊢ <;> linarith
  have hd : w = w' ∨ w = -w' := sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith [hw, hw'])
  rcases hd with e | e
  · exact Prod.ext rfl e
  · have he' : w' = -w := by linarith
    subst w'
    rcases lt_trichotomy w 0 with h | h | h
    · exact ((horizontal_lt_return ht h).ne hh).elim
    · simp [h]
    · exact ((horizontal_lt_return ht (neg_neg_of_pos h)).ne (by simpa using hh.symm)).elim

/-- A projected meeting of the two different circles is exactly one
of the two depths over the quadratic fold, with no other intersection
from the returns (F l.596–601, 1272–1279). -/
theorem double_point_iff {b t v v' w w' : ℝ} (ht : t ∈ I)
    (hc : v ^ 2 + w ^ 2 = 4) (hc' : v' ^ 2 + w' ^ 2 = 4) :
    plane (graph b true (t, v, w)).2 = plane (graph b false (t, v', w')).2 ↔
      v' = v ∧ w' = w ∧ w < 0 ∧ v ^ 2 = t := by
  constructor
  · intro he
    have hv : v = v' := congrArg (fun q : ℝ × ℝ => q.2) he
    subst v'
    have hx := congrArg Prod.fst he
    change b + 100 + (-1) * horizontal t v w = b + 100 + 1 * horizontal t v w' at hx
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith : w' ^ 2 = w ^ 2) with rfl | he'
    · exact ⟨rfl, rfl, (horizontal_zero_iff ht hc).mp (by linarith)⟩
    · subst w'
      have ht' : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rcases le_or_gt 0 w with h | h
      · rw [horizontal_return _ _ _ h] at hx
        linarith [(horizontal_bounds ht' hc').1]
      · rw [horizontal_return _ _ _ (by linarith : 0 ≤ -w)] at hx
        linarith [(horizontal_bounds ht' hc).1]
  · rintro ⟨hv, hw, hs, he⟩
    subst v' w'
    change (b + 100 + (-1) * horizontal t v w, v) =
      (b + 100 + 1 * horizontal t v w, v)
    simp [(horizontal_zero_iff ht hc).mpr ⟨hs, he⟩]

/-- The two active branches reduce to the ordinary parallel fold in
the common coordinates, with opposite horizontal slopes and the same
blue arrow direction (F l.596–601, 1272–1282). -/
theorem projected_active (b t v : ℝ) (upper : Bool) (hv : v ^ 2 ≤ 1 / 4) :
    plane (graph b upper (t, v, -Real.sqrt (4 - v ^ 2))).2 =
      (b + 100 + (if upper then -1 else 1) * (v ^ 2 - t), v) := by
  have h : -Real.sqrt (4 - v ^ 2) ≤ -1 := by
    have hsq := Real.sq_sqrt (show 0 ≤ 4 - v ^ 2 by linarith)
    nlinarith [Real.sqrt_nonneg (4 - v ^ 2)]
  exact Prod.ext (congrArg (fun x => b + 100 + (if upper then -1 else 1) * x)
    (horizontal_active t hv h)) rfl

private theorem projected_active_derivative (b : ℝ) (upper : Bool) {v : ℝ}
    (hv : v ^ 2 < 1 / 4) :
    HasDerivAt (fun w => plane (graph b upper (1 / 16, w, -Real.sqrt (4 - w ^ 2))).2)
      ((if upper then -1 else 1) * (2 * v), 1) v := by
  have hq : HasDerivAt (fun w : ℝ => w ^ 2 - 1 / 16) (2 * v) v := by
    convert ((hasDerivAt_id v).pow 2).sub_const (1 / 16 : ℝ) using 1 <;> norm_num [id]
  have h := (hq.const_mul (if upper then -1 else 1 : ℝ)).const_add (b + 100)
  refine (h.prodMk (hasDerivAt_id v)).congr_of_eventuallyEq ?_
  filter_upwards [((isOpen_lt (continuous_id.pow 2) continuous_const).mem_nhds hv)] with w hw
  exact projected_active b _ w upper (show w ^ 2 < (1 / 4 : ℝ) from hw).le

/-- The two projected tangents use the same increasing row direction.
The lower crossing is positive and the upper crossing is negative
(F l.1272–1283). -/
theorem crossing_signs (b : ℝ) :
    let f := fun upper w => plane (graph b upper (1 / 16, w, -Real.sqrt (4 - w ^ 2))).2
    (0 < ExceptionalQuadruple.planarDet (deriv (f true) (-1 / 4)) (deriv (f false) (-1 / 4))) ∧
      (ExceptionalQuadruple.planarDet (deriv (f true) (1 / 4)) (deriv (f false) (1 / 4)) < 0) := by
  dsimp only
  simp only [(projected_active_derivative b _ (v := -1 / 4) (by norm_num)).deriv,
    (projected_active_derivative b _ (v := 1 / 4) (by norm_num)).deriv]
  norm_num [ExceptionalQuadruple.planarDet]

private theorem contDiff_horizontal (t : ℝ) :
    ContDiff ℝ ∞ (fun q : ℝ × ℝ => horizontal t q.1 q.2) := by
  fun_prop [horizontal, cutoff, AntiparallelBigon.cutoff]

/-- The two entire moving circles have a common smooth left inverse
to the graph on each depth slab (F l.1272–1279). -/
theorem graph_isSmoothEmbedding (b : ℝ) (upper : Bool) :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, ℝ × (ℝ × ℝ)) 𝓘(ℝ, SlabSpace E3) ∞ (graph b upper) :=
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  have hf : ContDiff ℝ ∞ (fun z : ℝ × (ℝ × ℝ) =>
      ![b + 100 + (if upper then -1 else 1) * horizontal z.1 z.2.1 z.2.2,
        z.2.1, (if upper then 10 else -10) + z.2.2]) :=
    contDiff_pi.mpr (fun i => by
      fin_cases i
      · change ContDiff ℝ ∞ (fun z : ℝ × (ℝ × ℝ) =>
          b + 100 + (if upper then -1 else 1) * horizontal z.1 z.2.1 z.2.2)
        fun_prop [horizontal, cutoff, AntiparallelBigon.cutoff]
      · exact contDiff_fst.comp contDiff_snd
      · exact contDiff_const.add (contDiff_snd.comp contDiff_snd))
  have hg : ContDiff ℝ ∞ (graph b upper) := contDiff_fst.prodMk (e.symm.contDiff.comp hf)
  have hl : ContDiff ℝ ∞ (fun z : SlabSpace E3 =>
      (z.1, EuclideanSpace.proj 1 z.2, EuclideanSpace.proj 2 z.2 - (if upper then 10 else -10))) :=
    contDiff_fst.prodMk (((EuclideanSpace.proj 1 : E3 →L[ℝ] ℝ).contDiff.comp contDiff_snd).prodMk
      (((EuclideanSpace.proj 2 : E3 →L[ℝ] ℝ).contDiff.comp contDiff_snd).sub contDiff_const))
  hg.contMDiff.isSmoothEmbedding_of_leftInverse (by simp) (hl.of_le (by simp)).contMDiff
    (fun z => by simp [graph])

/-- The two moving circles form a continued band in disjoint depth
slabs, with the normal equation of the actual sheet in each slab
(F l.1272–1279). -/
def core (b : ℝ) : SurfaceData (SlabSpace E3) :=
  ⟨⋃ upper : Bool, graph b upper '' {z | |z.1| < 1 ∧ z.2.1 ^ 2 + z.2.2 ^ 2 = 4},
    fun z =>
      let n := normal b (decide (0 < z.2 2)) z
      WithLp.toLp 2 ![n.1, n.2]⟩

/-- The two moving circles and both returns lie away from the original
projected link and its vertex squares (F l.1272–1279). -/
theorem core_separated (b : ℝ) (z : SlabSpace E3) (hz : z ∈ (core b).carrier) :
    b + 1 < z.2 0 := by
  obtain ⟨upper, ⟨⟨t, v, w⟩, ⟨ht, hc⟩, rfl⟩⟩ := Set.mem_iUnion.mp hz
  have hh := horizontal_bounds ht.le hc
  change b + 1 < b + 100 + (if upper then -1 else 1) * horizontal t v w
  cases upper <;> simp only [Bool.false_eq_true, ite_false, ite_true, one_mul, neg_one_mul] <;>
    linarith [hh.1, hh.2]

/-- The physical fold and its stationary spectator in the same pole
coordinates (F l.1272–1279). -/
def continuation (L : FramedLink) (p : LinkPole L) (b : ℝ) : SurfaceData (SlabSpace E3) :=
  (SplitBirth.exterior L p b).attach (core b)

/-- The continued carrier exhausts the stationary spectator and the two
placed circles (F l.1272–1279). -/
theorem continuation_mem_iff (L : FramedLink) (p : LinkPole L) (b : ℝ)
    (hb : ∀ a : Parameter L, point L p a 0 < b) (t : ℝ) (z : E3) :
    (t, z) ∈ (continuation L p b).carrier ↔
      z ∈ (SplitBirth.profile L p).carrier ∨ (t, z) ∈ (core b).carrier :=
  SplitBirth.attach_mem_iff L p b hb (core b) (core_separated b) t z

/-- The original ordered normal equation is retained on the stationary
exterior (F l.1272–1279). -/
theorem continuation_exterior (L : FramedLink) (p : LinkPole L) (b : ℝ)
    (z : SlabSpace E3) (hz : z.2 0 < b + 1) :
    (continuation L p b).f z = normalEquation L p z.2 :=
  (TraceExterior.attach_agrees_exterior (SplitBirth.exterior L p b) (core b) (fun w hw =>
    (lt_asymm (show b + 1 < w.2 0 from hw.1) (show w.2 0 < b + 1 from hw.2)).elim) z hz).2

/-- Orient both active circular branches with increasing row coordinate.
The negative cosine gives the depth displacement on the active side
(F l.1272–1279). -/
def circleCoordinates (z : Circle) : ℝ × ℝ := (PositiveCurl.circleCoordinates z).swap

private theorem circleCoordinates_sq (z : Circle) :
    (circleCoordinates z).1 ^ 2 + (circleCoordinates z).2 ^ 2 = 4 := by
  simpa [circleCoordinates, add_comm] using PositiveCurl.circleCoordinates_sq z

/-- The two ordered normal covectors on the vertical vector, parametrized
by the common circle coordinate (F l.1276–1282). -/
def verticalCoordinate (t : ℝ) : C(Circle, ℂ) where
  toFun z :=
    let q := circleCoordinates z
    ⟨-fderiv ℝ (fun p : ℝ × ℝ => horizontal t p.1 p.2) q (0, 1), -2 * q.2⟩
  continuous_toFun := by
    let q := circleCoordinates
    have hq : Continuous q := by
      exact (continuous_const.mul (Complex.continuous_im.comp continuous_subtypeVal)).prodMk
        (continuous_const.mul (Complex.continuous_re.comp continuous_subtypeVal))
    have hd := ((contDiff_horizontal t).continuous_fderiv (by simp)).comp hq
    exact Complex.equivRealProdCLM.symm.continuous.comp
      ((hd.clm_apply continuous_const).neg.prodMk (continuous_const.mul hq.snd))

private theorem derivative_depth (t v w : ℝ) :
    HasDerivAt (horizontal t v) (fderiv ℝ (fun p : ℝ × ℝ => horizontal t p.1 p.2) (v, w)
      (0, 1)) w :=
  (((contDiff_horizontal t).differentiable (by simp) (v, w)).hasFDerivAt.comp_hasDerivAt w
    ((hasDerivAt_const w v).prodMk (hasDerivAt_id w)))

/-- Differentiating the actual normal equations in either slab gives
the same ordered covector on its vertical vector (F l.1276–1282). -/
theorem vertical_derivative (b t : ℝ) (upper : Bool) (z : Circle) :
    let q := circleCoordinates z
    let x := (graph b upper (t, q)).2 0
    let d₀ : ℝ := if upper then 10 else -10
    HasDerivAt (fun w : ℝ =>
      let n := normal b upper (t, WithLp.toLp 2 ![x, q.1, d₀ + w])
      (⟨n.1, n.2⟩ : ℂ)) (verticalCoordinate t z) q.2 := by
  let q := circleCoordinates z
  let x := (graph b upper (t, q)).2 0
  let e : (ℝ × ℝ) →L[ℝ] ℂ := Complex.equivRealProdCLM.symm
  have h₁ := (hasDerivAt_const q.2 ((if upper then -1 else 1 : ℝ) * (x - (b + 100)))).sub
    (derivative_depth t q.1 q.2)
  have h₂ := (hasDerivAt_const q.2 (4 - q.1 ^ 2)).sub ((hasDerivAt_id q.2).pow 2)
  convert e.hasFDerivAt.comp_hasDerivAt q.2 (h₁.prodMk h₂) using 1
  · funext w
    simp [normal, e, x]
    rfl
  · apply Complex.ext <;> simp [e, verticalCoordinate, q]

private theorem vertical_real_at_zero_depth (t : ℝ) (z : Circle)
    (hz : (circleCoordinates z).2 = 0) :
    (verticalCoordinate t z).re = -1 := by
  let q := circleCoordinates z
  have hq : 1 / 2 ≤ q.1 ^ 2 := by
    have h := circleCoordinates_sq z
    rw [hz] at h
    linarith
  have he : horizontal t q.1 = (fun w => 2 + w) :=
    funext fun w => horizontal_collar t q.1 w hq
  have hd := (derivative_depth t q.1 q.2).deriv
  have hd' : HasDerivAt (fun w : ℝ => 2 + w) 1 q.2 := by
    exact (hasDerivAt_id q.2).const_add 2
  rw [he, hd'.deriv] at hd
  change -fderiv ℝ (fun p : ℝ × ℝ => horizontal t p.1 p.2) q (0, 1) = -1
  linarith

/-- The vertical covector contracts to the constant negative real
covector while retaining a nonzero imaginary part off the two poles
of the circle (F l.1276–1282). -/
def verticalNormalHomotopy (t : ℝ) : C(unitInterval × Circle, ℂ) where
  toFun p := (1 - (p.1 : ℝ)) • verticalCoordinate t p.2 + (p.1 : ℝ) • (-1 : ℂ)
  continuous_toFun :=
    ((continuous_const.sub continuous_fst.subtypeVal).smul
      ((verticalCoordinate _).continuous.comp continuous_snd)).add
      (continuous_fst.subtypeVal.smul continuous_const)

theorem verticalNormalHomotopy_ne_zero (t : ℝ) (p : unitInterval × Circle) :
    verticalNormalHomotopy t p ≠ 0 := by
  rcases p with ⟨a, z⟩
  intro h
  have hi : (1 - (a : ℝ)) * (-2 * (circleCoordinates z).2) = 0 := by
    simpa [verticalNormalHomotopy, verticalCoordinate] using congrArg Complex.im h
  have hr := congrArg Complex.re h
  simp only [verticalNormalHomotopy, ContinuousMap.coe_mk, Complex.add_re, Complex.smul_re,
    Complex.neg_re, Complex.one_re, Complex.zero_re, smul_eq_mul] at hr
  rcases mul_eq_zero.mp hi with ha | hz
  · have ha' : (a : ℝ) = 1 := by linarith
    simp [ha'] at hr
  · rw [vertical_real_at_zero_depth t z (by linarith)] at hr
    linarith

theorem verticalCoordinate_ne_zero (t : ℝ) (z : Circle) :
    verticalCoordinate t z ≠ 0 :=
  fun h => verticalNormalHomotopy_ne_zero t (0, z) (by simpa [verticalNormalHomotopy] using h)

/-- Both parallel circles have zero correction at their actual cuts
(F l.1276–1282). -/
theorem verticalPhase_degree (t : ℝ) :
    ((verticalCoordinate t).normalizeToCircle (verticalCoordinate_ne_zero t)).circleDegree = 0 := by
  let f := (verticalNormalHomotopy t).normalizeToCircle (verticalNormalHomotopy_ne_zero t)
  have hh : ((verticalCoordinate t).normalizeToCircle (verticalCoordinate_ne_zero t)).Homotopic
      (ContinuousMap.const Circle (-1)) :=
    ⟨{ toContinuousMap := f
       map_zero_left := fun z => Circle.ext (by simp [f, verticalNormalHomotopy])
       map_one_left := fun z => Circle.ext (by simp [f, verticalNormalHomotopy]) }⟩
  rw [hh.circleDegree_eq, ContinuousMap.circleDegree_const]

section Film

open CategoryTheory Gl2.Tangle

variable {R k : Type} [CommRing R] [CommRing k] [Algebra k R] [Invertible (2 : R)]
  {P : Gl2.Pigments R}

local notation "B₀" => MorseModel.closedBoundary

/-- Both blue arrows enter at the lower ports and leave at the upper
ports. The checkerboard order is the same as for the antiparallel
fold (F l.1272–1279). -/
def boundary : DiagramBoundary Bool :=
  { AntiparallelBigon.boundary with
    blueIn := fun q => !(q.elim id id)
    blue_balanced := by decide }

/-- The upper depth sheet meets the left ports on both stationary rows.
The right ports belong to the lower depth sheet (F l.1272–1279). -/
def portSheet : Bool ⊕ Bool → Bool := Sum.elim not id

/-- Each return arc connects the two ports of the same circle and
exchanges the checkerboard slot labels (F l.1272–1279). -/
theorem return_port (c : Bool) : portSheet (.inl c) = portSheet (.inr (!c)) := rfl

/-- Physical position of a marked port in the fixed exterior
(F l.1272–1279). -/
def port (b t : ℝ) (q : Bool ⊕ Bool) : E3 :=
  (graph b (portSheet q) (t, if q.elim id id then 1 else -1, -Real.sqrt 3)).2

/-- All four ports, including their two normal equations, are
stationary throughout the parallel fold (F l.1272–1279). -/
theorem port_fixed (b t r : ℝ) (q : Bool ⊕ Bool) : port b t q = port b r q := by
  rcases q with q | q <;> cases q <;>
    simp [port, graph, horizontal_collar _ _ _ (by norm_num : (1 / 2 : ℝ) ≤ (1 : ℝ) ^ 2),
      horizontal_collar _ _ _ (by norm_num : (1 / 2 : ℝ) ≤ (-1 : ℝ) ^ 2)]

/-- The positive-then-negative bigon has the parallel smoothings. Its
other cut is the same exchanged matching of the marked strands
(F l.1272–1283). -/
def diagram (upper : Bool) : Diagram P k Bool :=
  if upper then ReidemeisterDiagram.parallelBigon else ReidemeisterDiagram.r2Strands

/-- Keep the two physical components, their fixed ports and their zero
normal corrections (F l.1276–1282). -/
def endpoint (upper : Bool) : FramedDiagram P k boundary where
  diagram := diagram upper
  decoration :=
    { components := 2
      boundaryComponent := fun q => if portSheet q then 1 else 0
      boundary_shape := by decide
      overComponent := fun _ => 1
      underComponent := fun _ => 0
      correction := fun _ => 0 }

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- The two crossings are between different blue components
(F l.1276–1282). -/
theorem endpoint_writhe (upper : Bool) (i : Fin 2) :
    (endpoint (P := P) (k := k) upper).ledger.writhe i = 0 := by
  let E := endpoint (P := P) (k := k) upper
  change (∑ j : Fin E.diagram.crossings, E.decoration.crossingContribution i j) = 0
  exact Finset.sum_eq_zero fun j _ =>
    E.decoration.crossingContribution_of_mixed i j (show (1 : Fin 2) ≠ 0 by decide)

/-- The parallel fold preserves the two oriented components and
framing corrections in both time directions (F l.1276–1282). -/
def framing (upper : Bool) :
    BlackboardTransport (endpoint (P := P) (k := k) upper) (endpoint (!upper)) where
  component := Equiv.refl (Fin 2)
  boundary _ := rfl
  writhe i := (endpoint_writhe (!upper) i).trans (endpoint_writhe upper i).symm
  correction _ := rfl

/-- The two return arcs connect ports on the same side of the rectangle.
This exchanges the checkerboard slots before closure (F l.1272–1279). -/
def closingContext : DiagramContext P k Bool Empty :=
  .close Function.Embedding.ofIsEmpty (.reglue (Equiv.swap false true) .hole)

/-- Place the two closed circles next to the unchanged spectator
(F l.1272–1279). -/
def context (D : Diagram P k Empty) : DiagramContext P k Bool Empty :=
  .close Function.Embedding.ofIsEmpty (.reglue (Equiv.refl _) (.right D closingContext))

/-- The same closure used in the framed context, with the original
component labels transported by the return arcs (F l.1272–1279). -/
def framedContext (D : FramedDiagram P k B₀) : FramedContext P k boundary B₀ where
  algebra := context D.diagram
  decorate E :=
    (SplitBirth.framedContext D).decorate
      (AntiparallelBigon.closeDiagram E (Equiv.swap false true))

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- The closed endpoint correction is the negative degree of its
actual vertical normal phase (F l.1276–1282). -/
theorem closed_correction (upper : Bool) (t : ℝ) (i : Fin (Nat.card
    (AntiparallelBigon.ClosedComponents (endpoint (P := P) (k := k) upper)
      (Equiv.swap false true)))) :
    (AntiparallelBigon.closeDiagram (endpoint upper) (Equiv.swap false true)).ledger.correction i =
      -((verticalCoordinate t).normalizeToCircle (verticalCoordinate_ne_zero t)).circleDegree := by
  rw [verticalPhase_degree]
  simp [AntiparallelBigon.closeDiagram, FramedDiagram.ledger, endpoint]

/-- The actual placement uses a half-plane disjoint from the stationarily
projected link and its entire collection of vertex squares
(F l.1272–1279). -/
inductive Exterior : {C C' : Type} → {B : DiagramBoundary C} →
    {B' : DiagramBoundary C'} → FramedContext P k B B' → Type
  | split {L : FramedLink} {p : LinkPole L} {K : projectionVertices L p → Set (ℝ × ℝ)}
      (hK : ∀ v, IsVertexSquare L p v (K v))
      (hdisj : Pairwise (fun v w => Disjoint (K v) (K w)))
      (b : ℝ) (hb : ∀ a : Parameter L, point L p a 0 < b) :
      Exterior (framedContext (globalFramedDiagram hK hdisj P k))

/-- The actual two-circle surface carried by the physical placement
(F l.1272–1279). -/
def Exterior.continued {C C' : Type} {B : DiagramBoundary C} {B' : DiagramBoundary C'}
    {H : FramedContext P k B B'} : Exterior H → SurfaceData (SlabSpace E3)
  | .split (L := L) (p := p) _ _ b _ => continuation L p b

/-- The two time directions of the parallel Reidemeister II fold
(F l.1272–1283). -/
inductive Cell : {C : Type} → (B : DiagramBoundary C) → AdditionalKind Empty →
    FramedDiagram P k B → FramedDiagram P k B → Type
  | insert : Cell boundary (.reidemeisterTwo .parallel .create) (endpoint false) (endpoint true)
  | remove : Cell boundary (.reidemeisterTwo .parallel .remove) (endpoint true) (endpoint false)

/-- The local vocabulary for these placed parallel templates
(F l.1272–1283). -/
def templates : LocalTemplates P k Empty where
  additional := Cell
  morse _ _ _ _ := Empty
  exterior := Exterior

/-- Insert the parallel bigon in the fixed oriented framing
(F l.1272–1283). -/
def insertion : AdditionalTemplate (templates (P := P) (k := k)) boundary
    (.reidemeisterTwo .parallel .create) (endpoint false) (endpoint true) :=
  ⟨framing false, .insert⟩

/-- Remove the parallel bigon with the reversed framing transport
(F l.1272–1283). -/
def removal : AdditionalTemplate (templates (P := P) (k := k)) boundary
    (.reidemeisterTwo .parallel .remove) (endpoint true) (endpoint false) :=
  ⟨framing true, .remove⟩

/-- The signed parallel maps have their surviving state in the other
middle resolution of the two-crossing cube (F l.1272–1283). -/
def evaluator : (templates (P := P) (k := k)).SignedEvaluator :=
  fun g => match g.model with
  | .insert => FoamCat.RII.Parallel.inclusion
  | .remove => FoamCat.RII.Parallel.projection

/-- Both time directions have surviving coefficient plus one for every
boundary pigment state (F l.1272–1283). -/
theorem survivor_entries (σ : Bool → Bool) :
    FoamCat.movieCoefficient () (true, false) σ (FoamCat.RII.expandC σ)
      (evaluator (insertion (P := P) (k := k))) = 1 ∧
    FoamCat.movieCoefficient (true, false) () (FoamCat.RII.expandC σ) σ
      (evaluator (removal (P := P) (k := k))) = 1 :=
  ⟨MovieMove.MM9.parallel_insert_coefficient σ, MovieMove.MM9.parallel_remove_coefficient σ⟩

/-- The placed parallel insertion and its two return arcs (F l.1272–1283). -/
def film (D : FramedDiagram P k B₀) (ext : Exterior (framedContext D)) :
    FramedMovie templates ((framedContext D).plug (endpoint false))
      ((framedContext D).plug (endpoint true)) :=
  .inContext (framedContext D) ext (.additional (.reidemeisterTwo .parallel .create) insertion)

/-- The placed reverse word in the same exterior (F l.1272–1283). -/
def reverseFilm (D : FramedDiagram P k B₀) (ext : Exterior (framedContext D)) :
    FramedMovie templates ((framedContext D).plug (endpoint true))
      ((framedContext D).plug (endpoint false)) :=
  .inContext (framedContext D) ext (.additional (.reidemeisterTwo .parallel .remove) removal)

/-- The complex of the closed cut with the spectator (F l.1272–1283). -/
def bandComplex (D : Diagram P k Empty) (upper : Bool) : Cx (FoamCat P k Empty) :=
  ((context D).plug (diagram upper)).complex

/-- The signed insertion on the two closed endpoints (F l.1272–1283). -/
def bandMap (D : FramedDiagram P k B₀) (ext : Exterior (framedContext D)) :
    bandComplex D.diagram false ⟶ bandComplex D.diagram true :=
  (film D ext).rawMap (LocalTemplates.SignedEvaluator.eventMap evaluator)

/-- The signed removal on the same two closed endpoints (F l.1272–1283). -/
def bandReverseMap (D : FramedDiagram P k B₀) (ext : Exterior (framedContext D)) :
    bandComplex D.diagram true ⟶ bandComplex D.diagram false :=
  (reverseFilm D ext).rawMap (LocalTemplates.SignedEvaluator.eventMap evaluator)

/-- The spectator's recut cylinder in the same two return arcs
(F l.1272–1283). -/
def recut {D E : Diagram P k Empty} (r : MovieTool.Recut D E) (U : Diagram P k Bool) :
    MovieTool.Recut ((context D).plug U) ((context E).plug U) :=
  SplitBirth.recut r (closingContext.plug U)

/-- The chain-map square comparing the parallel band at the two
spectator cuts (F l.1272–1283). -/
def recutSquare {D E : Diagram P k Empty} {U V : Diagram P k Bool}
    (r : MovieTool.Recut D E) (f : U.complex ⟶ V.complex) : Prop :=
  (context D).map f ≫ (recut r V).iso.hom = (recut r U).iso.hom ≫ (context E).map f

/-- Both signed parallel maps commute at chain level with the recut
cylinder of the spectator (F l.1272–1283). -/
theorem recut_insertion_removal {D E : Diagram P k Empty} (r : MovieTool.Recut D E) :
    recutSquare (U := diagram false) (V := diagram true) r (evaluator insertion) ∧
    recutSquare (U := diagram true) (V := diagram false) r (evaluator removal) :=
  ⟨SplitBirth.recut_map r (closingContext.map
      (X := diagram false) (Y := diagram true) (evaluator insertion)),
    SplitBirth.recut_map r (closingContext.map
      (X := diagram true) (Y := diagram false) (evaluator removal))⟩

end Film

end ExoticS4.Movie.SmoothSphericalCrossings.ParallelBigon
