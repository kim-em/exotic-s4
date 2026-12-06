module

public import ExoticS4.Lib.Movie.MM7BoundaryComparison
public import ExoticS4.Lib.Movie.ExceptionalModel
public import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Local coordinates for the MM7 elementary clips

F l.596–601 and Bar-Natan Fig. 12, l.1298–1319. At the tangency the
squared depth is positive. The two strands sit on opposite depth graphs
over that coordinate. Centering the squared depth at the tangency and
subtracting the lower graph gives the ordinary R2 chart.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.MM7Endpoints

open Set ProjectionBranch
open HeightGraph (Ambient)
open scoped ContDiff Manifold Topology

/-- Forward R2 coordinates, on the open set where the squared-depth
coordinate is positive. The depth transformation sends the two graph
depths to zero and one. -/
def r2Coords (s : ℝ) (z : Ambient) : Ambient :=
  let y := z.1.2.1
  let t := z.1.2.2
  let a := Real.sqrt y
  ((y - s / 2, -(z.1.1 / a + t - MM7.reducedHeight (s, y)) / 2, t + s ^ 2 / 4),
    (z.2 + a) / (2 * a))

/-- Inverse R2 coordinates on the translated positive half-plane. -/
def r2CoordsInv (s : ℝ) (z : Ambient) : Ambient :=
  let y := z.1.1 + s / 2
  let t := z.1.2.2 - s ^ 2 / 4
  let a := Real.sqrt y
  ((-(2 * z.1.2.1 + t - MM7.reducedHeight (s, y)) * a, y, t), (2 * z.2 - 1) * a)

theorem smoothOn_r2Coords (s : ℝ) :
    ContDiffOn ℝ ∞ (r2Coords s) {z : Ambient | 0 < z.1.2.1} := by
  let y (z : Ambient) := z.1.2.1
  let U := {z : Ambient | 0 < y z}
  have hy : ContDiffOn ℝ ∞ y U := by
    dsimp only [y]
    fun_prop
  have ha : ContDiffOn ℝ ∞ (fun z => Real.sqrt (y z)) U :=
    hy.sqrt (fun z hz => (show 0 < y z from hz).ne')
  have h₀ (z : Ambient) (hz : z ∈ U) : Real.sqrt (y z) ≠ 0 :=
    (Real.sqrt_pos.2 (show 0 < y z from hz)).ne'
  have h₁ (z : Ambient) (hz : z ∈ U) : 2 * Real.sqrt (y z) ≠ 0 :=
    mul_ne_zero (by norm_num) (h₀ z hz)
  change ContDiffOn ℝ ∞ (fun z : Ambient =>
    ((y z - s / 2, -(z.1.1 / Real.sqrt (y z) + z.1.2.2 - MM7.reducedHeight (s, y z)) / 2,
      z.1.2.2 + s ^ 2 / 4), (z.2 + Real.sqrt (y z)) / (2 * Real.sqrt (y z)))) U
  fun_prop [MM7.reducedHeight]

theorem smoothOn_r2CoordsInv (s : ℝ) :
    ContDiffOn ℝ ∞ (r2CoordsInv s) {z : Ambient | 0 < z.1.1 + s / 2} := by
  let y (z : Ambient) := z.1.1 + s / 2
  let U := {z : Ambient | 0 < y z}
  have hy : ContDiffOn ℝ ∞ y U := by
    dsimp only [y]
    fun_prop
  have ha : ContDiffOn ℝ ∞ (fun z => Real.sqrt (y z)) U :=
    hy.sqrt (fun z hz => (show 0 < y z from hz).ne')
  change ContDiffOn ℝ ∞ (fun z : Ambient =>
    ((-(2 * z.1.2.1 + (z.1.2.2 - s ^ 2 / 4) - MM7.reducedHeight (s, y z)) *
      Real.sqrt (y z), y z, z.1.2.2 - s ^ 2 / 4), (2 * z.2 - 1) * Real.sqrt (y z))) U
  fun_prop [MM7.reducedHeight]

/-- The R2 coordinate change is a smooth ambient chart at the actual
tangency. Its projected part depends only on the old projected point.
Its height change is translation by the negative tangency height. -/
def r2Chart (s : ℝ) :
    PartialDiffeomorph 𝓘(ℝ, Ambient) 𝓘(ℝ, Ambient) Ambient Ambient ∞ where
  toPartialEquiv :=
    { toFun := r2Coords s
      invFun := r2CoordsInv s
      source := {z | 0 < z.1.2.1}
      target := {z | 0 < z.1.1 + s / 2}
      map_source' := by
        intro z hz
        change 0 < z.1.2.1 at hz
        change 0 < z.1.2.1 - s / 2 + s / 2
        linarith
      map_target' := fun _ hz => hz
      left_inv' := by
        intro z hz
        change 0 < z.1.2.1 at hz
        have ha := (Real.sqrt_pos.2 hz).ne'
        rcases z with ⟨⟨x, y, t⟩, w⟩
        change Real.sqrt y ≠ 0 at ha
        simp only [r2Coords, r2CoordsInv, sub_add_cancel, add_sub_cancel_right, Prod.mk.injEq,
          and_true]
        generalize Real.sqrt y = a at *
        constructor <;> field_simp [ha] <;> ring_nf
      right_inv' := by
        intro z hz
        change 0 < z.1.1 + s / 2 at hz
        have ha := (Real.sqrt_pos.2 hz).ne'
        rcases z with ⟨⟨x, y, t⟩, w⟩
        change Real.sqrt (x + s / 2) ≠ 0 at ha
        simp only [r2Coords, r2CoordsInv, add_sub_cancel_right, sub_add_cancel, Prod.mk.injEq,
          and_true]
        generalize Real.sqrt (x + s / 2) = a at *
        constructor <;> field_simp [ha] <;> ring_nf
        exact ⟨trivial, trivial⟩ }
  contMDiffOn_toFun := (smoothOn_r2Coords s).contMDiffOn
  contMDiffOn_invFun := (smoothOn_r2CoordsInv s).contMDiffOn
  open_source := isOpen_lt continuous_const
    (continuous_fst.comp (continuous_snd.comp continuous_fst))
  open_target := isOpen_lt continuous_const
    ((continuous_fst.comp continuous_fst).add continuous_const)

/-- The negative-depth branch maps to the lower sheet of the ordinary R2
model, with the exact translated height and squared-depth source coordinates. -/
theorem r2Chart_lower (s t u : ℝ) (hu : 0 < u) (hcore : u ^ 2 ≤ 1) :
    r2Chart s (HeightGraph.lift MM7.relativeHeight s (t, -u)) =
      (ExceptionalModel.ordinary .r2).sheet 0 (0 : Fin 2) (t + s ^ 2 / 4, u ^ 2 - s / 2) := by
  change r2Coords s (HeightGraph.lift MM7.relativeHeight s (t, -u)) = _
  rw [MM7.relativeHeight_lift_eq s _ (by simpa only [neg_sq] using hcore)]
  simp only [r2Coords, HeightGraph.lift, HeightGraph.projection, MM7.height, MM7.reducedHeight,
    neg_sq, Even.neg_pow (by decide : Even 4), Real.sqrt_sq hu.le,
    ExceptionalModel.ordinary, ExceptionalModel.doubleGraph, ite_true, Prod.mk.injEq,
    true_and, and_true]
  constructor <;> field_simp [hu.ne'] <;> ring

/-- The positive-depth branch maps to the upper sheet of the ordinary R2
model. The chart therefore preserves the actual depth order. -/
theorem r2Chart_upper (s t u : ℝ) (hu : 0 < u) (hcore : u ^ 2 ≤ 1) :
    r2Chart s (HeightGraph.lift MM7.relativeHeight s (t, u)) =
      (ExceptionalModel.ordinary .r2).sheet 0 (1 : Fin 2) (t + s ^ 2 / 4, u ^ 2 - s / 2) := by
  change r2Coords s (HeightGraph.lift MM7.relativeHeight s (t, u)) = _
  rw [MM7.relativeHeight_lift_eq s _ hcore]
  simp only [r2Coords, HeightGraph.lift, HeightGraph.projection, MM7.height, MM7.reducedHeight,
    Real.sqrt_sq hu.le, ExceptionalModel.ordinary, ExceptionalModel.doubleGraph,
    ite_eq_right (by decide : (1 : Fin 2) ≠ 0), Prod.mk.injEq, true_and, and_true]
  constructor <;> field_simp [hu.ne'] <;> ring

/-- The ordered defining map of one standard R2 sheet. The Boolean selects
the upper sheet of depth one. -/
def r2Normal (upper : Bool) (z : Ambient) : ℝ × ℝ :=
  if upper then (z.1.2.1 - (z.1.1 ^ 2 - z.1.2.2), z.2 - 1) else (z.1.2.1, z.2)

/-- The change of ordered normal coordinates on each depth patch. Its
triangular form retains the dependence on both original normal coordinates
on a whole open germ of the sheet. -/
def r2NormalGauge (s e : ℝ) (z : Ambient) (n : ℝ × ℝ) : ℝ × ℝ :=
  let y := z.1.2.1
  let w := z.2
  let a := Real.sqrt y
  let c := z.1.2.2 - MM7.height (s, w)
  ((-n.1 + (c / (w + e * a) - e * a * (y + w ^ 2 - s)) * n.2) / (2 * a),
    -n.2 / (2 * a * (w + e * a)))

/-- The normal change on either R2 patch is invertible. -/
theorem r2NormalGauge_bijective (s e : ℝ) (z : Ambient)
    (hy : 0 < z.1.2.1) (hne : z.2 + e * Real.sqrt z.1.2.1 ≠ 0) :
    Function.Bijective (r2NormalGauge s e z) := by
  let a := Real.sqrt z.1.2.1
  let k := (z.1.2.2 - MM7.height (s, z.2)) / (z.2 + e * a) -
    e * a * (z.1.2.1 + z.2 ^ 2 - s)
  let d := 2 * a * (z.2 + e * a)
  have ha : a ≠ 0 := (Real.sqrt_pos.2 hy).ne'
  have h₂a : 2 * a ≠ 0 := mul_ne_zero (by norm_num) ha
  have hd : d ≠ 0 := mul_ne_zero h₂a hne
  constructor
  · intro p q h
    have hsnd : -p.2 / d = -q.2 / d := congrArg Prod.snd h
    have he : p.2 = q.2 := neg_injective ((div_left_inj₀ hd).mp hsnd)
    have hfst : (-p.1 + k * p.2) / (2 * a) = (-q.1 + k * q.2) / (2 * a) :=
      congrArg Prod.fst h
    have h₁ := (div_left_inj₀ h₂a).mp hfst
    rw [he] at h₁
    exact Prod.ext (by linarith) he
  · intro p
    let n₂ := -d * p.2
    refine ⟨(k * n₂ - 2 * a * p.1, n₂), ?_⟩
    change ((-(k * n₂ - 2 * a * p.1) + k * n₂) / (2 * a), -n₂ / d) = p
    refine Prod.ext ?_ ?_
    · change (-(k * n₂ - 2 * a * p.1) + k * n₂) / (2 * a) = p.1
      field_simp [h₂a]
      ring
    · change -(-d * p.2) / d = p.2
      field_simp [hd]

/-- The entire ordered defining map of a standard R2 sheet pulls back to
the relative MM7 defining map followed by the explicit normal gauge. -/
theorem r2Normal_r2Chart (s : ℝ) (upper : Bool) (z : Ambient)
    (hy : 0 < z.1.2.1) (hw : z.2 ^ 2 ≤ 1)
    (hne : z.2 + (if upper then 1 else -1) * Real.sqrt z.1.2.1 ≠ 0) :
    r2Normal upper (r2Chart s z) =
      r2NormalGauge s (if upper then 1 else -1) z (HeightGraph.normal MM7.relativeHeight s z) := by
  change r2Normal upper (r2Coords s z) = _
  rw [MM7.normal_relativeHeight_eq_on_core s z hw]
  rcases z with ⟨⟨x, y, t⟩, w⟩
  change 0 < y at hy
  change w + (if upper then 1 else -1) * Real.sqrt y ≠ 0 at hne
  have ha := (Real.sqrt_pos.2 hy).ne'
  have hsq := Real.sq_sqrt hy.le
  simp only [r2Coords, r2NormalGauge, HeightGraph.normal, MM7.height, MM7.reducedHeight]
  generalize Real.sqrt y = a at *
  subst y
  cases upper <;>
    simp only [r2Normal, Bool.false_eq_true, ite_false, ite_true, Prod.mk.injEq,
      one_mul, neg_one_mul] at *
  all_goals constructor <;> field_simp <;> ring

/-- R1 coordinates that replace the quartic height on a regular outer
parameter by a signed quadratic height. The planar coordinates depend
only on the projected point, and the positive scale preserves depth order. -/
def r1Coords (s ε : ℝ) (z : Ambient) : Ambient :=
  let y := z.1.2.1
  let c := ε * (y - s)
  ((Real.sqrt c * z.1.1, c * y, z.1.2.2), Real.sqrt c * z.2)

/-- Recover the original squared depth on the monotone branch of the R1
coordinate change. -/
def r1InverseDepth (s ε y : ℝ) : ℝ :=
  (s + ε * Real.sqrt (s ^ 2 + 4 * ε * y)) / 2

/-- Recover the original ambient point and undo the positive scale. -/
def r1CoordsInv (s ε : ℝ) (z : Ambient) : Ambient :=
  let y := r1InverseDepth s ε z.1.2.1
  let a := Real.sqrt (ε * (y - s))
  ((z.1.1 / a, y, z.1.2.2), z.2 / a)

/-- The R1 coordinate map is smooth on the positive-scale neighborhood
of the branch. -/
theorem smoothOn_r1Coords (s ε : ℝ) :
    ContDiffOn ℝ ∞ (r1Coords s ε) {z : Ambient | 0 < ε * (z.1.2.1 - s)} := by
  let c (z : Ambient) := ε * (z.1.2.1 - s)
  let U := {z : Ambient | 0 < c z}
  have hc : ContDiffOn ℝ ∞ c U := by
    dsimp only [c]
    fun_prop
  have ha : ContDiffOn ℝ ∞ (fun z => Real.sqrt (c z)) U :=
    hc.sqrt (fun z hz => (show 0 < c z from hz).ne')
  change ContDiffOn ℝ ∞ (fun z : Ambient =>
    ((Real.sqrt (c z) * z.1.1, c z * z.1.2.1, z.1.2.2), Real.sqrt (c z) * z.2)) U
  fun_prop

/-- On the monotone positive-scale branch, the inverse R1 coordinates
recover the full ambient point. -/
theorem r1Coords_left_inv (s ε : ℝ) (he : ε ^ 2 = 1) (z : Ambient)
    (hscale : 0 < ε * (z.1.2.1 - s)) (hmono : 0 < ε * (2 * z.1.2.1 - s)) :
    r1CoordsInv s ε (r1Coords s ε z) = z := by
  rcases z with ⟨⟨x, y, t⟩, w⟩
  change 0 < ε * (y - s) at hscale
  change 0 < ε * (2 * y - s) at hmono
  have hd : s ^ 2 + 4 * ε * (ε * (y - s) * y) = (2 * y - s) ^ 2 := by
    linear_combination (4 * (y - s) * y) * he
  have hε : ε = 1 ∨ ε = -1 := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    simpa only [one_pow] using he
  have hy : (s + ε * Real.sqrt ((2 * y - s) ^ 2)) / 2 = y := by
    rw [Real.sqrt_sq_eq_abs]
    rcases hε with rfl | rfl
    · rw [one_mul] at hmono
      rw [abs_of_pos hmono]
      ring
    · rw [neg_one_mul] at hmono
      rw [abs_of_neg (neg_pos.mp hmono)]
      ring
  simp only [r1CoordsInv, r1InverseDepth, r1Coords, hd, hy, Prod.mk.injEq, and_true]
  constructor <;> field_simp [(Real.sqrt_pos.2 hscale).ne']

theorem smoothOn_r1CoordsInv (s ε : ℝ) :
    ContDiffOn ℝ ∞ (r1CoordsInv s ε)
      {z : Ambient | 0 < s ^ 2 + 4 * ε * z.1.2.1 ∧ 0 < ε * (r1InverseDepth s ε z.1.2.1 - s)} := by
  let U : Set Ambient :=
    {z | 0 < s ^ 2 + 4 * ε * z.1.2.1 ∧ 0 < ε * (r1InverseDepth s ε z.1.2.1 - s)}
  have hdisc : ContDiffOn ℝ ∞ (fun z : Ambient => s ^ 2 + 4 * ε * z.1.2.1) U := by fun_prop
  have hsqrt := hdisc.sqrt (fun _ hz => hz.1.ne')
  have hy : ContDiffOn ℝ ∞ (fun z : Ambient => r1InverseDepth s ε z.1.2.1) U := by
    unfold r1InverseDepth
    fun_prop
  have hc : ContDiffOn ℝ ∞ (fun z : Ambient => ε * (r1InverseDepth s ε z.1.2.1 - s)) U := by
    fun_prop
  have ha := hc.sqrt (fun _ hz => hz.2.ne')
  have ha₀ (z : Ambient) (hz : z ∈ U) :
      Real.sqrt (ε * (r1InverseDepth s ε z.1.2.1 - s)) ≠ 0 := (Real.sqrt_pos.2 hz.2).ne'
  change ContDiffOn ℝ ∞ (fun z : Ambient =>
    ((z.1.1 / Real.sqrt (ε * (r1InverseDepth s ε z.1.2.1 - s)),
      r1InverseDepth s ε z.1.2.1, z.1.2.2),
      z.2 / Real.sqrt (ε * (r1InverseDepth s ε z.1.2.1 - s)))) U
  fun_prop

/-- A signed R1 chart on the positive-scale monotone domain. At a nonzero
outer parameter the branch point lies in this domain for the sign opposite
to that of the outer parameter. -/
def r1Chart (s ε : ℝ) (he : ε ^ 2 = 1) :
    PartialDiffeomorph 𝓘(ℝ, Ambient) 𝓘(ℝ, Ambient) Ambient Ambient ∞ where
  toPartialEquiv :=
    { toFun := r1Coords s ε
      invFun := r1CoordsInv s ε
      source := {z | 0 < ε * (z.1.2.1 - s) ∧ 0 < ε * (2 * z.1.2.1 - s)}
      target := {z | 0 < s ^ 2 + 4 * ε * z.1.2.1 ∧ 0 < ε * (r1InverseDepth s ε z.1.2.1 - s)}
      map_source' := by
        intro z ⟨hc, hm⟩
        have hd : s ^ 2 + 4 * ε * (r1Coords s ε z).1.2.1 = (2 * z.1.2.1 - s) ^ 2 := by
          change s ^ 2 + 4 * ε * (ε * (z.1.2.1 - s) * z.1.2.1) = _
          linear_combination (4 * (z.1.2.1 - s) * z.1.2.1) * he
        have hdepth : r1InverseDepth s ε (r1Coords s ε z).1.2.1 = z.1.2.1 :=
          congrArg (fun w : Ambient => w.1.2.1) (r1Coords_left_inv s ε he z hc hm)
        exact ⟨hd ▸ sq_pos_of_ne_zero ((mul_ne_zero_iff.mp hm.ne').2), hdepth ▸ hc⟩
      map_target' := by
        intro z ⟨hd, hc⟩
        refine ⟨hc, ?_⟩
        change 0 < ε * (2 * r1InverseDepth s ε z.1.2.1 - s)
        have ht : ε * (2 * r1InverseDepth s ε z.1.2.1 - s) =
            Real.sqrt (s ^ 2 + 4 * ε * z.1.2.1) := by
          unfold r1InverseDepth
          linear_combination Real.sqrt (s ^ 2 + 4 * ε * z.1.2.1) * he
        exact ht ▸ Real.sqrt_pos.2 hd
      left_inv' := fun z hz => r1Coords_left_inv s ε he z hz.1 hz.2
      right_inv' := by
        rintro ⟨⟨x, y, t⟩, w⟩ ⟨hd, hc⟩
        change 0 < s ^ 2 + 4 * ε * y at hd
        change 0 < ε * (r1InverseDepth s ε y - s) at hc
        have hε : ε = 1 ∨ ε = -1 := sq_eq_sq_iff_eq_or_eq_neg.mp (by
          simpa only [one_pow] using he)
        have hd' := Real.sq_sqrt hd.le
        have hy : ε * (r1InverseDepth s ε y - s) * r1InverseDepth s ε y = y := by
          unfold r1InverseDepth
          rcases hε with rfl | rfl
          · linear_combination hd' / 4
          · linear_combination -hd' / 4
        simp only [r1Coords, r1CoordsInv, hy, Prod.mk.injEq, and_true]
        constructor <;> field_simp [(Real.sqrt_pos.2 hc).ne'] }
  open_source := by
    have hscale : Continuous (fun z : Ambient => ε * (z.1.2.1 - s)) := by fun_prop
    have hmono : Continuous (fun z : Ambient => ε * (2 * z.1.2.1 - s)) := by fun_prop
    exact (isOpen_lt continuous_const hscale).inter (isOpen_lt continuous_const hmono)
  open_target := by
    have hdisc : Continuous (fun z : Ambient => s ^ 2 + 4 * ε * z.1.2.1) := by fun_prop
    have hscale : Continuous (fun z : Ambient => ε * (r1InverseDepth s ε z.1.2.1 - s)) := by
      unfold r1InverseDepth
      fun_prop
    exact (isOpen_lt continuous_const hdisc).inter (isOpen_lt continuous_const hscale)
  contMDiffOn_toFun := by
    apply (smoothOn_r1Coords s ε).contMDiffOn.mono
    exact fun _ hz => hz.1
  contMDiffOn_invFun := (smoothOn_r1CoordsInv s ε).contMDiffOn

/-- The signed quadratic height of an ordinary branch event. -/
def r1Height (ε : ℝ) (z : ℝ × ℝ) : ℝ := ε * z.2 ^ 2

/-- The R1 coordinates send the central branch sheet to the signed
quadratic model at the same movie height. The normalized depth is the
indicated positive multiple of the original signed depth. -/
theorem r1Chart_lift (s ε t u : ℝ) (he : ε ^ 2 = 1)
    (hscale : 0 < ε * (u ^ 2 - s)) (hcore : u ^ 2 ≤ 1) :
    r1Chart s ε he (HeightGraph.lift MM7.relativeHeight s (t, u)) =
      HeightGraph.lift (r1Height ε) 0 (t, Real.sqrt (ε * (u ^ 2 - s)) * u) := by
  change r1Coords s ε (HeightGraph.lift MM7.relativeHeight s (t, u)) = _
  rw [MM7.relativeHeight_lift_eq s _ hcore]
  have hc := Real.sq_sqrt hscale.le
  simp only [r1Coords, HeightGraph.lift, HeightGraph.projection, r1Height, MM7.height,
    mul_pow, hc, Prod.mk.injEq, and_true]
  linear_combination (Real.sqrt (ε * (u ^ 2 - s)) * u ^ 3 * (u ^ 2 - s)) * he

/-- The triangular normal change in the R1 coordinates. Its diagonal
entries are the positive depth scale and its square. -/
def r1NormalGauge (s ε : ℝ) (z : Ambient) (n : ℝ × ℝ) : ℝ × ℝ :=
  let c := ε * (z.1.2.1 - s)
  (Real.sqrt c * (n.1 + n.2 * z.2 ^ 3), c * n.2)

/-- The signed R1 quadratic model retains the full defining map on the
central depth band via the explicitly ordered positive normal gauge. -/
theorem r1Normal_r1Coords (s ε : ℝ) (z : Ambient) (he : ε ^ 2 = 1)
    (hscale : 0 < ε * (z.1.2.1 - s)) (hcore : z.2 ^ 2 ≤ 1) :
    HeightGraph.normal (r1Height ε) 0 (r1Coords s ε z) =
      r1NormalGauge s ε z (HeightGraph.normal MM7.relativeHeight s z) := by
  rw [MM7.normal_relativeHeight_eq_on_core s z hcore]
  have hc := Real.sq_sqrt hscale.le
  simp only [r1Coords, r1NormalGauge, HeightGraph.normal, r1Height, MM7.height,
    mul_pow, hc, Prod.mk.injEq]
  constructor
  · linear_combination (Real.sqrt (ε * (z.1.2.1 - s)) * z.2 ^ 3 * (z.1.2.1 - s)) * he
  · ring

/-- The depth of the upper strip's single overpass. -/
def upperCrossingDepth (s t : ℝ) : ℝ :=
  Real.sqrt ((s + Real.sqrt (s ^ 2 + 4 * t)) / 2)

private theorem upperSquare_spec (s : ℝ) {t : ℝ} (ht : 0 < t) :
    let y := (s + Real.sqrt (s ^ 2 + 4 * t)) / 2
    0 < y ∧ 0 < y - s ∧ y ^ 2 - s * y = t := by
  have hd : 0 < s ^ 2 + 4 * t := by positivity
  have hsqrt := Real.sq_sqrt hd.le
  have hlarge : |s| < Real.sqrt (s ^ 2 + 4 * t) := by
    rw [Real.lt_sqrt (abs_nonneg s), sq_abs]
    linarith
  dsimp only
  refine ⟨by linarith [neg_abs_le s], by linarith [le_abs_self s], ?_⟩
  linear_combination hsqrt / 4

/-- The unique overpass on the upper strip varies smoothly with both
outer time and movie height. -/
theorem smoothOn_upperCrossingDepth :
    ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => upperCrossingDepth z.1 z.2) {z | 0 < z.2} := by
  let U : Set (ℝ × ℝ) := {z | 0 < z.2}
  have hd (z : ℝ × ℝ) (hz : z ∈ U) : z.1 ^ 2 + 4 * z.2 ≠ 0 := by
    have : 0 < z.2 := hz
    positivity
  have ha : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => Real.sqrt (z.1 ^ 2 + 4 * z.2)) U :=
    (show ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => z.1 ^ 2 + 4 * z.2) U by fun_prop).sqrt hd
  change ContDiffOn ℝ ∞ (fun z : ℝ × ℝ =>
    Real.sqrt ((z.1 + Real.sqrt (z.1 ^ 2 + 4 * z.2)) / 2)) U
  exact ((contDiffOn_fst.add ha).div_const 2).sqrt
    (fun z hz => (upperSquare_spec z.1 (show 0 < z.2 from hz)).1.ne')

/-- At a positive height in the active range there is exactly one crossing,
with the specified overpass and its opposite underpass. The cutoff does
not add an upper-strip crossing. -/
theorem upper_crossing_iff {s t : ℝ} (hs : s ≤ 1 / 4) (ht : 0 < t) (ht' : t ≤ 1 / 4)
    (u : ℝ) :
    (0 < u ∧ ExceptionalBranchMovies.strand MM7.relativeHeight s t u =
      ExceptionalBranchMovies.strand MM7.relativeHeight s t (-u)) ↔
      u = upperCrossingDepth s t := by
  let y := (s + Real.sqrt (s ^ 2 + 4 * t)) / 2
  obtain ⟨hy, hys, hq⟩ := upperSquare_spec s ht
  change 0 < y at hy
  change 0 < y - s at hys
  change y ^ 2 - s * y = t at hq
  have hy₁ : y < 1 := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ y + 1 - s by linarith)]
  have hp (hu : 0 < u) :
      ExceptionalBranchMovies.strand MM7.relativeHeight s t u =
          ExceptionalBranchMovies.strand MM7.relativeHeight s t (-u) ↔
        t = MM7.relativeHeight (s, u) := by
    simp only [ExceptionalBranchMovies.strand, MM7.even_relativeHeight, neg_sq, Prod.mk.injEq,
      true_and]
    constructor <;> intro h <;> nlinarith
  constructor
  · rintro ⟨hu, h⟩
    have he := (hp hu).mp h
    have hmem : (s, ((t, u), (t, -u))) ∈ HeightGraph.doublePoints MM7.relativeHeight :=
      (HeightGraph.mem_doublePoints_iff _ MM7.even_relativeHeight _).mpr
        ⟨by simp [HeightGraph.resolve, ProjectionBranch.coordinates, he], by linarith⟩
    have hcore := MM7.depth_sq_lt_one_of_doublePoint _ hmem hs ht'
    rw [MM7.relativeHeight_eq s u hcore.le, MM7.height] at he
    have hfactor : (u ^ 2 - y) * (u ^ 2 + y - s) = 0 := by
      linear_combination -he - hq
    have hplus : 0 < u ^ 2 + y - s := by linarith [sq_nonneg u]
    have hu₂ : u ^ 2 = y :=
      sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_right hplus.ne')
    change u = Real.sqrt y
    rw [← hu₂, Real.sqrt_sq hu.le]
  · rintro rfl
    have hroot : upperCrossingDepth s t ^ 2 = y := Real.sq_sqrt hy.le
    have hu : 0 < upperCrossingDepth s t := Real.sqrt_pos.2 hy
    refine ⟨hu, (hp hu).mpr ?_⟩
    rw [MM7.relativeHeight_eq _ _ (hroot.symm ▸ hy₁.le), MM7.height,
      show upperCrossingDepth s t ^ 4 = (upperCrossingDepth s t ^ 2) ^ 2 by ring, hroot, hq]

end ExoticS4.Movie.MM7Endpoints
