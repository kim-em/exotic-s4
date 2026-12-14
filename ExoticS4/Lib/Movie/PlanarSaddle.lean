/- A closed planar Morse saddle and its four physical ports (F l.582–598, 1272–1283). -/
module

public import ExoticS4.Lib.Movie.SaddleSeam
public import ExoticS4.Lib.Movie.SlabRealization
import TauCeti.Geometry.Manifold.SmoothEmbedding.LeftInverse

/-! # A planar saddle with two closing arcs -/

@[expose] public noncomputable section

namespace ExoticS4.Movie.MorseModel.PlanarSaddle

open Set
open scoped ContDiff Manifold

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- A planar height function with a saddle at `(0,0)`. Its levels near zero
are compact (F l.582–598). -/
def height (u : Domain) : ℝ := 4 * ((u.1 ^ 2 - 1) ^ 2 + u.2 ^ 2 - 1)

/-- Translate the closed saddle in the projection plane, at depth zero
(F l.1272–1279). -/
def graph (c : ℝ) (u : Domain) : SlabSpace E3 :=
  (height u, WithLp.toLp 2 ![c + u.1, u.2, 0])

/-- Both plane coordinates, translated by the centre of the saddle
(F l.582–598). -/
def plane (c : ℝ) (z : E3) : Domain := (z 0 - c, z 1)

/-- The graph is smoothly embedded even at the critical level
(F l.582–598). -/
theorem graph_isSmoothEmbedding (c : ℝ) :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, Domain) 𝓘(ℝ, SlabSpace E3) ∞ (graph c) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  have h₁ : ContDiff ℝ ∞ (fun u : Domain => ![c + u.1, u.2, 0]) := by
    refine contDiff_pi.mpr fun i => ?_
    fin_cases i
    · exact contDiff_const.add contDiff_fst
    · exact contDiff_snd
    · exact contDiff_const
  have h₂ : ContDiff ℝ ∞ (graph c) :=
    (show ContDiff ℝ ∞ height from by unfold height; fun_prop).prodMk
      (e.symm.contDiff.comp h₁)
  have h₃ : ContDiff ℝ ∞ (fun z : SlabSpace E3 => plane c z.2) :=
    (((EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ).contDiff.comp contDiff_snd).sub
      contDiff_const).prodMk ((EuclideanSpace.proj 1 : E3 →L[ℝ] ℝ).contDiff.comp contDiff_snd)
  exact h₂.contMDiff.isSmoothEmbedding_of_leftInverse (by simp) (h₃.of_le (by simp)).contMDiff
    (fun u => by simp [graph, plane])

/-- The full ordered defining map, also at nonzero normal offsets
(F l.1276–1279). -/
def normal (c : ℝ) (z : SlabSpace E3) : E2 :=
  WithLp.toLp 2 ![z.1 - height (plane c z.2), z.2 2]

/-- The full continued planar saddle
(F l.582–598, 1272–1279). -/
def continuation (c : ℝ) : SurfaceData (SlabSpace E3) :=
  ⟨{z | normal c z = 0}, normal c⟩

/-- The closed band has no other sheets (F l.582–598). -/
theorem mem_continuation_iff (c : ℝ) (z : SlabSpace E3) :
    z ∈ (continuation c).carrier ↔ z.1 = height (plane c z.2) ∧ z.2 2 = 0 := by
  simp [continuation, normal, ← WithLp.toLp_zero, sub_eq_zero]

/-- In the compact middle band, the entire saddle fits between the two
vertical lines at distance two from the centre (F l.582–598). -/
theorem abs_abscissa_lt_two {u : Domain} (h : height u ≤ 1) : |u.1| < 2 := by
  by_contra! h'
  have hsq : (2 : ℝ) ^ 2 ≤ u.1 ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (by norm_num) h' 2
  have : (3 : ℝ) ^ 2 ≤ (u.1 ^ 2 - 1) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 2
  unfold height at h
  nlinarith [sq_nonneg u.2]

/-- The only stationary point of the height on the continued band
(F l.582–598). -/
theorem gradient_eq_zero_in_band {u : Domain} (hu : height u ∈ Icc (-1 / 2) (1 / 2))
    (hx : u.1 * (u.1 ^ 2 - 1) = 0) (hy : u.2 = 0) : u = 0 := by
  have hlo := hu.1
  rw [height, hy] at hlo
  rcases mul_eq_zero.mp hx with h | h
  · exact Prod.ext h hy
  · norm_num [h] at hlo

/-- The saddle coordinates on the central strip `|x|<1`
(F l.582–598, 1272–1279). -/
def centralX (x : ℝ) : ℝ := x * Real.sqrt (2 - x ^ 2)

/-- The inverse central coordinate for `|u|<1`
(F l.582–598, 1272–1279). -/
def fromCentralX (u : ℝ) : ℝ := u / Real.sqrt (1 + Real.sqrt (1 - u ^ 2))

private theorem centralX_sq {x : ℝ} (hx : |x| < 1) :
    centralX x ^ 2 = x ^ 2 * (2 - x ^ 2) := by
  have h := sq_lt_sq.mpr (show |x| < |(1 : ℝ)| by simpa using hx)
  rw [centralX, mul_pow, Real.sq_sqrt (by linarith)]

private theorem fromCentralX_sq {u : ℝ} (hu : |u| < 1) :
    fromCentralX u ^ 2 = 1 - Real.sqrt (1 - u ^ 2) := by
  have hu' := sq_lt_sq.mpr (show |u| < |(1 : ℝ)| by simpa using hu)
  have hpos : 0 < 1 + Real.sqrt (1 - u ^ 2) :=
    add_pos_of_pos_of_nonneg zero_lt_one (Real.sqrt_nonneg _)
  rw [fromCentralX, div_pow, Real.sq_sqrt hpos.le, div_eq_iff (ne_of_gt hpos)]
  nlinarith [Real.sq_sqrt (show 0 ≤ 1 - u ^ 2 by linarith)]

private theorem fromCentralX_mem {u : ℝ} (hu : |u| < 1) : |fromCentralX u| < 1 := by
  rw [← abs_one (α := ℝ), ← sq_lt_sq]
  rw [fromCentralX_sq hu]
  have hu' := sq_lt_sq.mpr (show |u| < |(1 : ℝ)| by simpa using hu)
  have := Real.sqrt_pos.2 (show 0 < 1 - u ^ 2 by linarith)
  linarith

private theorem centralX_fromCentralX {u : ℝ} (hu : |u| < 1) :
    centralX (fromCentralX u) = u := by
  rw [centralX, fromCentralX_sq hu]
  have h : 2 - (1 - Real.sqrt (1 - u ^ 2)) = 1 + Real.sqrt (1 - u ^ 2) := by ring
  rw [h, fromCentralX, div_mul_cancel₀]
  positivity

private theorem fromCentralX_centralX {x : ℝ} (hx : |x| < 1) :
    fromCentralX (centralX x) = x := by
  have hxs := sq_lt_sq.mpr (show |x| < |(1 : ℝ)| by simpa using hx)
  have he : 1 - centralX x ^ 2 = (1 - x ^ 2) ^ 2 := by rw [centralX_sq hx]; ring
  rw [fromCentralX, he, Real.sqrt_sq (by linarith : 0 ≤ 1 - x ^ 2)]
  have h : 1 + (1 - x ^ 2) = 2 - x ^ 2 := by ring
  rw [h, centralX, mul_div_cancel_right₀]
  exact ne_of_gt (Real.sqrt_pos.2 (by linarith))

/-- Write the exact product saddle coordinates in the translated plane
(F l.582–598). -/
def coordinates (c : ℝ) (z : SlabSpace E3) : Ambient :=
  let x := centralX (plane c z.2).1
  let y := (plane c z.2).2
  (z.1, (2 * (y + x), 2 * (y - x)), z.2 2)

/-- Place the product saddle by the inverse spatial coordinate map
(F l.582–598). -/
def place (c : ℝ) (v : Ambient) : SlabSpace E3 :=
  (v.1, WithLp.toLp 2 ![c + fromCentralX ((v.2.1.1 - v.2.1.2) / 4),
    (v.2.1.1 + v.2.1.2) / 4, v.2.2])

/-- The local placement keeps height and depth and carries the four-port
square injectively into the central strip (F l.582–598). -/
private theorem coordinates_place (c : ℝ) (v : Ambient)
    (hv : |(v.2.1.1 - v.2.1.2) / 4| < 1) :
    coordinates c (place c v) = v := by
  simp only [coordinates, place, plane, PiLp.toLp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, add_sub_cancel_left, centralX_fromCentralX hv]
  exact Prod.ext rfl (Prod.ext (Prod.ext (by ring) (by ring)) rfl)

/-- The quadratic and closed saddle have the same two defining coordinates
on the entire padded central strip, including off the sheet (F l.1272–1279). -/
theorem normal_coordinates (c : ℝ) (z : SlabSpace E3) (hz : |(plane c z.2).1| < 1) :
    MorseModel.normal .saddle (coordinates c z) = normal c z := by
  apply PiLp.ext
  intro i
  fin_cases i
  · change z.1 - 2 * ((plane c z.2).2 + centralX (plane c z.2).1) *
        (2 * ((plane c z.2).2 - centralX (plane c z.2).1)) = z.1 - height (plane c z.2)
    unfold height
    linear_combination 4 * centralX_sq hz
  · rfl

/-- The vertical vector has constant nonzero phase on every noncritical
level. It supplies zero blackboard framing correction (F l.1276–1279). -/
theorem normal_vertical (c : ℝ) {t : ℝ} {z : E3} (hz : (t, z) ∈ (continuation c).carrier) (n : ℝ) :
    normal c (t, z + EuclideanSpace.single 2 n) = WithLp.toLp 2 ![0, n] := by
  obtain ⟨ht, hd⟩ := (mem_continuation_iff c (t, z)).mp hz
  change t = height (plane c z) at ht
  change z 2 = 0 at hd
  simp [normal, plane, EuclideanSpace.single, ht, hd]


/-- Label the four moving ports by the two axes of the product saddle
(F l.582–598). -/
def portAt (s : ℝ) : Fin 2 ⊕ Fin 2 → Ambient :=
  Sum.elim (fun i => saddleFromX s (portSign i) 0 0)
    (fun j => saddleFromY s (portSign j) 0 0)

/-- The first central coordinate of the port with positive abscissa
(F l.582–598). -/
def portU (s : ℝ) : ℝ := (1 - s) / 4

/-- The positive ordinate of the two ports at positive abscissa
(F l.582–598). -/
def portV (s : ℝ) : ℝ := (1 + s) / 4

/-- The radius of the level circle in the exterior coordinates
`(x²-1,y)` (F l.582–598). -/
def radius (s : ℝ) : ℝ := Real.sqrt (1 + s / 4)

/-- The first exterior coordinate on the lateral cuts (F l.582–598). -/
def portW (s : ℝ) : ℝ := -Real.sqrt (1 - portU s ^ 2)

private theorem portU_pos {s : ℝ} (hs : |s| < 1) : 0 < portU s := by
  linarith [(abs_lt.mp hs).2, show portU s = (1 - s) / 4 from rfl]

private theorem portV_pos {s : ℝ} (hs : |s| < 1) : 0 < portV s := by
  linarith [(abs_lt.mp hs).1, show portV s = (1 + s) / 4 from rfl]

private theorem portU_abs_lt_one {s : ℝ} (hs : |s| < 1) : |portU s| < 1 := by
  rw [abs_of_pos (portU_pos hs)]
  linarith [(abs_lt.mp hs).1, show portU s = (1 - s) / 4 from rfl]

private theorem radius_pos {s : ℝ} (hs : |s| < 1) : 0 < radius s :=
  Real.sqrt_pos.2 (by linarith [(abs_lt.mp hs).1])

private theorem portW_gt_neg_one {s : ℝ} (hs : |s| < 1) : -1 < portW s := by
  rw [portW, neg_lt_neg_iff]
  apply (Real.sqrt_lt' zero_lt_one).2
  nlinarith [sq_pos_of_pos (portU_pos hs)]

private theorem portW_circle {s : ℝ} (hs : |s| < 1) :
    portW s ^ 2 + portV s ^ 2 = radius s ^ 2 := by
  have hu := sq_lt_sq.mpr (show |portU s| < |(1 : ℝ)| by simpa using portU_abs_lt_one hs)
  rw [portW, neg_sq, Real.sq_sqrt (by linarith), radius,
    Real.sq_sqrt (by linarith [(abs_lt.mp hs).1])]
  unfold portU portV
  ring

private theorem radius_add_portW_pos {s : ℝ} (hs : |s| < 1) :
    0 < radius s + portW s := by
  have hsq : portW s ^ 2 < radius s ^ 2 := by
    linarith [portW_circle hs, sq_pos_of_pos (portV_pos hs)]
  have hw := sq_lt_sq.mp hsq
  rw [abs_of_pos (radius_pos hs)] at hw
  linarith [(neg_abs_le (portW s)).trans_lt' (neg_lt_neg hw)]

/-- Stereographic parameter on a circle, with the omitted point at
`(-r,0)` (F l.582–598). -/
def circlePoint (r j : ℝ) : Domain :=
  (r * (1 - j ^ 2) / (1 + j ^ 2), 2 * r * j / (1 + j ^ 2))

private theorem circlePoint_sq (r j : ℝ) :
    (circlePoint r j).1 ^ 2 + (circlePoint r j).2 ^ 2 = r ^ 2 := by
  unfold circlePoint
  dsimp only
  have h : (1 + j ^ 2 : ℝ) ≠ 0 := by positivity
  field_simp
  ring

private theorem circlePoint_inverse {r w v : ℝ} (h : w ^ 2 + v ^ 2 = r ^ 2)
    (hrw : 0 < r + w) : circlePoint r (v / (r + w)) = (w, v) := by
  have hd : (1 + (v / (r + w)) ^ 2 : ℝ) ≠ 0 := by positivity
  apply Prod.ext
  · change r * (1 - (v / (r + w)) ^ 2) / (1 + (v / (r + w)) ^ 2) = w
    field_simp
    linear_combination -(r + w) * h
  · change 2 * r * (v / (r + w)) / (1 + (v / (r + w)) ^ 2) = v
    field_simp
    linear_combination -v * h

/-- The upper endpoint of the normalized parameter of either closing arc
(F l.582–598). -/
def portParameter (s : ℝ) : ℝ := portV s / (radius s + portW s)

private theorem portParameter_pos {s : ℝ} (hs : |s| < 1) : 0 < portParameter s :=
  div_pos (portV_pos hs) (radius_add_portW_pos hs)

private theorem circlePoint_port {s : ℝ} (hs : |s| < 1) :
    circlePoint (radius s) (portParameter s) = (portW s, portV s) :=
  circlePoint_inverse (portW_circle hs) (radius_add_portW_pos hs)

private theorem circlePoint_neg_port {s : ℝ} (hs : |s| < 1) :
    circlePoint (radius s) (-portParameter s) = (portW s, -portV s) := by
  have h := circlePoint_port hs
  unfold circlePoint at h ⊢
  rcases Prod.mk.inj h with ⟨h₁, h₂⟩
  simp only [neg_sq, mul_neg, neg_div, h₁, h₂]

private theorem circlePoint_fst_ge_iff {r j a : ℝ} (hr : 0 < r) :
    (circlePoint r a).1 ≤ (circlePoint r j).1 ↔ |j| ≤ |a| := by
  have ha : 0 < 1 + a ^ 2 := by positivity
  have hj : 0 < 1 + j ^ 2 := by positivity
  change r * (1 - a ^ 2) / (1 + a ^ 2) ≤ r * (1 - j ^ 2) / (1 + j ^ 2) ↔ _
  rw [div_le_div_iff₀ ha hj, ← sq_le_sq, ← sub_nonneg]
  have he : r * (1 - j ^ 2) * (1 + a ^ 2) - r * (1 - a ^ 2) * (1 + j ^ 2) =
      (2 * r) * (a ^ 2 - j ^ 2) := by ring
  rw [he, mul_nonneg_iff_of_pos_left (by positivity), sub_nonneg]

/-- The regular exterior arc on the side indexed by `i`. The variable `q`
runs from `-1` to `1`. The ordered normal offsets are `n` and `z`
(F l.582–598, 1272–1279). -/
def exteriorFrom (c : ℝ) (i : Fin 2) (s q n z : ℝ) : SlabSpace E3 :=
  let v := circlePoint (radius (s - n)) (q * portParameter (s - n))
  (s, WithLp.toLp 2 ![c + portSign i * Real.sqrt (1 + v.1), v.2, z])

private theorem exteriorFst_ge_portW {s q : ℝ} (hs : |s| < 1) (hq : |q| ≤ 1) :
    portW s ≤ (circlePoint (radius s) (q * portParameter s)).1 := by
  have hh : |q * portParameter s| ≤ |portParameter s| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hq
  simpa only [circlePoint_port hs] using (circlePoint_fst_ge_iff (radius_pos hs)).mpr hh

/-- The exterior coordinates recover both original normal offsets in the
padded regular band (F l.582–598, 1276–1279). -/
theorem normal_exteriorFrom (c : ℝ) (i : Fin 2) {s q n z : ℝ}
    (hs : |s - n| < 1) (hq : |q| ≤ 1) :
    normal c (exteriorFrom c i s q n z) = WithLp.toLp 2 ![n, z] := by
  let v := circlePoint (radius (s - n)) (q * portParameter (s - n))
  have hv : 0 ≤ 1 + v.1 :=
    le_of_lt (by linarith [portW_gt_neg_one hs, exteriorFst_ge_portW hs hq])
  have hi : portSign i ^ 2 = 1 := by fin_cases i <;> norm_num [portSign]
  have hc := circlePoint_sq (radius (s - n)) (q * portParameter (s - n))
  change v.1 ^ 2 + v.2 ^ 2 = radius (s - n) ^ 2 at hc
  rw [radius, Real.sq_sqrt (by linarith [(abs_lt.mp hs).1])] at hc
  apply PiLp.ext
  intro j
  fin_cases j
  · change s - 4 * (((c + portSign i * Real.sqrt (1 + v.1) - c) ^ 2 - 1) ^ 2 +
        v.2 ^ 2 - 1) = n
    rw [add_sub_cancel_left, mul_pow, hi, one_mul, Real.sq_sqrt hv, add_sub_cancel_left]
    linarith
  · rfl


/-- The exterior chart is a smooth continuation in height and both
normal coordinates, also at the ports. Its domain is the part with
positive radicands and nonzero stereographic denominator (F l.582–598). -/
theorem exteriorFrom_smooth (c : ℝ) (i : Fin 2) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ × ℝ =>
      exteriorFrom c i p.1 p.2.1 p.2.2.1 p.2.2.2)
      {p | let s := p.1 - p.2.2.1
           |s| < 1 ∧ 0 < 1 + (circlePoint (radius s) (p.2.1 * portParameter s)).1} := by
  let Q : Set (ℝ × ℝ × ℝ × ℝ) := {p | let s := p.1 - p.2.2.1
    |s| < 1 ∧ 0 < 1 + (circlePoint (radius s) (p.2.1 * portParameter s)).1}
  let s (p : ℝ × ℝ × ℝ × ℝ) := p.1 - p.2.2.1
  have hs : ContDiffOn ℝ ∞ s Q := by unfold s; fun_prop
  have hR : ContDiffOn ℝ ∞ (fun p => radius (s p)) Q :=
    (contDiffOn_const.add (hs.div_const 4)).sqrt
      (fun p hp => ne_of_gt (by linarith [(abs_lt.mp hp.1).1]))
  have hU : ContDiffOn ℝ ∞ (fun p => portU (s p)) Q :=
    (contDiffOn_const.sub hs).div_const 4
  have hW : ContDiffOn ℝ ∞ (fun p => portW (s p)) Q :=
    ((contDiffOn_const.sub (hU.pow 2)).sqrt (fun p hp => by
      have h := sq_lt_sq.mpr (show |portU (s p)| < |(1 : ℝ)| by
        simpa using portU_abs_lt_one hp.1)
      exact ne_of_gt (by linarith))).neg
  have hA : ContDiffOn ℝ ∞ (fun p => portParameter (s p)) Q := by
    unfold portParameter portV
    apply ContDiffOn.div
    · unfold s
      fun_prop
    · exact hR.add hW
    · exact fun _ hp => (radius_add_portW_pos hp.1).ne'
  let j (p : ℝ × ℝ × ℝ × ℝ) := p.2.1 * portParameter (s p)
  have hj : ContDiffOn ℝ ∞ j Q :=
    (show ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ × ℝ => p.2.1) Q from by fun_prop).mul hA
  have hd : ContDiffOn ℝ ∞ (fun p => 1 + j p ^ 2) Q := contDiffOn_const.add (hj.pow 2)
  have hf : ContDiffOn ℝ ∞ (fun p => (circlePoint (radius (s p)) (j p)).1) Q :=
    (hR.mul (contDiffOn_const.sub (hj.pow 2))).div hd (fun _ _ => by positivity)
  have hg : ContDiffOn ℝ ∞ (fun p => (circlePoint (radius (s p)) (j p)).2) Q :=
    ((contDiffOn_const.mul hR).mul hj).div hd (fun _ _ => by positivity)
  have hx : ContDiffOn ℝ ∞
      (fun p => c + portSign i * Real.sqrt (1 + (circlePoint (radius (s p)) (j p)).1)) Q :=
    contDiffOn_const.add (contDiffOn_const.mul
      ((contDiffOn_const.add hf).sqrt fun _ hp => hp.2.ne'))
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  refine contDiffOn_fst.prodMk (e.symm.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun b => ?_))
  fin_cases b
  · exact hx
  · exact hg
  · change ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ × ℝ => p.2.2.2) Q
    fun_prop

private theorem fromCentralX_neg (u : ℝ) : fromCentralX (-u) = -fromCentralX u := by
  simp [fromCentralX, neg_div]

private theorem fromCentralX_eq_sqrt_portW {s : ℝ} (hs : |s| < 1) :
    fromCentralX (portU s) = Real.sqrt (1 + portW s) := by
  rw [portW, ← sub_eq_add_neg, ← fromCentralX_sq (portU_abs_lt_one hs)]
  exact (Real.sqrt_sq (div_nonneg (portU_pos hs).le (Real.sqrt_nonneg _))).symm

/-- The incoming port of a local strand is the endpoint of the corresponding
exterior arc, in the actual plane coordinates (F l.582–598). -/
theorem exteriorFrom_x_port (c : ℝ) (i : Fin 2) {s : ℝ} (hs : |s| < 1) :
    exteriorFrom c i s (portSign i) 0 0 = place c (portAt s (Sum.inl i)) := by
  have h₁ : (1 - s) / 4 = portU s := rfl
  have h₂ : (1 + s) / 4 = portV s := rfl
  have he : (-1 + s) / 4 = -portU s := by unfold portU; ring
  have hf : (-1 + -s) / 4 = -portV s := by unfold portV; ring
  fin_cases i <;>
    simp [exteriorFrom, portAt, portSign, saddleFromX, place, circlePoint_port hs,
      circlePoint_neg_port hs, div_neg, h₁, h₂, he, hf, fromCentralX_neg,
      fromCentralX_eq_sqrt_portW hs]

/-- The outgoing local port with the opposite sign is the other endpoint of
that same exterior arc. No permutation of the physical ports is omitted
(F l.582–598). -/
theorem exteriorFrom_y_port (c : ℝ) (i : Fin 2) {s : ℝ} (hs : |s| < 1) :
    exteriorFrom c i s (-portSign i) 0 0 =
      place c (portAt s (Sum.inr (saddlePairing false i))) := by
  have h₁ : (-s + 1) / 4 = portU s := by unfold portU; ring
  have h₂ : (-s + -1) / 4 = -portV s := by unfold portV; ring
  have he : (s - 1) / 4 = -portU s := by unfold portU; ring
  have hf : (s + 1) / 4 = portV s := by unfold portV; ring
  fin_cases i <;>
    simp [exteriorFrom, portAt, portSign, saddleFromY, place, circlePoint_port hs,
      circlePoint_neg_port hs, div_neg, saddlePairing, h₁, h₂, he, hf,
      fromCentralX_neg, fromCentralX_eq_sqrt_portW hs]

/-- The two parametrized arcs exhaust the part of a regular level exterior
to the four-port square (F l.582–598). -/
theorem exteriorFrom_iff (c : ℝ) {s : ℝ} (hs : |s| < 1) (z : E3) :
    (∃ i : Fin 2, ∃ q : ℝ, |q| ≤ 1 ∧ exteriorFrom c i s q 0 0 = (s, z)) ↔
      (s, z) ∈ (continuation c).carrier ∧ portW s ≤ (plane c z).1 ^ 2 - 1 := by
  constructor
  · rintro ⟨i, q, hq, h⟩
    have hh : |s - 0| < 1 := by simpa using hs
    refine ⟨?_, ?_⟩
    · change normal c (s, z) = 0
      rw [← h, normal_exteriorFrom c i hh hq]
      apply PiLp.ext
      intro b
      fin_cases b <;> rfl
    · let v := circlePoint (radius s) (q * portParameter s)
      have he := exteriorFst_ge_portW hs hq
      have hv : 0 ≤ 1 + v.1 := le_of_lt (by linarith [portW_gt_neg_one hs])
      have hi : portSign i ^ 2 = 1 := by fin_cases i <;> norm_num [portSign]
      rw [← (show (exteriorFrom c i s q 0 0).2 = z from congrArg Prod.snd h)]
      have hd : ((plane c (exteriorFrom c i s q 0 0).2).1 ^ 2 - 1) = v.1 := by
        simp only [exteriorFrom, sub_zero, plane, PiLp.toLp_apply, Matrix.cons_val_zero,
          add_sub_cancel_left, mul_pow, hi, one_mul, v, Real.sq_sqrt hv]
      rw [hd]
      exact he
  · rintro ⟨hz, hw⟩
    let x := (plane c z).1
    let y := (plane c z).2
    let w := x ^ 2 - 1
    have hwpos : -1 < w := (portW_gt_neg_one hs).trans_le hw
    have hx : x ≠ 0 := fun hh => by simp [w, hh] at hwpos
    have hR : 0 < radius s + w := (radius_add_portW_pos hs).trans_le (add_le_add_right hw _)
    let j := y / (radius s + w)
    obtain ⟨ht, hz⟩ := (mem_continuation_iff c (s, z)).mp hz
    have hc : w ^ 2 + y ^ 2 = radius s ^ 2 := by
      change s = 4 * (w ^ 2 + y ^ 2 - 1) at ht
      rw [radius, Real.sq_sqrt (by linarith [(abs_lt.mp hs).1])]
      linarith
    have hcircle : circlePoint (radius s) j = (w, y) := circlePoint_inverse hc hR
    have hj : |j| ≤ |portParameter s| :=
      (circlePoint_fst_ge_iff (radius_pos hs)).mp
        (by rw [hcircle, circlePoint_port hs]; exact hw)
    let q := j / portParameter s
    have hq : |q| ≤ 1 := by
      rw [abs_div, div_le_one₀ (abs_pos.2 (portParameter_pos hs).ne')]
      exact hj
    have hqa : q * portParameter s = j := div_mul_cancel₀ _ (portParameter_pos hs).ne'
    obtain ⟨i, hi⟩ : ∃ i : Fin 2, portSign i * Real.sqrt (1 + w) = x := by
      have he : 1 + w = x ^ 2 := by dsimp [w]; ring
      rcases lt_or_gt_of_ne hx with h | h
      · exact ⟨1, by simp [he, Real.sqrt_sq_eq_abs, abs_of_neg h, portSign]⟩
      · exact ⟨0, by simp [he, Real.sqrt_sq_eq_abs, abs_of_pos h, portSign]⟩
    refine ⟨i, q, hq, Prod.ext rfl ?_⟩
    apply PiLp.ext
    intro b
    fin_cases b
    · simp [exteriorFrom, hqa, hcircle, hi, x, plane]
    · simp [exteriorFrom, hqa, hcircle, y, plane]
    · exact hz.symm


private theorem place_coordinates (c : ℝ) (z : SlabSpace E3) (hz : |(plane c z.2).1| < 1) :
    place c (coordinates c z) = z := by
  let x := (plane c z.2).1
  let y := (plane c z.2).2
  have hx : (2 * (y + centralX x) - 2 * (y - centralX x)) / 4 = centralX x := by ring
  have hy : (2 * (y + centralX x) + 2 * (y - centralX x)) / 4 = y := by ring
  refine Prod.ext rfl (PiLp.ext fun i => ?_)
  fin_cases i
  · change c + fromCentralX ((2 * (y + centralX x) - 2 * (y - centralX x)) / 4) = z.2 0
    rw [hx, fromCentralX_centralX hz]
    dsimp [x, plane]
    ring
  · exact hy
  · rfl

private theorem portW_neg {s : ℝ} (hs : |s| < 1) : portW s < 0 := by
  have h := sq_lt_sq.mpr (show |portU s| < |(1 : ℝ)| by simpa using portU_abs_lt_one hs)
  exact neg_lt_zero.mpr (Real.sqrt_pos.2 (by linarith))

private theorem central_square_iff (c : ℝ) {s : ℝ} (hs : |s| < 1)
    {z : E3} (hz : |(plane c z).1| < 1) (h : (s, z) ∈ (continuation c).carrier) :
    (coordinates c (s, z)).2.1 ∈ saddleSquare ↔ (plane c z).1 ^ 2 - 1 ≤ portW s := by
  let x := (plane c z).1
  let y := (plane c z).2
  let u := centralX x
  let w := x ^ 2 - 1
  have hw : w < 0 := by
    have hxs := sq_lt_sq.mpr (show |x| < |(1 : ℝ)| by simpa using hz)
    dsimp [w]
    linarith
  have hwu : w ^ 2 = 1 - u ^ 2 := by dsimp [w, u]; rw [centralX_sq hz]; ring
  have hwp : portW s ^ 2 = 1 - portU s ^ 2 := by
    have hp := sq_lt_sq.mpr (show |portU s| < |(1 : ℝ)| by simpa using portU_abs_lt_one hs)
    rw [portW, neg_sq, Real.sq_sqrt (by linarith)]
  have hcut : w ≤ portW s ↔ |u| ≤ portU s := by
    rw [← neg_le_neg_iff, ← abs_of_neg (portW_neg hs), ← abs_of_neg hw, ← sq_le_sq, hwp, hwu,
      ← abs_of_pos (portU_pos hs), ← sq_le_sq, sq_abs]
    constructor <;> intro h <;> linarith
  obtain ⟨ht, _⟩ := (mem_continuation_iff c (s, z)).mp h
  change s = 4 * (w ^ 2 + y ^ 2 - 1) at ht
  have hyu : |y| ^ 2 - |u| ^ 2 = s / 4 := by rw [sq_abs, sq_abs]; linarith
  have hpu : portV s ^ 2 - portU s ^ 2 = s / 4 := by unfold portV portU; ring
  have hsquare : (coordinates c (s, z)).2.1 ∈ saddleSquare ↔ |y| + |u| ≤ 1 / 2 := by
    change (2 * (y + u), 2 * (y - u)) ∈ Icc (-1, -1) (1, 1) ↔ _
    simp only [mem_Icc, Prod.le_def]
    constructor
    · rintro ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩
      rcases le_or_gt 0 y with hy | hy <;> rcases le_or_gt 0 u with hu | hu <;>
        simp only [abs_of_nonneg, abs_of_neg, hy, hu] <;> linarith
    · intro h
      rcases le_or_gt 0 y with hy | hy <;> rcases le_or_gt 0 u with hu | hu <;>
        simp only [abs_of_nonneg, abs_of_neg, hy, hu] at h <;>
        constructor <;> constructor <;> linarith
  rw [hsquare, hcut]
  have hsum : portU s + portV s = 1 / 2 := by unfold portU portV; ring
  constructor
  · intro hsum'
    by_contra! hu
    have hu2 : portU s ^ 2 < |u| ^ 2 := pow_lt_pow_left₀ hu (portU_pos hs).le two_ne_zero
    have hy2 : portV s ^ 2 < |y| ^ 2 := by linarith
    have hy : portV s < |y| := by
      simpa only [abs_abs, abs_of_pos (portV_pos hs)] using sq_lt_sq.mp hy2
    linarith
  · intro hu
    have hu2 : |u| ^ 2 ≤ portU s ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hu 2
    have hy2 : |y| ^ 2 ≤ portV s ^ 2 := by linarith
    have hy : |y| ≤ portV s := by
      simpa only [abs_abs, abs_of_pos (portV_pos hs)] using sq_le_sq.mp hy2
    linarith

/-- The interior of each level is exactly the image of the square-cut
product saddle. The common restriction with the exterior arcs is the
lateral cut determined by `portW` (F l.582–598). -/
theorem place_core_iff (c : ℝ) {s : ℝ} (hs : |s| < 1) (z : E3) :
    (s, z) ∈ place c '' (trace .saddle saddleSquare s s).carrier ↔
      (s, z) ∈ (continuation c).carrier ∧ (plane c z).1 ^ 2 - 1 ≤ portW s := by
  constructor
  · rintro ⟨v, hv, he⟩
    have hv' := hv
    change v.1 ∈ Icc s s ∧ v.2.1 ∈ saddleSquare ∧ MorseModel.normal .saddle v = 0 at hv'
    let u := (v.2.1.1 - v.2.1.2) / 4
    have hsq := hv'.2.1
    change (-1 ≤ v.2.1.1 ∧ -1 ≤ v.2.1.2) ∧ (v.2.1.1 ≤ 1 ∧ v.2.1.2 ≤ 1) at hsq
    have hu : |u| < 1 := abs_lt.mpr ⟨by dsimp [u]; linarith [hsq.1.1, hsq.2.2],
      by dsimp [u]; linarith [hsq.1.2, hsq.2.1]⟩
    have hx : |(plane c (place c v).2).1| < 1 := by
      simpa [plane, place, u] using fromCentralX_mem hu
    have hcv : coordinates c (place c v) = v := coordinates_place c v hu
    rw [he] at hx hcv
    have hz : (s, z) ∈ (continuation c).carrier := by
      change normal c (s, z) = 0
      rw [← normal_coordinates c (s, z) hx, hcv]
      exact hv'.2.2
    exact ⟨hz, (central_square_iff c hs hx hz).mp (hcv.symm ▸ hv'.2.1)⟩
  · rintro ⟨hz, hw⟩
    have hx : |(plane c z).1| < 1 := by
      rw [← abs_one (α := ℝ), ← sq_lt_sq]
      linarith [portW_neg hs]
    refine ⟨coordinates c (s, z), ⟨⟨le_rfl, le_rfl⟩, (central_square_iff c hs hx hz).mpr hw,
      (normal_coordinates c (s, z) hx).trans hz⟩, place_coordinates c (s, z) hx⟩

/-- The actual closed spatial slice is the four-port square together with its
two regular exterior arcs. At both ends the local part is the exact
frozen saddle seam (F l.582–598, 1272–1279). -/
theorem continuation_slice (c : ℝ) {s : ℝ} (hs : |s| < 1) (z : E3) :
    (s, z) ∈ (continuation c).carrier ↔
      (s, z) ∈ place c '' (trace .saddle saddleSquare s s).carrier ∨
        ∃ i : Fin 2, ∃ q : ℝ, |q| ≤ 1 ∧ exteriorFrom c i s q 0 0 = (s, z) := by
  rw [place_core_iff c hs, exteriorFrom_iff c hs]
  exact ⟨fun h => (le_total _ _).elim (fun h' => Or.inl ⟨h, h'⟩)
    (fun h' => Or.inr ⟨h, h'⟩), fun h => h.elim And.left And.left⟩


section TimeReversal

/-- Reverse the height in the same spatial projection (F l.582–598). -/
def reverseHeight (z : SlabSpace E3) : SlabSpace E3 := (-z.1, z.2)

private theorem reverseHeight_involutive : Function.Involutive reverseHeight :=
  fun _ => Prod.ext (neg_neg _) rfl

/-- The quarter turn of the plane accompanies height reversal in the product
saddle coordinates (F l.582–598). -/
def toMerge (v : Ambient) : Ambient := (-v.1, (-v.2.1.2, v.2.1.1), v.2.2)
private def fromMerge (v : Ambient) : Ambient := (-v.1, (v.2.1.2, -v.2.1.1), v.2.2)

private theorem toMerge_fromMerge (v : Ambient) : toMerge (fromMerge v) = v :=
  Prod.ext (neg_neg _) (Prod.ext (Prod.ext (neg_neg _) rfl) rfl)

private theorem fromMerge_toMerge (v : Ambient) : fromMerge (toMerge v) = v :=
  Prod.ext (neg_neg _) (Prod.ext (Prod.ext rfl (neg_neg _)) rfl)

private theorem toMerge_mem {s : ℝ} (v : Ambient) :
    toMerge v ∈ (trace .saddle saddleSquare (-s) (-s)).carrier ↔
      v ∈ (trace .saddle saddleSquare s s).carrier := by
  simp only [trace, mem_ofPred_eq, Icc_self, mem_singleton_iff, toMerge,
    saddleSquare, mem_Icc, Prod.le_def, MorseModel.normal_eq_zero_iff, MorseModel.height,
    neg_mul, neg_eq_iff_eq_neg, neg_neg]
  constructor <;> rintro ⟨ht, ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩, h, hz⟩ <;>
    refine ⟨ht, ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, ?_, hz⟩ <;>
      linarith [mul_comm v.2.1.1 v.2.1.2]

/-- For the reversed time direction rotate the model's planar coordinates
by a quarter turn so the incoming and outgoing labels again have the
orientation of `saddleBoundary` (F l.582–598). -/
def orientedPlace (split : Bool) (c : ℝ) (v : Ambient) : SlabSpace E3 :=
  if split then reverseHeight (place c (toMerge v)) else place c v

/-- The ordered continuation for either direction of the planar saddle
(F l.582–598, 1276–1279). -/
def orientedContinuation (split : Bool) (c : ℝ) : SurfaceData (SlabSpace E3) :=
  if split then
    ⟨{z | reverseHeight z ∈ (continuation c).carrier},
      fun z => WithLp.toLp 2 ![z.1 + height (plane c z.2), z.2 2]⟩
  else continuation c

private theorem normal_place (c : ℝ) (v : Ambient)
    (h : |(v.2.1.1 - v.2.1.2) / 4| < 1) :
    normal c (place c v) = MorseModel.normal .saddle v := by
  have hx : |(plane c (place c v).2).1| < 1 := by
    simpa [plane, place] using fromCentralX_mem h
  rw [← normal_coordinates c (place c v) hx, coordinates_place c v h]

/-- The oriented placement preserves the full defining map on an open
neighborhood of the square, including both normal offsets
(F l.582–598, 1276–1279). -/
theorem oriented_normal_place (split : Bool) (c : ℝ) (v : Ambient)
    (h : |v.2.1.1| + |v.2.1.2| < 4) :
    (orientedContinuation split c).f (orientedPlace split c v) = MorseModel.normal .saddle v := by
  cases split
  · exact normal_place c v (by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), div_lt_iff₀ (by norm_num)]
      linarith [abs_sub v.2.1.1 v.2.1.2])
  · have hv : |((toMerge v).2.1.1 - (toMerge v).2.1.2) / 4| < 1 := by
      change |(-v.2.1.2 - v.2.1.1) / 4| < 1
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), div_lt_iff₀ (by norm_num)]
      linarith [abs_sub (-v.2.1.2) v.2.1.1, abs_neg v.2.1.2]
    have h₀ := congrArg (fun n : E2 => n 0) (normal_place c (toMerge v) hv)
    have h₁ := congrArg (fun n : E2 => n 1) (normal_place c (toMerge v) hv)
    apply PiLp.ext
    intro j
    fin_cases j
    · change - -v.1 + height (plane c (place c (toMerge v)).2) =
        v.1 - v.2.1.1 * v.2.1.2
      change -v.1 - height (plane c (place c (toMerge v)).2) =
        -v.1 - (-v.2.1.2 * v.2.1.1) at h₀
      linear_combination -h₀
    · exact h₁

/-- Height reversal leaves the depth-zero graph in the same plane
(F l.582–598). -/
theorem oriented_mem_iff (split : Bool) (c : ℝ) (z : SlabSpace E3) :
    z ∈ (orientedContinuation split c).carrier ↔
      (if split then -z.1 else z.1) = height (plane c z.2) ∧ z.2 2 = 0 := by
  cases split <;> exact mem_continuation_iff c _

/-- The vertical normal has constant phase on both regular levels of
either oriented saddle, so the closed strands have zero blackboard
framing correction (F l.1276–1279). -/
theorem oriented_normal_vertical (split : Bool) (c : ℝ) {s : ℝ} {z : E3}
    (hz : (s, z) ∈ (orientedContinuation split c).carrier) (v : ℝ) :
    (orientedContinuation split c).f (s, z + EuclideanSpace.single 2 v) =
      WithLp.toLp 2 ![0, v] := by
  cases split
  · exact normal_vertical c hz v
  · obtain ⟨hh, hd⟩ := (oriented_mem_iff true c (s, z)).mp hz
    change -s = height (plane c z) at hh
    change z 2 = 0 at hd
    apply PiLp.ext
    intro i
    fin_cases i
    · have hp : plane c (z + EuclideanSpace.single 2 v) = plane c z := by
        simp [plane, EuclideanSpace.single]
      change s + height (plane c (z + EuclideanSpace.single 2 v)) = 0
      rw [hp, ← hh, add_neg_cancel]
    · change (z + EuclideanSpace.single (2 : Fin 3) v : E3) 2 = v
      simp [EuclideanSpace.single, hd]

/-- The arcs of the merge have the opposite matching at the two
time-reversed ports, and retain their two defining normal coordinates
(F l.582–598, 1276–1279). -/
def orientedExteriorFrom (split : Bool) (c : ℝ) (i : Fin 2) (s q n z : ℝ) : SlabSpace E3 :=
  if split then
    reverseHeight (exteriorFrom c (saddlePairing false i) (-s) q (-n) z)
  else exteriorFrom c i s q n z

/-- Both ordered normals on the exterior arcs agree after changing the
time direction (F l.1276–1279). -/
theorem oriented_normal_exteriorFrom (split : Bool) (c : ℝ) (i : Fin 2) {s q n z : ℝ}
    (hs : |s - n| < 1) (hq : |q| ≤ 1) :
    (orientedContinuation split c).f (orientedExteriorFrom split c i s q n z) =
      WithLp.toLp 2 ![n, z] := by
  cases split
  · exact normal_exteriorFrom c i hs hq
  · have hn : -s - -n = -(s - n) := by ring
    have hsn : |-s - -n| < 1 := by rwa [hn, abs_neg]
    have hh := normal_exteriorFrom c (saddlePairing false i) (z := z) hsn hq
    have h₀ := congrArg (fun v : E2 => v 0) hh
    have h₁ := congrArg (fun v : E2 => v 1) hh
    apply PiLp.ext
    intro j
    fin_cases j
    · change - -s + height (plane c (exteriorFrom c (saddlePairing false i) (-s) q (-n) z).2) = n
      change -s - height (plane c (exteriorFrom c (saddlePairing false i) (-s) q (-n) z).2) =
        -n at h₀
      linarith
    · exact h₁

private theorem toMerge_x_port (s : ℝ) (i : Fin 2) :
    toMerge (portAt s (Sum.inl i)) = portAt (-s) (Sum.inr i) := by
  fin_cases i <;> simp [toMerge, portAt, saddleFromX, saddleFromY, portSign, neg_div]

private theorem toMerge_y_port (s : ℝ) (i : Fin 2) :
    toMerge (portAt s (Sum.inr i)) = portAt (-s) (Sum.inl (saddlePairing false i)) := by
  fin_cases i <;>
    simp [toMerge, portAt, saddleFromX, saddleFromY, saddlePairing, portSign, div_neg, neg_div]

/-- The incoming port has the same label in the oriented saddle and its
exterior parametrization, in either time direction (F l.582–598). -/
theorem orientedExterior_x_port (split : Bool) (c : ℝ) (i : Fin 2) {s : ℝ} (hs : |s| < 1) :
    orientedExteriorFrom split c i s (portSign i) 0 0 =
      orientedPlace split c (portAt s (Sum.inl i)) := by
  cases split
  · exact exteriorFrom_x_port c i hs
  · have ht : |-s| < 1 := by simpa only [abs_neg] using hs
    have hi : -portSign (saddlePairing false i) = portSign i := by
      fin_cases i <;> norm_num [saddlePairing, portSign]
    have hpair : saddlePairing false (saddlePairing false i) = i := Equiv.swap_apply_self _ _ _
    simp only [orientedExteriorFrom, orientedPlace, ite_true, neg_zero, toMerge_x_port]
    rw [← hi, exteriorFrom_y_port _ _ ht, hpair]

/-- The outgoing port is matched to the opposite sign for the merge and the
same sign for the split (F l.582–598). -/
theorem orientedExterior_y_port (split : Bool) (c : ℝ) (i : Fin 2) {s : ℝ} (hs : |s| < 1) :
    orientedExteriorFrom split c i s (-portSign i) 0 0 =
      orientedPlace split c (portAt s (Sum.inr (saddlePairing split i))) := by
  cases split
  · exact exteriorFrom_y_port c i hs
  · have ht : |-s| < 1 := by simpa only [abs_neg] using hs
    have hi : portSign (saddlePairing false i) = -portSign i := by
      fin_cases i <;> norm_num [saddlePairing, portSign]
    simp only [orientedExteriorFrom, orientedPlace, ite_true, neg_zero]
    rw [show saddlePairing true i = i from rfl, toMerge_y_port, ← hi, exteriorFrom_x_port _ _ ht]


/-- A slice in either time direction consists exactly of the reoriented
square and the two reoriented closing arcs (F l.582–598). -/
theorem oriented_slice (split : Bool) (c : ℝ) {s : ℝ} (hs : |s| < 1) (z : E3) :
    (s, z) ∈ (orientedContinuation split c).carrier ↔
      (s, z) ∈ orientedPlace split c '' (trace .saddle saddleSquare s s).carrier ∨
        ∃ i : Fin 2, ∃ q : ℝ, |q| ≤ 1 ∧
          orientedExteriorFrom split c i s q 0 0 = (s, z) := by
  cases split
  · exact continuation_slice c hs z
  · have hs' : |-s| < 1 := by simpa only [abs_neg] using hs
    change (-s, z) ∈ (continuation c).carrier ↔ _
    rw [continuation_slice c hs']
    constructor
    · rintro (⟨v, hv, he⟩ | ⟨i, q, hq, he⟩)
      · refine Or.inl ⟨fromMerge v, (toMerge_mem (fromMerge v)).mp ?_, ?_⟩
        · rwa [toMerge_fromMerge]
        · change reverseHeight (place c (toMerge (fromMerge v))) = (s, z)
          rw [toMerge_fromMerge, he]
          exact Prod.ext (neg_neg _) rfl
      · have hi : saddlePairing false (saddlePairing false i) = i := Equiv.swap_apply_self _ _ _
        refine Or.inr ⟨saddlePairing false i, q, hq, ?_⟩
        change reverseHeight (exteriorFrom c (saddlePairing false (saddlePairing false i))
          (-s) q (-0) 0) = (s, z)
        rw [hi, neg_zero, he]
        exact Prod.ext (neg_neg _) rfl
    · rintro (⟨v, hv, he⟩ | ⟨i, q, hq, he⟩)
      · exact Or.inl ⟨toMerge v, (toMerge_mem v).mpr hv,
          (reverseHeight_involutive _).symm.trans (congrArg reverseHeight he)⟩
      · refine Or.inr ⟨saddlePairing false i, q, hq, ?_⟩
        change reverseHeight (exteriorFrom c (saddlePairing false i) (-s) q (-0) 0) = (s, z) at he
        rw [neg_zero] at he
        exact (reverseHeight_involutive _).symm.trans (congrArg reverseHeight he)

end TimeReversal

end ExoticS4.Movie.MorseModel.PlanarSaddle
