/- Fixed return arcs for upward braid Reidemeister III bands (F l.1272–1283). -/
module

public import ExoticS4.Lib.Movie.PlacedAntiparallelBigon
public import ExoticS4.Lib.Movie.R3MixedGroupedEvaluation

/-! # Closed placements of the upward braid Reidemeister III bands -/

@[expose] public noncomputable section

namespace ExoticS4.Movie.SmoothSphericalCrossings.BraidReidemeisterThree

open Set Filter
open scoped ContDiff Topology

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "I" => Icc (-1 / 16 : ℝ) (1 / 16)

/-- The three nested return circles have center at horizontal coordinate
three and meet the marked rows in positions minus one, zero and one
on their left arcs (F l.1272–1279). -/
def radiusSq (i : Fin 3) : ℝ := (4 - (i.val : ℝ)) ^ 2 + 1

/-- The left arc of the return circle at the indicated row
(F l.1272–1279). -/
def leftArc (i : Fin 3) (y : ℝ) : ℝ := 3 - Real.sqrt (radiusSq i - y ^ 2)

/-- On the marked rows the outer two strands exchange their physical
ranks and the middle one retains its rank (F l.1272–1279). -/
def rank (y : ℝ) : Equiv.Perm (Fin 3) :=
  if y < 0 then Equiv.refl _ else Equiv.swap 0 2

/-- Only the upper stationary collar is changed to the circular return
coordinates by this cutoff (F l.1272–1279). -/
def collar (y : ℝ) : ℝ := Real.smoothTransition (4 * y - 2)

theorem collar_zero {y : ℝ} (hy : y ≤ 1 / 2) : collar y = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem collar_one {y : ℝ} (hy : 3 / 4 ≤ y) : collar y = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The R3 model is unchanged in the event square. Splice each of its
stationary ends to the left arc of the return at the same physical
rank (F l.1272–1279). -/
def horizontal (s y : ℝ) (i : Fin 3) : ℝ :=
  (1 - collar y - collar (-y)) * R3Placement.horizontal s y i +
    collar y * leftArc (Equiv.swap 0 2 i) y + collar (-y) * leftArc i y

theorem horizontal_core (s : ℝ) {y : ℝ} (hy : |y| ≤ 1 / 2) (i : Fin 3) :
    horizontal s y i = R3Placement.horizontal s y i := by
  have h := abs_le.mp hy
  simp [horizontal, collar_zero h.2, collar_zero (show -y ≤ 1 / 2 by linarith [h.1])]

theorem horizontal_collar (s : ℝ) {y : ℝ} (hy : 3 / 4 ≤ |y|) (i : Fin 3) :
    horizontal s y i = leftArc (rank y i) y := by
  rcases lt_or_ge y 0 with h | h
  · rw [abs_of_neg h] at hy
    simp [horizontal, rank, h, collar_zero (by linarith : y ≤ 1 / 2), collar_one hy]
  · rw [abs_of_nonneg h] at hy
    simp [horizontal, rank, h.not_gt, collar_zero (by linarith : -y ≤ 1 / 2), collar_one hy]

private theorem radiusSq_mem (i : Fin 3) : radiusSq i ∈ Icc (5 : ℝ) 17 := by
  fin_cases i <;> norm_num [radiusSq]

/-- The three circular returns are disjoint and nested in their
physical rank order throughout the splice rows (F l.1272–1279). -/
theorem leftArc_ordered {y : ℝ} (hy : y ^ 2 ≤ 4) : StrictMono (fun i => leftArc i y) := by
  intro i j hij
  have h : radiusSq j < radiusSq i := by
    fin_cases i <;> fin_cases j <;> first | exact (lt_irrefl _ hij).elim | norm_num [radiusSq] at *
  exact sub_lt_sub_left (Real.sqrt_lt_sqrt
    (sub_nonneg.mpr (hy.trans ((show (4 : ℝ) ≤ 5 by norm_num).trans (radiusSq_mem j).1)))
    (sub_lt_sub_right h _)) _

private theorem original_collar_x (s : ℝ) {y : ℝ} (hy : 1 / 8 ≤ y ^ 2) (i : Fin 3) :
    R3Placement.horizontal s y i = (((rank y i).val : ℝ) - 1) * |y| := by
  rcases lt_or_ge y 0 with h | h
  · fin_cases i <;>
      norm_num [R3Placement.horizontal, R3Placement.cutoff_exterior hy, rank, h, abs_of_neg h]
  · fin_cases i <;>
      norm_num [R3Placement.horizontal, R3Placement.cutoff_exterior hy, rank, h.not_gt,
        abs_of_nonneg h, Equiv.swap_apply_def]

/-- The splice is strictly ordered by physical rank in the stationary
collars, so it adds no projected crossings (F l.1272–1279). -/
theorem horizontal_ordered (s : ℝ) {y : ℝ} (hy : 1 / 2 ≤ |y|) (hy' : |y| ≤ 1) :
    StrictMono (fun j : Fin 3 => horizontal s y ((rank y).symm j)) := by
  have habs := abs_le.mp hy'
  have hp := mul_nonneg (show 0 ≤ y + 1 by linarith [habs.1])
    (show 0 ≤ 1 - y by linarith [habs.2])
  have hs : y ^ 2 ≤ 4 := by nlinarith
  have hcut : 1 / 8 ≤ y ^ 2 := by nlinarith [sq_abs y, sq_nonneg (|y| - 1 / 2)]
  have hord : StrictMono (fun j : Fin 3 => ((j.val : ℝ) - 1) * |y|) :=
    fun i j hij => mul_lt_mul_of_pos_right (sub_lt_sub_right (by exact_mod_cast hij) _)
      (by linarith)
  have hblend (a : ℝ) (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) : StrictMono (fun j : Fin 3 =>
      (1 - a) * (((j.val : ℝ) - 1) * |y|) + a * leftArc j y) := by
    intro i j h
    rcases ha₀.eq_or_lt with he | he
    · simpa [← he] using hord h
    · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (hord h).le (sub_nonneg.mpr ha₁))
        (mul_lt_mul_of_pos_left (leftArc_ordered hs h) he)
  rcases lt_or_ge y 0 with hn | hn
  · simpa [horizontal, original_collar_x s hcut, rank, hn,
      collar_zero (by linarith : y ≤ 1 / 2)] using
      hblend (collar (-y)) (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
  · simpa [horizontal, original_collar_x s hcut, rank, hn.not_gt,
      collar_zero (by linarith : -y ≤ 1 / 2), Equiv.symm_swap] using
      hblend (collar y) (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)

/-- The splice retains the three original double-point rows and their
original sheet labels (F l.596–601, 1272–1282). -/
theorem crossing_levels (s y : ℝ) (hs : |s| ≤ 1 / 8) (hy : |y| ≤ 1) :
    (horizontal s y 0 = horizontal s y 1 ↔ y = s) ∧
    (horizontal s y 0 = horizontal s y 2 ↔ y = 0) ∧
    (horizontal s y 1 = horizontal s y 2 ↔ y = -s) := by
  rcases le_or_gt |y| (1 / 2) with h | h
  · simpa only [horizontal_core s h] using R3Placement.crossing_levels s y hs
  · have hi : Function.Injective (horizontal s y) := by
      have hinj := (horizontal_ordered s h.le hy).injective
      exact fun i j e => (rank y).injective
        (hinj (by simpa only [(rank y).symm_apply_apply] using e))
    have hn (x : ℝ) (hx : |x| ≤ 1 / 8) : y ≠ x := fun e => by rw [e] at h; linarith
    exact ⟨⟨fun e => False.elim ((show (0 : Fin 3) ≠ 1 by decide) (hi e)),
        fun e => (hn s hs e).elim⟩,
      ⟨fun e => False.elim ((show (0 : Fin 3) ≠ 2 by decide) (hi e)),
        fun e => (hn 0 (by norm_num) e).elim⟩,
      ⟨fun e => False.elim ((show (1 : Fin 3) ≠ 2 by decide) (hi e)),
        fun e => (hn (-s) (by simpa using hs) e).elim⟩⟩

/-- The six transitive depth orders of three upward-oriented strands.
The mixed orders have opposite outer signs in the signed braid word
(F l.1272–1283). -/
inductive DepthOrder
  | uniform (positive : Bool)
  | mixed (p q : Bool)

/-- The actual three distinct depths of the ordered sheets
(F l.1272–1279). -/
def depth : DepthOrder → Fin 3 → ℝ
  | .uniform b => R3Placement.depth b
  | .mixed p q => R3Placement.mixedDepth p q (!p)

private theorem depth_separated (order : DepthOrder) {i j : Fin 3} (h : i ≠ j) :
    1 ≤ |depth order i - depth order j| := by
  cases order with
  | uniform b =>
    cases b <;> fin_cases i <;> fin_cases j <;>
      first | exact (h rfl).elim | norm_num [depth, R3Placement.depth]
  | mixed p q =>
    cases p <;> cases q <;> fin_cases i <;> fin_cases j <;>
      first | exact (h rfl).elim |
        norm_num [depth, R3Placement.mixedDepth, Bool.toNat, Matrix.cons_val]

/-- The outer return arcs interpolate the two fixed depths of the
strands they connect. The middle return keeps its original depth
(F l.1272–1279). -/
def returnDepth (order : DepthOrder) (i : Fin 3) (y : ℝ) : ℝ :=
  (1 - collar y) * depth order i +
    collar y * depth order (Equiv.swap 0 2 i)

theorem returnDepth_collar (order : DepthOrder) {y : ℝ} (hy : 3 / 4 ≤ |y|) (i : Fin 3) :
    returnDepth order (rank y i) y = depth order i := by
  rcases lt_or_ge y 0 with h | h
  · simp [returnDepth, rank, h, collar_zero (by linarith : y ≤ 1 / 2)]
  · rw [abs_of_nonneg h] at hy
    simp [returnDepth, rank, h.not_gt, collar_one hy]

/-- The three strands continued over the closed R3 rectangle, retaining
their original depth labels (F l.1272–1279). -/
def activeGraph (b : ℝ) (order : DepthOrder) (i : Fin 3) (z : ℝ × ℝ) : SlabSpace E3 :=
  (z.1, WithLp.toLp 2 ![b + 100 + horizontal z.1 z.2 i, z.2, depth order i])

/-- Each spliced sheet is smooth on a neighbourhood of its entire
closed rectangle, including the two circular collars (F l.1272–1279). -/
theorem activeGraph_smooth (b : ℝ) (order : DepthOrder) (i : Fin 3) :
    ContDiffOn ℝ ∞ (activeGraph b order i) {z | z.2 ^ 2 < 4} := by
  let S := {z : ℝ × ℝ | z.2 ^ 2 < 4}
  have hleft (j : Fin 3) : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => leftArc j z.2) S :=
    contDiffOn_const.sub (((contDiffOn_const.sub (contDiff_snd.pow 2).contDiffOn).sqrt
      (fun z hz => by
        have h : z.2 ^ 2 < 4 := hz
        linarith [(radiusSq_mem j).1])))
  have hbase : ContDiff ℝ ∞ (fun z : ℝ × ℝ => R3Placement.horizontal z.1 z.2 i) := by
    fin_cases i <;> fun_prop [R3Placement.horizontal, R3Placement.cutoff]
  have hc : ContDiff ℝ ∞ (fun z : ℝ × ℝ => collar z.2) := by fun_prop [collar]
  have hc' : ContDiff ℝ ∞ (fun z : ℝ × ℝ => collar (-z.2)) := by fun_prop [collar]
  have hh : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => horizontal z.1 z.2 i) S :=
    ((((contDiffOn_const.sub hc.contDiffOn).sub hc'.contDiffOn).mul hbase.contDiffOn).add
      (hc.contDiffOn.mul (hleft (Equiv.swap 0 2 i)))).add (hc'.contDiffOn.mul (hleft i))
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  have hf : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ =>
      ![b + 100 + horizontal z.1 z.2 i, z.2, depth order i]) S :=
    contDiffOn_pi.mpr (fun j => by
      fin_cases j
      · exact contDiffOn_const.add hh
      · exact contDiff_snd.contDiffOn
      · exact contDiffOn_const)
  exact contDiff_fst.contDiffOn.prodMk (e.symm.contDiff.comp_contDiffOn hf)

/-- The fixed exterior consists of the three nested circles with their
left arcs cut out between the marked rows (F l.1272–1279). -/
def returnCarrier (b : ℝ) (order : DepthOrder) (i : Fin 3) : Set E3 :=
  {z | (z 0 - (b + 100) - 3) ^ 2 + (z 1) ^ 2 = radiusSq i ∧
    (1 ≤ |z 1| ∨ b + 103 ≤ z 0) ∧ z 2 = returnDepth order i (z 1)}

/-- Both ordered normal offsets in an active sheet, using the same
first coordinate as its circular return near the ports (F l.1272–1279). -/
def activeNormal (b : ℝ) (order : DepthOrder) (i : Fin 3) (z : SlabSpace E3) : ℝ × ℝ :=
  ((horizontal z.1 (z.2 1) i - 3) ^ 2 - (z.2 0 - (b + 100) - 3) ^ 2,
    z.2 2 - depth order i)

/-- The stationary ordered normal offsets of the nested return
circles (F l.1272–1279). -/
def returnNormal (b : ℝ) (order : DepthOrder) (i : Fin 3) (z : E3) : ℝ × ℝ :=
  (radiusSq i - (z 1) ^ 2 - (z 0 - (b + 100) - 3) ^ 2, z 2 - returnDepth order i (z 1))

/-- On all six port neighbourhoods the two ordered equations agree
off the surface as well as on it (F l.1272–1279). -/
theorem normal_splice (b : ℝ) (order : DepthOrder) (i : Fin 3) (z : SlabSpace E3)
    (hl : 3 / 4 ≤ |z.2 1|) (hh : (z.2 1) ^ 2 ≤ 4) :
    activeNormal b order i z = returnNormal b order (rank (z.2 1) i) z.2 := by
  have hr := (radiusSq_mem (rank (z.2 1) i)).1
  simp only [activeNormal, returnNormal, horizontal_collar z.1 hl,
    returnDepth_collar order hl, leftArc, sub_sub_cancel_left, neg_sq]
  rw [Real.sq_sqrt (by linarith)]

/-- The tube has exactly the three projected double-point rows found in
the original model and preserves their order and actual depths
(F l.1272–1283). -/
theorem active_depth_order (b : ℝ) (order : DepthOrder) (i j : Fin 3) (s y : ℝ) :
    (activeGraph b order i (s, y)).2 2 < (activeGraph b order j (s, y)).2 2 ↔
      depth order i < depth order j :=
  Iff.rfl

/-- The translated central strands have exactly the oriented
derivatives of the reference R3 model (F l.1272–1283). -/
theorem active_derivative (b s y : ℝ) (order : DepthOrder) (i : Fin 3)
    (hy : y ^ 2 < 1 / 16) :
    HasDerivAt (fun v => plane (activeGraph b order i (s, v)).2)
      (R3Placement.tangent false i) y := by
  refine ((R3Placement.core_derivative s y hy i).const_add (b + 100, 0)).congr_of_eventuallyEq ?_
  filter_upwards [((isOpen_lt (continuous_id.pow 2) continuous_const).mem_nhds hy)] with v hv
  change v ^ 2 < (1 / 16 : ℝ) at hv
  have ha : |v| ≤ 1 / 2 := by nlinarith [sq_abs v, sq_nonneg (|v| - 1 / 2)]
  simp [activeGraph, plane, horizontal_core s ha]

private theorem active_horizontal_mem {s y : ℝ} (hs : |s| ≤ 1 / 8) (hy : |y| ≤ 1) (i : Fin 3) :
    horizontal s y i ∈ Icc (-2 : ℝ) 1 := by
  have hp := mul_nonneg (abs_nonneg y) (sub_nonneg.mpr hy)
  have hsq : y ^ 2 ≤ 1 := by nlinarith [sq_abs y]
  have hleft (j : Fin 3) : leftArc j y ∈ Icc (-2 : ℝ) 1 := by
    have hr := radiusSq_mem j
    have he := Real.sq_sqrt (show 0 ≤ radiusSq j - y ^ 2 by linarith [hr.1])
    have hp := Real.sqrt_nonneg (radiusSq j - y ^ 2)
    exact ⟨by unfold leftArc; nlinarith [hr.2, sq_nonneg y],
      by unfold leftArc; nlinarith [hr.1, sq_nonneg (2 - Real.sqrt (radiusSq j - y ^ 2))]⟩
  have hbase : R3Placement.horizontal s y i ∈ Icc (-1 : ℝ) 1 := by
    have hsy : |s * R3Placement.cutoff y| ≤ 1 :=
      calc
        _ = |s| * |R3Placement.cutoff y| := abs_mul _ _
        _ ≤ 1 / 8 * 1 := mul_le_mul hs
          (by unfold R3Placement.cutoff
              rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
              exact Real.smoothTransition.le_one _)
          (abs_nonneg _) (by norm_num)
        _ ≤ _ := by norm_num
    fin_cases i
    · exact abs_le.mp hy
    · exact abs_le.mp hsy
    · exact abs_le.mp (by simpa only [R3Placement.horizontal, abs_neg] using hy)
  have hconv (a x : ℝ) (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (hx : x ∈ Icc (-2 : ℝ) 1) :
      (1 - a) * R3Placement.horizontal s y i + a * x ∈ Icc (-2 : ℝ) 1 := by
    have h₀ := mul_nonneg (sub_nonneg.mpr ha₁)
      (show 0 ≤ R3Placement.horizontal s y i + 2 by linarith [hbase.1])
    have h₁ := mul_nonneg (sub_nonneg.mpr ha₁) (sub_nonneg.mpr hbase.2)
    have h₂ := mul_nonneg ha₀ (show 0 ≤ x + 2 by linarith [hx.1])
    have h₃ := mul_nonneg ha₀ (sub_nonneg.mpr hx.2)
    exact ⟨by linarith, by linarith⟩
  rcases le_or_gt y 0 with h | h
  · simpa [horizontal, collar_zero (by linarith : y ≤ 1 / 2)] using
      hconv (collar (-y)) _ (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
        (hleft i)
  · simpa [horizontal, collar_zero (by linarith : -y ≤ 1 / 2)] using
      hconv (collar y) _ (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
        (hleft (Equiv.swap 0 2 i))

/-- Near the central sheets the first normal offset differs from the
reference horizontal normal coordinate by the positive factor of the
circular extension (F l.1274–1279). -/
theorem active_normal_factor (b : ℝ) (order : DepthOrder) (i : Fin 3) (z : SlabSpace E3)
    (hs : |z.1| ≤ 1 / 8) (hy : |z.2 1| ≤ 1) (hx : z.2 0 < b + 103) :
    let a := 6 - horizontal z.1 (z.2 1) i - (z.2 0 - (b + 100))
    0 < a ∧ (activeNormal b order i z).1 =
      (z.2 0 - (b + 100) - horizontal z.1 (z.2 1) i) * a := by
  dsimp only
  refine ⟨by linarith [(active_horizontal_mem hs hy i).2], ?_⟩
  unfold activeNormal
  dsimp only
  ring

/-- Two exterior circles with different ranks cannot meet even in
projection (F l.1272–1279). -/
theorem return_projection_disjoint (b : ℝ) (order : DepthOrder) {i j : Fin 3} (hij : i ≠ j)
    {z w : E3} (hz : z ∈ returnCarrier b order i) (hw : w ∈ returnCarrier b order j) :
    plane z ≠ plane w := by
  intro h
  have hx : z 0 = w 0 := congrArg (fun q : ℝ × ℝ => q.1) h
  have hy : z 1 = w 1 := congrArg (fun q : ℝ × ℝ => q.2) h
  have hrad : radiusSq i = radiusSq j := hz.1.symm.trans (by rw [hx, hy]; exact hw.1)
  fin_cases i <;> fin_cases j <;> first | exact hij rfl | norm_num [radiusSq] at hrad

/-- The two portions of the carrier meet only at the marked rows,
where the common planar coordinate identifies the return rank
(F l.1272–1279). -/
theorem return_meets_active (b : ℝ) (order : DepthOrder) {s y : ℝ} (hs : |s| ≤ 1 / 8)
    (hy : |y| ≤ 1) (i j : Fin 3) {z : E3} (hz : z ∈ returnCarrier b order j)
    (he : plane (activeGraph b order i (s, y)).2 = plane z) :
    |y| = 1 ∧ j = rank y i := by
  have hx : z 0 = b + 100 + horizontal s y i := (congrArg Prod.fst he).symm
  have hr : z 1 = y := (congrArg Prod.snd he).symm
  have hy₁ : 1 ≤ |y| := hz.2.1.elim (fun h => hr ▸ h) (fun h => by
    linarith [(active_horizontal_mem hs hy i).2])
  have hay := le_antisymm hy hy₁
  have hsq : y ^ 2 = 1 := by nlinarith [sq_abs y]
  have ht : (horizontal s y i - 3) ^ 2 + y ^ 2 = radiusSq (rank y i) := by
    rw [horizontal_collar s (hay ▸ (by norm_num : (3 / 4 : ℝ) ≤ 1)), leftArc,
      sub_sub_cancel_left, neg_sq, Real.sq_sqrt (by linarith [(radiusSq_mem (rank y i)).1])]
    ring
  have hj := hz.1
  rw [hx, hr] at hj
  have hh : radiusSq (rank y i) = radiusSq j := by linarith
  refine ⟨hay, Eq.symm ?_⟩
  generalize rank y i = k at hh ⊢
  fin_cases k <;> fin_cases j <;> first | rfl | norm_num [radiusSq] at hh

/-- The lifted sheet selected by a depth within one quarter of its
marked depth is the original sheet (F l.1272–1279). -/
def depthRank (order : DepthOrder) (d : ℝ) : Fin 3 :=
  if |d - depth order 0| < 1 / 4 then 0 else if |d - depth order 1| < 1 / 4 then 1 else 2

theorem depthRank_eq (order : DepthOrder) (i : Fin 3) {d : ℝ}
    (hd : |d - depth order i| < 1 / 4) :
    depthRank order d = i := by
  have hx (j : Fin 3) (hij : i ≠ j) : ¬ |d - depth order j| < 1 / 4 := by
    intro h
    have he := depth_separated order hij
    have hb := abs_sub_le (depth order i) d (depth order j)
    rw [abs_sub_comm (depth order i) d] at hb
    linarith
  fin_cases i
  · have h₀ : |d - depth order 0| < 1 / 4 := hd
    simp only [depthRank, h₀, ite_true]
    rfl
  · have h₀ : ¬ |d - depth order 0| < 1 / 4 := hx 0 (by decide)
    have h₁ : |d - depth order 1| < 1 / 4 := hd
    simp only [depthRank, h₀, h₁, ite_false, ite_true]
    rfl
  · have h₀ : ¬ |d - depth order 0| < 1 / 4 := hx 0 (by decide)
    have h₁ : ¬ |d - depth order 1| < 1 / 4 := hx 1 (by decide)
    simp only [depthRank, h₀, h₁, ite_false]
    rfl

/-- The radial coordinate distinguishes the three stationary returns.
The thresholds lie strictly between their squared radii
(F l.1272–1279). -/
def returnRank (r : ℝ) : Fin 3 :=
  if r < 15 / 2 then 2 else if r < 27 / 2 then 1 else 0

theorem returnRank_eq (i : Fin 3) : returnRank (radiusSq i) = i := by
  fin_cases i <;> norm_num [returnRank, radiusSq]

/-- The actual ordered equation uses the depth strips in the active
rectangle and the radial strips in the stationary returns. On the
port neighbourhoods the two equations coincide by `normal_splice`
(F l.1272–1279). -/
def normal (b : ℝ) (order : DepthOrder) (z : SlabSpace E3) : ℝ × ℝ :=
  if z.2 0 < b + 103 ∧ |z.2 1| < 1 then activeNormal b order (depthRank order (z.2 2)) z
  else returnNormal b order (returnRank ((z.2 0 - (b + 100) - 3) ^ 2 + (z.2 1) ^ 2)) z.2

/-- The full trace of the three sheets and their three stationary
return arcs (F l.1272–1279). -/
def core (b : ℝ) (order : DepthOrder) : SurfaceData (SlabSpace E3) :=
  ⟨(⋃ i : Fin 3, activeGraph b order i '' {z | |z.1| < 1 / 8 ∧ |z.2| ≤ 1}) ∪
    (Ioo (-1 / 8 : ℝ) (1 / 8) ×ˢ ⋃ i : Fin 3, returnCarrier b order i),
    fun z => WithLp.toLp 2 ![(normal b order z).1, (normal b order z).2]⟩

/-- The attached return arcs fit into the active band at exactly the
same physical points, including their fixed depth (F l.1272–1279). -/
theorem active_port_mem_return (b : ℝ) (order : DepthOrder) (i : Fin 3)
    (s y : ℝ) (hy : |y| = 1) :
    (activeGraph b order i (s, y)).2 ∈ returnCarrier b order (rank y i) := by
  have hy' : 3 / 4 ≤ |y| := by rw [hy]; norm_num
  have hsq : y ^ 2 = 1 := by nlinarith [sq_abs y]
  refine ⟨?_, Or.inl hy.ge, (returnDepth_collar order hy' i).symm⟩
  change (b + 100 + horizontal s y i - (b + 100) - 3) ^ 2 + y ^ 2 = radiusSq (rank y i)
  rw [add_sub_cancel_left, horizontal_collar s hy', leftArc, sub_sub_cancel_left, neg_sq,
    Real.sq_sqrt (by linarith [(radiusSq_mem (rank y i)).1])]
  ring

/-- The two normal offsets on each stationary return are evaluated
using its own physical rank (F l.1272–1279). -/
theorem normal_return (b s : ℝ) (order : DepthOrder) (i : Fin 3) (z : E3)
    (hz : z ∈ returnCarrier b order i) :
    normal b order (s, z) = returnNormal b order i z := by
  have hn : ¬(z 0 < b + 103 ∧ |z 1| < 1) := fun h =>
    hz.2.1.elim (not_le_of_gt h.2) (not_le_of_gt h.1)
  simp only [normal, hn, ite_false, hz.1, returnRank_eq]

/-- Both coordinates of the defining map vanish on the active sheet,
including the seam with its physical return arc (F l.1272–1279). -/
theorem normal_active (b : ℝ) (order : DepthOrder) (i : Fin 3) {s y : ℝ}
    (hs : |s| ≤ 1 / 8) (hy : |y| ≤ 1) :
    normal b order (activeGraph b order i (s, y)) = (0, 0) := by
  rcases hy.lt_or_eq with h | h
  · have hd : depthRank order (depth order i) = i :=
      depthRank_eq order i (by simp)
    have hx : b + 100 + horizontal s y i < b + 103 := by
      linarith [(active_horizontal_mem hs hy i).2]
    simp [normal, activeGraph, hx, h, hd, activeNormal]
  · let z := (activeGraph b order i (s, y)).2
    have hz : z ∈ returnCarrier b order (rank y i) := active_port_mem_return b order i s y h
    rw [show activeGraph b order i (s, y) = (s, z) from rfl, normal_return b s _ _ z hz]
    exact Prod.ext (by unfold returnNormal; linarith [hz.1]) (sub_eq_zero.mpr hz.2.2)

/-- The active rectangle and all three return arcs lie on the other
side of the placement line from the stationary spectator
(F l.1272–1279). -/
theorem core_separated (b : ℝ) (order : DepthOrder) (z : SlabSpace E3)
    (hz : z ∈ (core b order).carrier) : b + 1 < z.2 0 := by
  rcases hz with ha | hr
  · obtain ⟨i, ⟨⟨s, y⟩, ⟨hs, hy⟩, rfl⟩⟩ := Set.mem_iUnion.mp ha
    change b + 1 < b + 100 + horizontal s y i
    linarith [(active_horizontal_mem hs.le hy i).1]
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hr.2
    have h := (radiusSq_mem i).2
    have hh : (z.2 0 - (b + 100) - 3) ^ 2 ≤ 17 := by linarith [hi.1, sq_nonneg (z.2 1)]
    have h' : -5 ≤ z.2 0 - (b + 100) - 3 := by nlinarith
    linarith

/-- The R3 band and its returns placed beside the original projected
link with its original normal equation (F l.1272–1279). -/
def continuation (L : FramedLink) (p : LinkPole L) (b : ℝ) (order : DepthOrder) :
    SurfaceData (SlabSpace E3) :=
  (SplitBirth.exterior L p b).attach (core b order)

/-- The stationary spectator and the closed active trace exhaust the
placed surface (F l.1272–1279). -/
theorem continuation_mem_iff (L : FramedLink) (p : LinkPole L) (b : ℝ) (order : DepthOrder)
    (hb : ∀ a : Parameter L, point L p a 0 < b) (t : ℝ) (z : E3) :
    (t, z) ∈ (continuation L p b order).carrier ↔
      z ∈ (SplitBirth.profile L p).carrier ∨ (t, z) ∈ (core b order).carrier :=
  SplitBirth.attach_mem_iff L p b hb (core b order) (core_separated b order) t z

/-- The full defining equation of every original vertex square remains
the original stationary equation (F l.1272–1279). -/
theorem continuation_exterior (L : FramedLink) (p : LinkPole L) (b : ℝ) (order : DepthOrder)
    (z : SlabSpace E3) (hz : z.2 0 < b + 1) :
    (continuation L p b order).f z = normalEquation L p z.2 :=
  (TraceExterior.attach_agrees_exterior (SplitBirth.exterior L p b) (core b order) (fun w hw =>
    (lt_asymm (show b + 1 < w.2 0 from hw.1) (show w.2 0 < b + 1 from hw.2)).elim) z hz).2

/-- The derivative of the ordered defining map along the vertical
coordinate is the constant pair `(0,1)` at every point of the band.
Both closed cuts therefore have constant normal phase (F l.1276–1282). -/
theorem vertical_derivative (b : ℝ) (order : DepthOrder) (z : SlabSpace E3)
    (hz : z ∈ (core b order).carrier) :
    HasDerivAt (fun d : ℝ => normal b order (z.1, WithLp.toLp 2 ![z.2 0, z.2 1, d]))
      (0, 1) (z.2 2) := by
  by_cases hrect : z.2 0 < b + 103 ∧ |z.2 1| < 1
  · rcases hz with ha | hr
    · obtain ⟨i, ⟨⟨s, y⟩, hi, rfl⟩⟩ := Set.mem_iUnion.mp ha
      let w := activeGraph b order i (s, y)
      let d₀ := depth order i
      have hn : ∀ᶠ d : ℝ in 𝓝 d₀, |d - d₀| < 1 / 4 :=
        (isOpen_lt ((continuous_id.sub continuous_const).abs)
          continuous_const).mem_nhds (by norm_num [d₀])
      apply (((hasDerivAt_const d₀
        ((horizontal s y i - 3) ^ 2 -
          (w.2 0 - (b + 100) - 3) ^ 2))).prodMk
          ((hasDerivAt_id d₀).sub_const d₀)).congr_of_eventuallyEq
      filter_upwards [hn] with d hd
      change normal b order (s, WithLp.toLp 2 ![w.2 0, y, d]) = _
      rw [show normal b order (s, WithLp.toLp 2 ![w.2 0, y, d]) =
        activeNormal b order (depthRank order d)
          (s, WithLp.toLp 2 ![w.2 0, y, d]) from
          ite_eq_left hrect, depthRank_eq order i hd]
      rfl
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hr.2
      exact (hi.2.1.elim (not_le_of_gt hrect.2) (not_le_of_gt hrect.1)).elim
  · let i := returnRank ((z.2 0 - (b + 100) - 3) ^ 2 + (z.2 1) ^ 2)
    have he (d : ℝ) :
        normal b order (z.1, WithLp.toLp 2 ![z.2 0, z.2 1, d]) =
        (radiusSq i - (z.2 1) ^ 2 - (z.2 0 - (b + 100) - 3) ^ 2,
          d - returnDepth order i (z.2 1)) :=
      by
        unfold normal
        split
        next h => exact (hrect h).elim
        next => rfl
    simp_rw [he]
    exact (hasDerivAt_const _ _).prodMk ((hasDerivAt_id _).sub_const _)

/-- The constant phase of the ordered vertical covector `(0,1)` on
the closed components of the R3 band (F l.1276–1282). -/
def verticalPhase : C(Circle, Circle) :=
  ContinuousMap.const Circle ⟨Complex.I, by
    change Complex.I ∈ Metric.sphere (0 : ℂ) 1
    rw [Metric.mem_sphere, dist_zero_right, Complex.norm_I]⟩

/-- Its degree gives zero framing correction on the closed components
(F l.1276–1282). -/
theorem verticalPhase_degree : verticalPhase.circleDegree = 0 :=
  ContinuousMap.circleDegree_const _

section Film

open CategoryTheory Gl2.Tangle
open Gl2.Tangle.MovieTool.R3Input

variable {R k : Type} [CommRing R] [CommRing k] [Algebra k R] [Invertible (2 : R)]
  {P : Gl2.Pigments R}

local notation "B₀" => MorseModel.closedBoundary
local notation "B₃" => R3Placement.boundary (fun _ => true)

/-- The original cyclic slot order determines the upper and lower
row of each fixed port (F l.1272–1279). -/
def portRow (p : Fin 3 ⊕ Fin 3) : ℝ := if (R3Placement.endOrder p).val < 3 then 1 else -1

/-- Closing each checkerboard label connects the same physical rank
on the two rows of the rectangle (F l.1272–1279). -/
theorem return_port (c : Fin 3) :
    rank (portRow (.inl c)) (R3Placement.endSheet (.inl c)) =
      rank (portRow (.inr c)) (R3Placement.endSheet (.inr c)) := by
  fin_cases c <;> norm_num [portRow, rank, R3Placement.endOrder, R3Placement.endSheet,
    Matrix.cons_val, Equiv.swap_apply_def]

/-- The three nested return arcs give the identity pairing of the
checkerboard slots (F l.1272–1279). -/
def closingContext : DiagramContext P k (Fin 3) Empty :=
  .close Function.Embedding.ofIsEmpty (.reglue (Equiv.refl (Fin 3)) .hole)

/-- Place the closed R3 band in the given stationary projected
spectator (F l.1272–1279). -/
def context (D : Diagram P k Empty) : DiagramContext P k (Fin 3) Empty :=
  .close Function.Embedding.ofIsEmpty (.reglue (Equiv.refl _) (.right D closingContext))

/-- The same physical closure with the original crossing incidences
transported to the closed components (F l.1272–1279). -/
def framedContext (D : FramedDiagram P k B₀) : FramedContext P k B₃ B₀ where
  algebra := context D.diagram
  decorate E := (SplitBirth.framedContext D).decorate (AntiparallelBigon.closeDiagram E)

/-- The exterior is a placement in the original projection away from
all spectator vertex squares (F l.1272–1279). -/
inductive Exterior : {C C' : Type} → {B : DiagramBoundary C} →
    {B' : DiagramBoundary C'} → FramedContext P k B B' → Type
  | split {L : FramedLink} {p : LinkPole L} {K : projectionVertices L p → Set (ℝ × ℝ)}
      (hK : ∀ v, IsVertexSquare L p v (K v))
      (hdisj : Pairwise (fun v w => Disjoint (K v) (K w)))
      (b : ℝ) (hb : ∀ a : Parameter L, point L p a 0 < b) :
      Exterior (framedContext (globalFramedDiagram hK hdisj P k))

/-- The physically placed band in any of the six depth orders
(F l.1272–1279). -/
def Exterior.continued {C C' : Type} {B : DiagramBoundary C} {B' : DiagramBoundary C'}
    {H : FramedContext P k B B'} (order : DepthOrder) : Exterior H → SurfaceData (SlabSpace E3)
  | .split (L := L) (p := p) _ _ b _ => continuation L p b order

/-- The decorated endpoints in each of the six depth orders
(F l.1272–1283). -/
def endpoint (order : DepthOrder) (left : Bool) : FramedDiagram P k B₃ :=
  match order with
  | .uniform b => R3Placement.framed left b (fun _ => 0)
  | .mixed p q => R3Placement.mixedFramed left p q (!p) (fun _ => 0)

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- At every closed endpoint the zero correction agrees with the
constant vertical normal phase (F l.1276–1282). -/
theorem closed_correction (order : DepthOrder) (left : Bool) (j : Fin (Nat.card
    (AntiparallelBigon.ClosedComponents (endpoint (P := P) (k := k) order left)))) :
    (AntiparallelBigon.closeDiagram (endpoint order left)).ledger.correction j =
      -verticalPhase.circleDegree := by
  rw [verticalPhase_degree]
  cases order <;> simp [AntiparallelBigon.closeDiagram, FramedDiagram.ledger, endpoint,
    R3Placement.framed, R3Placement.mixedFramed]

/-- The assigned R3 model retains the actual depth order and the
movie direction (F l.1272–1283). -/
inductive Cell : {C : Type} → (B : DiagramBoundary C) → AdditionalKind Empty →
    FramedDiagram P k B → FramedDiagram P k B → Type where
  | move (order : DepthOrder) (left : Bool) :
      Cell B₃ .reidemeisterThree (endpoint order left) (endpoint order (!left))

/-- The grouped R3 generators in their stationary return arcs and
spectator (F l.1272–1283). -/
def templates : LocalTemplates P k Empty where
  additional := Cell
  morse _ _ _ _ := Empty
  exterior := Exterior

/-- The placed braid event has exactly the already computed framing
transport for its depth order (F l.1272–1283). -/
def template (order : DepthOrder) (left : Bool) :
    AdditionalTemplate (templates (P := P) (k := k)) B₃ .reidemeisterThree
      (endpoint order left) (endpoint order (!left)) := by
  refine ⟨?_, .move order left⟩
  cases order with
  | uniform b => exact R3Placement.transport left b (fun _ => 0)
  | mixed p q =>
    exact R3Placement.mixedFramedTransport (P := P) (k := k) left p q (!p)
      (R3Placement.mixedCompatible p q) (fun _ => 0)

/-- Select the previously evaluated signed Gaussian maps for all six
depth orders and both time directions (F l.1272–1283). -/
def evaluator : (templates (P := P) (k := k)).SignedEvaluator :=
  fun g => match g.model with
  | .move (.uniform b) true => (MovieTool.R3Placement.braidEquiv b).hom
  | .move (.uniform b) false => (MovieTool.R3Placement.braidEquiv b).inv
  | .move (.mixed p q) true => (ReidemeisterThree.mixedPrimitive p q).hom
  | .move (.mixed p q) false => (ReidemeisterThree.mixedPrimitive p q).inv

/-- The oriented block on the placement uses the geometric product
coefficient in both uniform directions (F l.1272–1283). -/
theorem uniform_entries (positive : Bool) :
    R3Placement.entry R3Placement.referenceChart.plane.toEmbedding
      R3Placement.standard R3Placement.standard =
      (forwardEntry (p := positive) (q := positive) (r := positive)
        (evaluator (template (P := P) (k := k) (.uniform positive) true))).val ∧
    R3Placement.entry R3Placement.referenceChart.plane.toEmbedding
      R3Placement.standard R3Placement.standard =
      (backwardEntry (p := positive) (q := positive) (r := positive)
        (evaluator (template (P := P) (k := k) (.uniform positive) false))).val :=
  R3Placement.grouped_primitive R3Placement.referenceChart R3Placement.standard
    R3Placement.standard positive (fun _ => 0)

/-- The same oriented product test holds for each mixed depth order
(F l.1272–1283). -/
theorem mixed_entries (p q : Bool) :
    R3Placement.entry R3Placement.referenceChart.plane.toEmbedding
      R3Placement.standard R3Placement.standard =
      (forwardEntry (evaluator (template (P := P) (k := k) (.mixed p q) true))).val ∧
    R3Placement.entry R3Placement.referenceChart.plane.toEmbedding
      R3Placement.standard R3Placement.standard =
      (backwardEntry (evaluator (template (P := P) (k := k) (.mixed p q) false))).val :=
  R3Placement.mixedGrouped_primitive R3Placement.referenceChart R3Placement.standard
    R3Placement.standard p q (fun _ => 0)

/-- The two time directions of the placed closed R3 word
(F l.1272–1283). -/
def film (D : FramedDiagram P k B₀) (ext : Exterior (framedContext D))
    (order : DepthOrder) (left : Bool) :
    FramedMovie templates ((framedContext D).plug (endpoint order left))
      ((framedContext D).plug (endpoint order (!left))) :=
  .inContext (framedContext D) ext (.additional .reidemeisterThree (template order left))

/-- The chain complex of either closed endpoint with its stationary
spectator (F l.1272–1283). -/
def bandComplex (D : Diagram P k Empty) (order : DepthOrder) (left : Bool) :
    Cx (FoamCat P k Empty) :=
  ((context D).plug (endpoint order left).diagram).complex

/-- The signed chain map of the actual placed R3 word
(F l.1272–1283). -/
def bandMap (D : FramedDiagram P k B₀) (ext : Exterior (framedContext D))
    (order : DepthOrder) (left : Bool) :
    bandComplex D.diagram order left ⟶ bandComplex D.diagram order (!left) :=
  (film D ext order left).rawMap (LocalTemplates.SignedEvaluator.eventMap evaluator)

/-- The same spectator recut cylinder in the fixed return arcs
(F l.1272–1283). -/
def recut {D E : Diagram P k Empty} (r : MovieTool.Recut D E) (U : Diagram P k (Fin 3)) :
    MovieTool.Recut ((context D).plug U) ((context E).plug U) :=
  SplitBirth.recut r (closingContext.plug U)

/-- The recut square for the full signed chain map (F l.1272–1283). -/
def recutSquare {D E : Diagram P k Empty} {U V : Diagram P k (Fin 3)}
    (r : MovieTool.Recut D E) (f : U.complex ⟶ V.complex) : Prop :=
  (context D).map f ≫ (recut r V).iso.hom = (recut r U).iso.hom ≫ (context E).map f

/-- Either time direction commutes with the recut of the actual
stationary exterior at chain level (F l.1272–1283). -/
theorem recut_map {D E : Diagram P k Empty} (r : MovieTool.Recut D E)
    (order : DepthOrder) (left : Bool) :
    recutSquare (U := (endpoint order left).diagram) (V := (endpoint order (!left)).diagram)
      r (evaluator (template order left)) :=
  SplitBirth.recut_map r (closingContext.map (X := (endpoint order left).diagram)
    (Y := (endpoint order (!left)).diagram) (evaluator (template order left)))

/-- Reversing only the middle blue arrow of either uniform lift changes
two oriented crossing signs. No height order in the all-up braid
template can reproduce that sign triple (F l.1272–1283). -/
theorem middle_arrow_reversal_no_braid_height (b : Bool) (z : Fin 3 → ℝ) :
    R3Placement.heightSigns z ≠
      (R3Placement.positiveCrossing b true 0 1, R3Placement.positiveCrossing b true 0 2,
        R3Placement.positiveCrossing b true 1 2) := by
  intro h
  have hc := R3Placement.heights_compatible z
  rw [h] at hc
  exact R3Placement.alternating_incompatible b hc

end Film

end ExoticS4.Movie.SmoothSphericalCrossings.BraidReidemeisterThree
