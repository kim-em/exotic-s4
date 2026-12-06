/- Grouped reference placements for MM6 (F l.599–601; ETW l.1900–1924). -/
module

public import ExoticS4.Lib.Movie.ExceptionalTriple

/-!
# The grouped sheet order at the MM6 tangency

An orientation-preserving linear chart makes the horizontal and parabolic
sheets and the vertical test strand monotone in one coordinate. On a negative
movie level the resulting braid has four crossings. The same two negative
crossings survive on either side of the tangency.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.ExceptionalTriple.MM6Reference

open ExceptionalQuadruple (Plane planarDet)

/-- Move the vertical test strand into the same positive sweep as the graphs. -/
def planarChart (z : Plane) : Plane := (-z.2, z.1 + z.2 / 4)

/-- The inverse sweep uses the original horizontal and vertical coordinates. -/
def planarChartInv (z : Plane) : Plane := (z.2 + z.1 / 4, -z.1)

/-- The sweep is an invertible linear change of planar coordinates. -/
theorem planarChart_inverse :
    Function.LeftInverse planarChartInv planarChart ∧
      Function.RightInverse planarChartInv planarChart := by
  constructor <;> intro p <;> ext <;> simp [planarChartInv, planarChart] <;> ring

/-- Over-first determinants have the same signs in the sweep chart. -/
theorem planarChart_det (u v : Plane) :
    planarDet (planarChart u) (planarChart v) = planarDet u v := by
  simp only [planarDet, planarChart]
  ring

/-- At movie level `t=-d²`, these are the actual four projected crossing pairs. -/
inductive Crossing where
  | abLeft | abRight | ac | bc
  deriving DecidableEq

/-- The measured sweep coordinates on the four physical crossings. -/
def level (s d : ℝ) : Crossing → ℝ
  | .abLeft => -d
  | .abRight => d
  | .ac => s
  | .bc => s + (s ^ 2 - d ^ 2) / 4

/-- The AB intersections of the actual horizontal and parabolic sheets. -/
theorem ab_intersects_iff (s d x y : ℝ) :
    (atTangency s 0 (x, -(d ^ 2))).1.1 = (atTangency s 1 (y, -(d ^ 2))).1.1 ↔
      x = y ∧ (x = -d ∨ x = d) := by
  change (x, (0 : ℝ)) = (y, y ^ 2 - d ^ 2) ↔ _
  rw [Prod.mk_inj]
  constructor
  · rintro ⟨rfl, h⟩
    have hzero : (x - d) * (x + d) = 0 := by nlinarith
    rcases mul_eq_zero.mp hzero with hroot | hroot
    · exact ⟨rfl, Or.inr (by linarith)⟩
    · exact ⟨rfl, Or.inl (by linarith)⟩
  · rintro ⟨rfl, rfl | rfl⟩ <;> constructor <;> norm_num

/-- The AC intersection has test-strand parameter zero. -/
theorem ac_intersects_iff (s d x y : ℝ) :
    (atTangency s 0 (x, -(d ^ 2))).1.1 = (atTangency s 2 (y, -(d ^ 2))).1.1 ↔
      x = s ∧ y = 0 := by
  change (x, (0 : ℝ)) = (s, y) ↔ _
  rw [Prod.mk_inj, eq_comm (a := (0 : ℝ))]

/-- The BC intersection lies at the actual height of the parabola at `s`. -/
theorem bc_intersects_iff (s d x y : ℝ) :
    (atTangency s 1 (x, -(d ^ 2))).1.1 = (atTangency s 2 (y, -(d ^ 2))).1.1 ↔
      x = s ∧ y = s ^ 2 - d ^ 2 := by
  change (x, x ^ 2 - d ^ 2) = (s, y) ↔ _
  simp only [Prod.mk_inj]
  constructor
  · rintro ⟨rfl, h⟩
    exact ⟨rfl, h.symm⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩

/-- These sweep coordinates come from the four projected intersection points. -/
theorem level_is_chart (s d : ℝ) (e : Crossing) :
    level s d e = (planarChart (match e with
      | .abLeft => (atTangency s 0 (-d, -(d ^ 2))).1.1
      | .abRight => (atTangency s 0 (d, -(d ^ 2))).1.1
      | .ac => (atTangency s 0 (s, -(d ^ 2))).1.1
      | .bc => (atTangency s 1 (s, -(d ^ 2))).1.1)).2 := by
  cases e <;> simp [level, planarChart, atTangency, sub_eq_add_neg]

/-- The parabolic sweep is strictly increasing on the chosen compact patch. -/
theorem parabola_sweep_mono (s d : ℝ) :
    StrictMonoOn (fun x : ℝ => (planarChart (atTangency s 1 (x, -(d ^ 2))).1.1).2)
      (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) := by
  intro x hx y hy hxy
  change x + (x ^ 2 - d ^ 2) / 4 < y + (y ^ 2 - d ^ 2) / 4
  have hpos : 0 < 1 + (x + y) / 4 := by linarith [hx.1, hy.1]
  nlinarith [mul_pos (sub_pos.mpr hxy) hpos]

/-- The horizontal and vertical strands are strictly increasing in sweep coordinate. -/
theorem line_sweep_mono (s d : ℝ) :
    StrictMono (fun x : ℝ => (planarChart (atTangency s 0 (x, -(d ^ 2))).1.1).2) ∧
      StrictMono (fun x : ℝ => (planarChart (atTangency s 2 (x, -(d ^ 2))).1.1).2) := by
  constructor
  · intro x y h
    change x + 0 / 4 < y + 0 / 4
    linarith
  · intro x y h
    change s + x / 4 < s + y / 4
    linarith

/-- The AB sweep gap factors with a strictly positive correction in the chart. -/
private theorem bc_sub_ab_left (s d : ℝ) :
    level s d .bc - level s d .abLeft = (s + d) * (1 + (s - d) / 4) := by
  unfold level
  ring

/-- Before the R3 in either reading, the crossings form the common four-entry word. -/
theorem order_inside (s d : ℝ) (hd : d < 1 / 4) (hs : |s| < d) :
    level s d .abLeft < level s d .bc ∧ level s d .bc < level s d .ac ∧
      level s d .ac < level s d .abRight := by
  obtain ⟨hl, hr⟩ := abs_lt.mp hs
  refine ⟨?_, ?_, hr⟩
  · rw [← sub_pos, bc_sub_ab_left]
    exact mul_pos (by linarith) (by linarith)
  · change s + (s ^ 2 - d ^ 2) / 4 < s
    nlinarith [mul_pos (sub_pos.mpr hr) (show 0 < d + s by linarith)]

/-- After R3 on the negative side, the two AB crossings are adjacent at the end. -/
theorem order_left (s d : ℝ) (hs : -(1 / 4 : ℝ) < s)
    (hd : 0 < d) (h : s < -d) :
    level s d .ac < level s d .bc ∧ level s d .bc < level s d .abLeft ∧
      level s d .abLeft < level s d .abRight := by
  refine ⟨?_, ?_, by change -d < d; linarith⟩
  · change s < s + (s ^ 2 - d ^ 2) / 4
    nlinarith [mul_pos (show 0 < -s - d by linarith) (show 0 < -s + d by linarith)]
  · rw [← sub_neg, bc_sub_ab_left]
    exact mul_neg_of_neg_of_pos (by linarith) (by linarith)

/-- After R3 on the positive side, the two AB crossings are adjacent at the start. -/
theorem order_right (s d : ℝ) (hd : 0 < d) (h : d < s) :
    level s d .abLeft < level s d .abRight ∧ level s d .abRight < level s d .ac ∧
      level s d .ac < level s d .bc := by
  refine ⟨by change -d < d; linarith, h, ?_⟩
  change s < s + (s ^ 2 - d ^ 2) / 4
  nlinarith [mul_pos (sub_pos.mpr h) (show 0 < s + d by linarith)]

/-- At the negative-side R3, the positive AB crossing is in the coincident triple. -/
theorem left_triple_levels (d : ℝ) (hd : 0 < d) :
    level (-d) d .abLeft = level (-d) d .ac ∧
      level (-d) d .bc = level (-d) d .ac ∧ level (-d) d .ac < level (-d) d .abRight := by
  simp [level]
  linarith

/-- At the positive-side R3, the negative AB crossing is in the coincident triple. -/
theorem right_triple_levels (d : ℝ) (hd : 0 < d) :
    level d d .abRight = level d d .ac ∧
      level d d .bc = level d d .ac ∧ level d d .abLeft < level d d .ac := by
  simp [level]
  linarith

/-- The oriented tangents in the original parametrizations. -/
def tangent : Fin 3 → ℝ → Plane
  | 0, _ => (1, 0)
  | 1, x => (1, 2 * x)
  | 2, _ => (0, 1)

/-- Each tangent is the derivative of the actual projected sheet. -/
theorem tangent_actual (s t x : ℝ) (i : Fin 3) :
    HasDerivAt (fun u => (atTangency s i (u, t)).1.1) (tangent i x) x := by
  fin_cases i
  · exact (hasDerivAt_id x).prodMk (hasDerivAt_const x (0 : ℝ))
  · have h := (hasDerivAt_id x).mul (hasDerivAt_id x)
    change HasDerivAt (fun u : ℝ => (u, u ^ 2 + t)) (1, 2 * x) x
    simpa [pow_two, two_mul] using (hasDerivAt_id x).prodMk (h.add_const t)
  · exact (hasDerivAt_const x s).prodMk (hasDerivAt_id x)

/-- Under first-to-third height order, these are the over-first tangent determinants. -/
def crossingDet (s d : ℝ) : Crossing → ℝ
  | .abLeft => planarDet (planarChart (tangent 1 (-d))) (planarChart (tangent 0 (-d)))
  | .abRight => planarDet (planarChart (tangent 1 d)) (planarChart (tangent 0 d))
  | .ac => planarDet (planarChart (tangent 2 0)) (planarChart (tangent 0 s))
  | .bc => planarDet (planarChart (tangent 2 (s ^ 2 - d ^ 2))) (planarChart (tangent 1 s))

/-- Only the negative-root AB crossing is positive. -/
theorem crossingDet_sign (s d : ℝ) (hd : 0 < d) :
    0 < crossingDet s d .abLeft ∧ crossingDet s d .abRight < 0 ∧
      crossingDet s d .ac < 0 ∧ crossingDet s d .bc < 0 := by
  simp only [crossingDet, planarChart_det]
  simp only [planarDet, tangent]
  constructor
  · linarith
  constructor
  · linarith
  · norm_num


/-- Both coordinates of the starting cut come from the same swept line. -/
theorem starting_cut (s d : ℝ) (hs : -(1 / 4 : ℝ) < s) (hd : 0 < d) (hd' : d < 1 / 4) :
    let p := (atTangency s 1 (-(1 / 2), -(d ^ 2))).1.1
    let l := (planarChart p).2
    let a := (atTangency s 0 (l, -(d ^ 2))).1.1
    let c := (atTangency s 2 (4 * (l - s), -(d ^ 2))).1.1
    (planarChart a).2 = l ∧ (planarChart c).2 = l ∧
      (planarChart p).1 < (planarChart a).1 ∧ (planarChart a).1 < (planarChart c).1 := by
  have hsquare : d ^ 2 < (1 / 16 : ℝ) := by
    nlinarith [mul_pos (show 0 < 1 / 4 - d by linarith) (show 0 < 1 / 4 + d by linarith)]
  dsimp [atTangency, planarChart]
  refine ⟨by ring, by ring, ?_, ?_⟩ <;> nlinarith [sq_nonneg d]

/-- The two sheets of the original pair, and the vertical test strand. -/
def Crossing.sheets : Crossing → Fin 3 × Fin 3
  | .abLeft | .abRight => (0, 1)
  | .ac => (0, 2)
  | .bc => (1, 2)

/-- The sign as measured by `crossingDet_sign`. -/
def Crossing.positive : Crossing → Bool
  | .abLeft => true
  | _ => false

/-- The generator reading uses the actual over-first sign in the chosen chart. -/
theorem positive_iff_det (s d : ℝ) (hd : 0 < d) (c : Crossing) :
    c.positive = true ↔ 0 < crossingDet s d c := by
  obtain ⟨hl, hr, ha, hb⟩ := crossingDet_sign s d hd
  cases c <;> simp [Crossing.positive, hl, not_lt_of_ge hr.le, not_lt_of_ge ha.le,
    not_lt_of_ge hb.le]

/-- Read crossing generators from the ordered sheets, exchanging adjacent sheets
at every crossing. The first Boolean is true at the first generator. -/
def read (order : Fin 3 → Fin 3) : List Crossing → Option (List (Bool × Bool))
  | [] => some []
  | c :: cs =>
    let adjacentPair (a b : Fin 3) := ((a, b) == c.sheets) || ((b, a) == c.sheets)
    if adjacentPair (order 0) (order 1) then
      (read (order ∘ Equiv.swap 0 1) cs).map ((true, c.positive) :: ·)
    else if adjacentPair (order 1) (order 2) then
      (read (order ∘ Equiv.swap 1 2) cs).map ((false, c.positive) :: ·)
    else none

/-- The common four-crossing word, its mixed R3 at the front in the negative-side reading,
and its all-negative R3 at the back in the positive-side reading. Both removals leave
the same word `2⁻ 1⁻`. -/
theorem reference_words :
    read ![1, 0, 2] [.abLeft, .bc, .ac, .abRight] =
      some [(true, true), (false, false), (true, false), (false, false)] ∧
    read ![1, 0, 2] [.ac, .bc, .abLeft, .abRight] =
      some [(false, false), (true, false), (false, true), (false, false)] ∧
    read ![1, 0, 2] [.abLeft, .abRight, .ac, .bc] =
      some [(true, true), (true, false), (false, false), (true, false)] ∧
    read ![1, 0, 2] [.ac, .bc] = some [(false, false), (true, false)] := by
  decide

end ExoticS4.Movie.ExceptionalTriple.MM6Reference
