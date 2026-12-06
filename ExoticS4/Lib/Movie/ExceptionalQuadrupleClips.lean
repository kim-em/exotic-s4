module

public import ExoticS4.Lib.Movie.ExceptionalQuadrupleStills

/-!
# Local R3 charts on the two sides of MM10

F l.596–601 and Bar-Natan Fig. 12, l.1285–1291 and 1313–1319.
The omission label of each R3 determines an affine, increasing-height
coordinate change. It matches the three planar equations to the ordinary
R3 equations, tracks their ordered normal coordinates, and avoids the
fourth sheet in an open neighborhood of the event.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.ExceptionalQuadruple

open Set
open scoped ContDiff

/-- Select the three participating sheets in depth order. -/
def r3Active : Fin 4 → Fin 3 → Fin 4
  | 0 => ![1, 2, 3]
  | 1 => ![0, 2, 3]
  | 2 => ![0, 1, 3]
  | 3 => ![0, 1, 2]

/-- The active labels are precisely the complement of the omitted sheet. -/
theorem mem_range_r3Active (i j : Fin 4) : j ∈ range (r3Active i) ↔ j ≠ i := by
  fin_cases i <;> fin_cases j <;> decide

/-- The chart is ordered in `(t,x,y)`. It leaves physical depth available for
remembering the original four-sheet labels. -/
def r3Coordinates (m r s : ℝ) : Fin 4 → ℝ × Plane → ℝ × Plane
  | 0, (t, x, y) => ((1 + r) * t - s, y - x - t, (m - 1) * x)
  | 1, (t, x, y) => ((m + r) * t - s, m * (y - x - t), (m - 1) * y)
  | 2, (t, x, y) => (r * t - s, -(m * x), -y)
  | 3, q => q

/-- Inverse height–projection coordinates for each labelled event. -/
def r3CoordinatesInv (m r s : ℝ) : Fin 4 → ℝ × Plane → ℝ × Plane
  | 0, (t', x', y') =>
    let t := (t' + s) / (1 + r)
    let x := y' / (m - 1)
    (t, x, x' + x + t)
  | 1, (t', x', y') =>
    let t := (t' + s) / (m + r)
    let y := y' / (m - 1)
    (t, y - t - x' / m, y)
  | 2, (t', x', y') => ((t' + s) / r, -x' / m, -y')
  | 3, q => q

/-- A smooth global chart for the three affine equations at each event.
Restriction to the spectator-free neighborhood gives the local R3 chart. -/
def r3Chart {m r : ℝ} (hm : 1 < m) (hr : 0 < r) (s : ℝ) (i : Fin 4) :
    (ℝ × Plane) ≃ₜ (ℝ × Plane) where
  toFun := r3Coordinates m r s i
  invFun := r3CoordinatesInv m r s i
  left_inv q := by
    have hm₀ : m ≠ 0 := by linarith
    have hm₁ : m - 1 ≠ 0 := by linarith
    have hr₁ : 1 + r ≠ 0 := by linarith
    have hmr : m + r ≠ 0 := by linarith
    fin_cases i <;> rcases q with ⟨t, x, y⟩ <;>
      simp only [r3Coordinates, r3CoordinatesInv, Prod.ext_iff] <;>
      (constructor <;> (try constructor)) <;> field_simp [hm₀, hm₁, hr₁, hmr, hr.ne']
    all_goals ring
  right_inv q := by
    have hm₀ : m ≠ 0 := by linarith
    have hm₁ : m - 1 ≠ 0 := by linarith
    have hr₁ : 1 + r ≠ 0 := by linarith
    have hmr : m + r ≠ 0 := by linarith
    fin_cases i <;> rcases q with ⟨t, x, y⟩ <;>
      simp only [r3Coordinates, r3CoordinatesInv, Prod.ext_iff] <;>
      (constructor <;> (try constructor)) <;> field_simp [hm₀, hm₁, hr₁, hmr, hr.ne']
    all_goals ring
  continuous_toFun := by
    fin_cases i <;> fun_prop [r3Coordinates]
  continuous_invFun := by
    fin_cases i <;> fun_prop [r3CoordinatesInv]

/-- The chart and its inverse are jointly smooth in height and the two still coordinates. -/
theorem smooth_r3Chart {m r : ℝ} (hm : 1 < m) (hr : 0 < r) (s : ℝ) (i : Fin 4) :
    ContDiff ℝ ∞ (r3Chart hm hr s i) ∧ ContDiff ℝ ∞ (r3Chart hm hr s i).symm := by
  change ContDiff ℝ ∞ (r3Coordinates m r s i) ∧ ContDiff ℝ ∞ (r3CoordinatesInv m r s i)
  fin_cases i <;> constructor <;> fun_prop [r3Coordinates, r3CoordinatesInv]

/-- In each chart the new height is independent of the projected point, is
increasing, and vanishes at the assigned R3 event. -/
theorem r3Chart_height {m r : ℝ} (hm : 1 < m) (hr : 0 < r) (s : ℝ) (i : Fin 4) :
    ∃ a > (0 : ℝ), ∀ q : ℝ × Plane,
      (r3Chart hm hr s i q).1 = a * (q.1 - heightSlopeTriple m r s i) := by
  have hr₁ : 1 + r ≠ 0 := by linarith
  have hmr : m + r ≠ 0 := by linarith
  have hcomm : r + 1 = 1 + r := add_comm r 1
  fin_cases i
  · refine ⟨1 + r, by linarith, ?_⟩
    rintro ⟨t, x, y⟩
    change (1 + r) * t - s = (1 + r) * (t - s / (r + 1))
    rw [hcomm]
    field_simp
  · refine ⟨m + r, by linarith, ?_⟩
    rintro ⟨t, x, y⟩
    change (m + r) * t - s = (m + r) * (t - s / (m + r))
    field_simp
  · refine ⟨r, hr, ?_⟩
    rintro ⟨t, x, y⟩
    change r * t - s = r * (t - s / r)
    field_simp [hr.ne']
  · exact ⟨1, one_pos, fun q => by simp [r3Chart, r3Coordinates, heightSlopeTriple]⟩

/-- The signed scale applied to the first coordinate of each ordered normal
map. The other normal coordinate is depth relative to the labelled sheet. -/
def r3NormalScale (m : ℝ) : Fin 4 → Fin 3 → ℝ
  | 0 => ![m - 1, 1, -1]
  | 1 => ![m - 1, m, -1]
  | 2 => ![-1, -m, -1]
  | 3 => ![1, 1, 1]

/-- The signed gauge of the ordered normal coordinates is invertible. -/
theorem r3NormalScale_ne_zero {m : ℝ} (hm : 1 < m) (i : Fin 4) (j : Fin 3) :
    r3NormalScale m i j ≠ 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [r3NormalScale] <;> linarith

/-- An ordinary R3 equation in the reference chart's depth order. -/
def ordinaryR3Equation (t : ℝ) (j : Fin 3) (p : Plane) : ℝ :=
  sheetEquation 2 0 t (j.castLE (by decide)) p

/-- The ambient chart identifies the planar equation of each active sheet
with the ordinary R3 equation up to its explicit signed gauge. -/
theorem r3Chart_equation {m r : ℝ} (hm : 1 < m) (hr : 0 < r) (s : ℝ)
    (i : Fin 4) (j : Fin 3) (q : ℝ × Plane) :
    let z := r3Chart hm hr s i q
    ordinaryR3Equation z.1 j z.2 =
      r3NormalScale m i j * heightSlopeEquation m r s q.1 (r3Active i j) q.2 := by
  rcases q with ⟨t, x, y⟩
  fin_cases i <;> fin_cases j <;>
    simp [r3Chart, r3Coordinates, ordinaryR3Equation, heightSlopeEquation, sheetEquation,
      r3Active, r3NormalScale] <;> ring

/-- Every participating still strand maps exactly to the corresponding
ordinary R3 strand at the reparametrized height. This identifies the whole
strand in the chart in both directions. -/
theorem r3Chart_active_iff {m r : ℝ} (hm : 1 < m) (hr : 0 < r) (s : ℝ)
    (i : Fin 4) (j : Fin 3) (q : ℝ × Plane) :
    let z := r3Chart hm hr s i q
    (∃ x, (heightSlopeSheet m r s (r3Active i j) (x, q.1)).1.1 = q.2) ↔
      ∃ x, (sheet 2 0 (j.castLE (by decide)) (x, z.1)).1.1 = z.2 := by
  dsimp only
  rw [mem_heightSlopeSheet_iff, mem_projected_sheet_iff]
  change _ ↔ ordinaryR3Equation (r3Chart hm hr s i q).1 j (r3Chart hm hr s i q).2 = 0
  rw [r3Chart_equation, mul_eq_zero, or_iff_right (r3NormalScale_ne_zero hm i j)]

/-- In the reference still the vertical strand uses its second planar
coordinate. The horizontal and diagonal strands use their first coordinate. -/
def ordinaryR3Source (j : Fin 3) (p : Plane) : ℝ := if j = 1 then p.2 else p.1

/-- The source orientation gauges of the three active strands. In particular,
the omitted-sheet cases have different orientation data even though the
charts all preserve height order. -/
def r3SourceScale (m : ℝ) : Fin 4 → Fin 3 → ℝ
  | 0 => ![1, m - 1, m - 1]
  | 1 => ![-m, m - 1, m * (m - 1)]
  | 2 => ![-m, -1, -m]
  | 3 => ![1, 1, 1]

/-- The source coordinate of the chart image of one point on an active lifted strand. -/
def r3SourceRead (m r s t : ℝ) (i : Fin 4) (j : Fin 3) (x : ℝ) : ℝ :=
  ordinaryR3Source j
    (r3Coordinates m r s i (t, (heightSlopeSheet m r s (r3Active i j) (x, t)).1.1)).2

/-- The chart reports each strand's exact source orientation, using its
original increasing source parameter. -/
theorem r3SourceRead_eq (m r s t : ℝ) (i : Fin 4) (j : Fin 3) (x : ℝ) :
    r3SourceRead m r s t i j x = r3SourceRead m r s t i j 0 + r3SourceScale m i j * x := by
  fin_cases i <;> fin_cases j <;>
    norm_num [r3SourceRead, ordinaryR3Source, r3Coordinates, r3Active, heightSlopeSheet, sheet,
      r3SourceScale] <;> ring

/-- These gauges are nonzero throughout the two-parameter chamber. -/
theorem r3SourceScale_ne_zero {m : ℝ} (hm : 1 < m) (i : Fin 4) (j : Fin 3) :
    r3SourceScale m i j ≠ 0 := by
  have hm₀ : m ≠ 0 := by linarith
  have hm₁ : m - 1 ≠ 0 := by linarith
  fin_cases i <;> fin_cases j <;> simp [r3SourceScale, hm₀, hm₁]

/-- Planar determinant of the affine change at any fixed height. Its sign
records whether the local R3 drawing is mirrored. -/
def r3PlanarScale (m : ℝ) : Fin 4 → ℝ
  | 0 => -(m - 1)
  | 1 => -(m * (m - 1))
  | 2 => m
  | 3 => 1

/-- Transport both still tangent vectors by the planar linear part. This
computes the crossing orientation change for every pair. -/
theorem r3PlanarDet_eq (m r : ℝ) (i : Fin 4) (v w : Plane) :
    planarDet (r3Coordinates m r 0 i (0, v)).2 (r3Coordinates m r 0 i (0, w)).2 =
      r3PlanarScale m i * planarDet v w := by
  fin_cases i <;> rcases v with ⟨x, y⟩ <;> rcases w with ⟨a, b⟩ <;>
    simp [r3PlanarScale, r3Coordinates, planarDet] <;> ring

/-- The labelled tangent in the local R3 chart is the ordinary oriented
reference tangent multiplied by the same scale as its source coordinate. -/
theorem r3Direction_eq (m r : ℝ) (i : Fin 4) (j : Fin 3) :
    (r3Coordinates m r 0 i (0, direction m (r3Active i j))).2 =
      r3SourceScale m i j • direction 2 (j.castLE (by decide)) := by
  fin_cases i <;> fin_cases j <;>
    norm_num [r3Coordinates, r3Active, direction, r3SourceScale, Prod.ext_iff]
  ring

/-- Read the defining coordinates in the original physical depth labels. -/
def affineMM10Normal (m r s : ℝ) (i : Fin 4) (q : (ℝ × Plane) × ℝ) : Plane :=
  (heightSlopeEquation m r s q.1.1 i q.1.2, q.2 - (i.val : ℝ))

/-- The two defining equations cut out the actual lift, with the original
sheet label in the depth coordinate. -/
theorem affineMM10Normal_zero_iff (m r s : ℝ) (i : Fin 4) (q : (ℝ × Plane) × ℝ) :
    affineMM10Normal m r s i q = 0 ↔
      ∃ x, heightSlopeSheet m r s i (x, q.1.1) = ((q.1.2, q.1.1), q.2) := by
  rcases q with ⟨⟨t, p⟩, w⟩
  have coords (x : ℝ) : (heightSlopeSheet m r s i (x, t)).1.2 = t ∧
      (heightSlopeSheet m r s i (x, t)).2 = (i.val : ℝ) := by
    fin_cases i <;> norm_num [heightSlopeSheet, sheet]
  change (heightSlopeEquation m r s t i p, w - (i.val : ℝ)) = 0 ↔ _
  simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, sub_eq_zero, coords, and_true]
  rw [← mem_heightSlopeSheet_iff m r s t i p]
  constructor
  · rintro ⟨⟨x, hx⟩, hw⟩
    exact ⟨x, Prod.ext_iff.mp hx, hw.symm⟩
  · rintro ⟨x, hx, hw⟩
    exact ⟨⟨x, Prod.ext_iff.mpr hx⟩, hw.symm⟩

/-- On the whole ambient event chart the change pulls back both defining
coordinates, including the depth framing away from the actual sheet. -/
theorem r3Chart_normal {m r : ℝ} (hm : 1 < m) (hr : 0 < r) (s : ℝ)
    (i : Fin 4) (j : Fin 3) (q : (ℝ × Plane) × ℝ) :
    let z := r3Chart hm hr s i q.1
    let N := affineMM10Normal m r s (r3Active i j) q
    (ordinaryR3Equation z.1 j z.2, q.2 - ((r3Active i j).val : ℝ)) =
      (r3NormalScale m i j * N.1, N.2) :=
  Prod.ext (r3Chart_equation hm hr s i j q.1) rfl

/-- The fourth sheet is absent in an open projected neighborhood of the
labelled triple event at nonzero outer time. -/
theorem exists_r3Neighborhood {m r s : ℝ} (hm : 1 < m) (hr : 0 < r) (hs : s ≠ 0)
    (i : Fin 4) :
    ∃ U : Set (ℝ × Plane), IsOpen U ∧
      (heightSlopeTriple m r s i, heightSlopePoint m r s i) ∈ U ∧
      ∀ q ∈ U, ¬∃ x, (heightSlopeSheet m r s i (x, q.1)).1.1 = q.2 := by
  let f (q : ℝ × Plane) := heightSlopeEquation m r s q.1 i q.2
  have hf : Continuous f := by
    fin_cases i <;> simp only [f, heightSlopeEquation, sheetEquation] <;> fun_prop
  refine ⟨f ⁻¹' {0}ᶜ, isClosed_singleton.isOpen_compl.preimage hf, ?_, ?_⟩
  · change f (heightSlopeTriple m r s i, heightSlopePoint m r s i) ≠ 0
    intro hi
    have ht := (heightSlope_triple_iff hm hr s _ _ i).mpr ⟨rfl, rfl⟩
    have hAll (j : Fin 4) : heightSlopeEquation m r s (heightSlopeTriple m r s i)
        j (heightSlopePoint m r s i) = 0 := by
      by_cases h : j = i
      · subst j
        exact hi
      · exact ht j h
    exact hs ((heightSlope_quadruple_iff m r s _ _).mp hAll).1
  · intro q hq
    exact fun hx => hq ((mem_heightSlopeSheet_iff m r s q.1 i q.2).mp hx)

/-- No two of the four event heights coincide on either side of the
quadruple event. -/
theorem injective_heightSlopeTriple {m r s : ℝ} (hm : 1 < m) (hr : 0 < r)
    (hs : s ≠ 0) : Function.Injective (heightSlopeTriple m r s) := by
  intro i j h
  rcases lt_or_gt_of_ne hs with hneg | hpos
  · obtain ⟨ha, hb, hc⟩ := heightSlope_order_neg hm hr hneg
    fin_cases i <;> fin_cases j <;> try rfl
    all_goals simp only [heightSlopeTriple] at h ha hb hc
    all_goals (exfalso; linarith)
  · obtain ⟨ha, hb, hc⟩ := heightSlope_order_pos hm hr hpos
    fin_cases i <;> fin_cases j <;> try rfl
    all_goals simp only [heightSlopeTriple] at h ha hb hc
    all_goals (exfalso; linarith)

/-- Each ordinary R3 chart can be cut in a height band containing just its
own triple height (F l.596–601). -/
theorem exists_r3HeightBand {m r s : ℝ} (hm : 1 < m) (hr : 0 < r) (hs : s ≠ 0)
    (i : Fin 4) : ∃ ε > (0 : ℝ), ∀ j : Fin 4,
      heightSlopeTriple m r s j ∈ Metric.ball (heightSlopeTriple m r s i) ε ↔ j = i := by
  let other := heightSlopeTriple m r s '' {j | j ≠ i}
  have hc : IsClosed other := ((Set.toFinite {j : Fin 4 | j ≠ i}).image _).isClosed
  have hmem : heightSlopeTriple m r s i ∈ otherᶜ := by
    rintro ⟨j, hj, heq⟩
    exact hj (injective_heightSlopeTriple hm hr hs heq)
  obtain ⟨ε, hp, hsub⟩ := Metric.isOpen_iff.mp hc.isOpen_compl _ hmem
  refine ⟨ε, hp, fun j => ⟨fun hj => ?_, fun h => h ▸ Metric.mem_ball_self hp⟩⟩
  by_contra hne
  exact hsub hj ⟨j, hne, rfl⟩

end ExoticS4.Movie.ExceptionalQuadruple
