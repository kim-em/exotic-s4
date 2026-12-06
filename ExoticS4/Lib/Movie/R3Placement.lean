module

public import ExoticS4.Lib.Movie.ExceptionalQuadruple
public import ExoticS4.Lib.Gl2.Tangle.Movie.R3Inputs

/-!
# Bordered braid R3 and its two independent signs

F 1272–1283; ETW 1473–1483 and 1571–1584. The three lifted graphs
have constant, independently specified depths. Both stills agree on the
exterior as framed strands. Reversing all depths exchanges the two
uniform crossing triples. Reversing only the middle blue arrow changes
the boundary from the grouped to the alternating ETW type.
-/

@[expose] public noncomputable section
namespace ExoticS4.Movie.R3Placement

open ExceptionalQuadruple (Plane planarDet)
open scoped ContDiff Topology

/-- The center strand moves only in the interior of the displayed rectangle. -/
def cutoff (y : ℝ) : ℝ := Real.smoothTransition (2 - 16 * y ^ 2)

theorem cutoff_core {y : ℝ} (h : y ^ 2 ≤ 1 / 16) : cutoff y = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem cutoff_exterior {y : ℝ} (h : 1 / 8 ≤ y ^ 2) : cutoff y = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- At the lower collar sites 0, 1, 2 are in increasing physical order.
The middle site has checkerboard label 2 in the three-strand complex. -/
def horizontal (s y : ℝ) : Fin 3 → ℝ
  | 0 => y
  | 1 => s * cutoff y
  | 2 => -y

/-- Constant depth in each sheet. High depth is the overpass. -/
def depth (positive : Bool) (i : Fin 3) : ℝ :=
  if positive then -(i.val : ℝ) else (i.val : ℝ)

/-- Lift of a regular still with the two ordered transverse coordinates
horizontal first, depth second. The physical vertical coordinate is y. -/
def tube (positive : Bool) (s y : ℝ) (i : Fin 3) (n : Plane) : Plane × ℝ :=
  ((horizontal s y i + n.1, y), depth positive i + n.2)

/-- The ordered transverse coordinates recover the displacement off a sheet. -/
def normal (positive : Bool) (s : ℝ) (i : Fin 3) (z : Plane × ℝ) : Plane :=
  (z.1.1 - horizontal s z.1.2 i, z.2 - depth positive i)

theorem normal_tube (b : Bool) (s y : ℝ) (i : Fin 3) (n : Plane) :
    normal b s i (tube b s y i n) = n := by simp [normal, tube]

theorem tube_normal (b : Bool) (s : ℝ) (i : Fin 3) (z : Plane × ℝ) :
    tube b s z.1.2 i (normal b s i z) = z := by simp [normal, tube]

theorem smooth_tube (b : Bool) (i : Fin 3) :
    ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × Plane => tube b p.1.1 p.1.2 i p.2) := by
  fin_cases i <;> fun_prop [tube, horizontal, cutoff]

theorem fixed_frame (b : Bool) (s y : ℝ) (i : Fin 3) (n : Plane) (h : 1 / 8 ≤ y ^ 2) :
    tube b s y i n = tube b 0 y i n := by
  fin_cases i <;> simp [tube, horizontal, cutoff_exterior h]

private theorem displacement (s y : ℝ) : |s * cutoff y| ≤ |s| := by
  have h : |cutoff y| ≤ 1 := (abs_of_nonneg (Real.smoothTransition.nonneg _)).trans_le
    (Real.smoothTransition.le_one _)
  simpa only [abs_mul, mul_one] using mul_le_mul_of_nonneg_left h (abs_nonneg s)

private theorem core_of_meeting {s y : ℝ} (hs : |s| ≤ 1 / 8) (h : |y| = |s * cutoff y|) :
    y ^ 2 < 1 / 16 := by
  have ha := h.le.trans ((displacement s y).trans hs)
  nlinarith [sq_abs y, sq_nonneg (1 / 8 - |y|), mul_nonneg (sub_nonneg.mpr ha)
    (add_nonneg (abs_nonneg y) (by norm_num : 0 ≤ (1 / 8 : ℝ)))]

/-- Complete list of the projected pair heights. The assertion includes
absence of additional crossings in either cutoff collar. At the positive
still the top-to-bottom word is 212; at the negative still it is 121. -/
theorem crossing_levels (s y : ℝ) (hs : |s| ≤ 1 / 8) :
    (horizontal s y 0 = horizontal s y 1 ↔ y = s) ∧
    (horizontal s y 0 = horizontal s y 2 ↔ y = 0) ∧
    (horizontal s y 1 = horizontal s y 2 ↔ y = -s) := by
  have hc : cutoff s = 1 := cutoff_core (by
    have ha := abs_le.mp hs
    nlinarith [mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr ha.1)])
  have hn : cutoff (-s) = 1 := by simpa [cutoff] using hc
  change (y = s * cutoff y ↔ _) ∧ (y = -y ↔ _) ∧ (s * cutoff y = -y ↔ _)
  refine ⟨⟨fun h => ?_, ?_⟩, by constructor <;> intro h <;> linarith, ⟨fun h => ?_, ?_⟩⟩
  · simpa [cutoff_core (core_of_meeting hs (congrArg abs h)).le] using h
  · rintro rfl
    simp [hc]
  · have hab : |y| = |s * cutoff y| := by rw [h, abs_neg]
    simpa [cutoff_core (core_of_meeting hs hab).le] using congrArg Neg.neg h.symm
  · rintro rfl
    simp [hn]

/-- Physical colors and orientation travel with the original sheet labels,
regardless of the change in vertical order of the three double points. -/
def tangent (middleDown : Bool) : Fin 3 → Plane
  | 0 => (1, 1)
  | 1 => if middleDown then (0, -1) else (0, 1)
  | 2 => (-1, 1)

/-- Actual sheet derivative in the core before a possible reversal of its parameter. -/
theorem core_derivative (s y : ℝ) (hy : y ^ 2 < 1 / 16) (i : Fin 3) :
    HasDerivAt (fun v => (horizontal s v i, v)) (tangent false i) y := by
  have hlt : ∀ᶠ v in 𝓝 y, v ^ 2 < 1 / 16 :=
    (continuousAt_id.pow 2).eventually_lt continuousAt_const hy
  have hnear : ∀ᶠ v in 𝓝 y, cutoff v = 1 := hlt.mono fun _ h => cutoff_core h.le
  fin_cases i
  · exact (hasDerivAt_id y).prodMk (hasDerivAt_id y)
  · exact (((hasDerivAt_const y s).prodMk (hasDerivAt_id y)).congr_of_eventuallyEq
      (hnear.mono (fun v h => by simp [horizontal, h])))
  · exact (hasDerivAt_id y).neg.prodMk (hasDerivAt_id y)

/-- Increasing the blue parameter follows the independently selected blue
orientation, including the reversed middle strand. -/
def blueCurve (s : ℝ) (down : Bool) (i : Fin 3) (u : ℝ) : Plane :=
  let y := if down && i == 1 then -u else u
  (horizontal s y i, y)

theorem blue_derivative (s u : ℝ) (hu : u ^ 2 < 1 / 16) (down : Bool) (i : Fin 3) :
    HasDerivAt (blueCurve s down i) (tangent down i) u := by
  cases down
  · exact core_derivative s u hu i
  · fin_cases i
    · exact core_derivative s u hu 0
    · change HasDerivAt (fun x : ℝ => (s * cutoff (-x), -x)) (0, -1) u
      apply ((hasDerivAt_const u s).prodMk (hasDerivAt_id u).neg).congr_of_eventuallyEq
      have hlt : ∀ᶠ v in 𝓝 u, v ^ 2 < 1 / 16 :=
        (continuousAt_id.pow 2).eventually_lt continuousAt_const hu
      exact hlt.mono fun v h => by simp [cutoff_core (y := -v) (by simpa using h.le)]
    · exact core_derivative s u hu 2

/-- Positions of the labelled sheets at the six actual ends. No cutoff event
or chart reindexing moves any of these points. -/
theorem end_positions (s : ℝ) :
    (horizontal s (-1) 0, horizontal s (-1) 1, horizontal s (-1) 2) = (-1, 0, 1) ∧
    (horizontal s 1 0, horizontal s 1 1, horizontal s 1 2) = (1, 0, -1) := by
  norm_num [horizontal, cutoff, Real.smoothTransition.zero_of_nonpos]

/-- Read the oriented overpass first in the actual projected plane. -/
def positiveCrossing (b down : Bool) (i j : Fin 3) : Bool :=
  if depth b j < depth b i then decide (0 < planarDet (tangent down i) (tangent down j))
  else decide (0 < planarDet (tangent down j) (tangent down i))

/-- Crossing determinant signs in either word, read for the three pairs
01, 02, 12. Reversing the middle blue arrow flips exactly its two crossings. -/
theorem crossing_signs (b down : Bool) :
    (positiveCrossing b down 0 1, positiveCrossing b down 0 2, positiveCrossing b down 1 2) =
      (if down then !b else b, b, if down then !b else b) := by
  cases b <;> cases down <;> norm_num [positiveCrossing, depth, tangent, planarDet]

/-- Oriented area in arbitrary smooth chart coordinates uses the actual
Jacobian at the crossing. -/
def jacobian (L : Plane →L[ℝ] Plane) : ℝ := planarDet (L (1, 0)) (L (0, 1))

theorem transformed_area (L : Plane →L[ℝ] Plane) (v w : Plane) :
    planarDet (L v) (L w) = jacobian L * planarDet v w := by
  have expand (z : Plane) : L z = z.1 • L (1, 0) + z.2 • L (0, 1) := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  rw [expand v, expand w]
  simp [planarDet, jacobian]
  ring

/-- The two actual tangent columns after applying a smooth planar chart
change at their common point. Common depth order is retained. -/
theorem placed_determinant (φ : Plane → Plane) (s y : ℝ) (hy : y ^ 2 < 1 / 16)
    (i j : Fin 3) (meet : horizontal s y i = horizontal s y j)
    (hφ : DifferentiableAt ℝ φ (horizontal s y i, y)) :
    planarDet (deriv (fun v => φ (horizontal s v i, v)) y)
        (deriv (fun v => φ (horizontal s v j, v)) y) =
      jacobian (fderiv ℝ φ (horizontal s y i, y)) * planarDet (tangent false i) (tangent false j) :=
  let L := fderiv ℝ φ (horizontal s y i, y)
  have hi := hφ.hasFDerivAt.comp_hasDerivAt_of_eq y (core_derivative s y hy i) rfl
  have hj := hφ.hasFDerivAt.comp_hasDerivAt_of_eq y (core_derivative s y hy j)
    (by rw [meet])
  (congrArg₂ planarDet hi.deriv hj.deriv).trans (transformed_area L _ _)

/-- Applying the inverse plane coordinates to the placed full normal germ
recovers both transverse components, including on the unchanged collar. -/
theorem placed_normal (φ : Plane ≃ Plane) (b : Bool) (s y : ℝ) (i : Fin 3) (n : Plane) :
    let z := tube b s y i n
    normal b s i (φ.symm (φ z.1), z.2) = n := by simp [normal_tube]

/-- Signs read from any three distinct depths when the sheets point up.
The active pairs are ordered 01, 02, 12. -/
def heightSigns (z : Fin 3 → ℝ) : Bool × Bool × Bool :=
  (decide (z 1 < z 0), decide (z 2 < z 0), decide (z 2 < z 1))

/-- Every genuine height ordering gives a compatible like-oriented braid
word; transitivity is the missing condition in the two excluded triples. -/
theorem heights_compatible (z : Fin 3 → ℝ) :
    Gl2.Tangle.MovieTool.R3Input.Compatible (heightSigns z).1
      (heightSigns z).2.1 (heightSigns z).2.2 := by
  simp only [heightSigns, Gl2.Tangle.MovieTool.R3Input.Compatible, decide_eq_decide]
  grind

/-- The crossing-sign reader of the oriented alternating triple cannot be passed
directly to the height-order predicate of the like-oriented braid model. -/
theorem alternating_incompatible (b : Bool) :
    ¬ Gl2.Tangle.MovieTool.R3Input.Compatible
      (positiveCrossing b true 0 1) (positiveCrossing b true 0 2)
      (positiveCrossing b true 1 2) := by
  cases b <;> norm_num [Gl2.Tangle.MovieTool.R3Input.Compatible, positiveCrossing,
    depth, tangent, planarDet]

/-- Outward arrows in the ordinary cyclic boundary order top-left to top-right,
then bottom-right to bottom-left. The top labels of the unsmoothed lift are
2,1,0 and the lower labels 0,1,2. -/
def outward (down : Bool) : Fin 6 → Bool
  | 0 => true | 1 => !down | 2 => true | 3 => false | 4 => down | 5 => false

theorem boundary_types :
    (List.ofFn (outward false) = [true, true, true, false, false, false]) ∧
    (List.ofFn (outward true) = [true, false, true, false, true, false]) := by decide

/-- The two ETW boundary types remain different after changing the initial marked
end, reversing its cyclic order, or reversing all three blue arrows. -/
theorem distinct_boundaries (origin : Fin 6) (reverseOrder flipBlue : Bool) :
    ∃ i : Fin 6, outward true i ≠
      (flipBlue ^^ outward false (if reverseOrder then origin - i else origin + i)) := by
  decide +revert

/-- Read the six physical ends for any of the eight choices of blue arrows.
The upper collar is encountered in sheet order 2,1,0; the lower collar in
the same sheet order traversed around the boundary, with reversed normal. -/
def boundaryWord (up : Fin 3 → Bool) : Fin 6 → Bool
  | 0 => up 2 | 1 => up 1 | 2 => up 0 | 3 => !(up 2) | 4 => !(up 1) | 5 => !(up 0)

/-- Whether a cyclic shift gives the specified ETW reference boundary. -/
def hasBoundary (up : Fin 3 → Bool) (alternating : Bool) : Prop :=
  ∃ origin : Fin 6, ∀ i : Fin 6, boundaryWord up i = outward alternating (i + origin)

/-- The alternating case occurs exactly when the middle direction differs
from both outside strands. All other choices have a grouped cyclic boundary.
This classification is independent of which of the six depth orders is used. -/
theorem classify_boundary (up : Fin 3 → Bool) :
    (hasBoundary up true ↔ up 0 = up 2 ∧ up 1 ≠ up 0) ∧
    (hasBoundary up false ↔ ¬ (up 0 = up 2 ∧ up 1 ≠ up 0)) := by
  unfold hasBoundary
  decide +revert

end ExoticS4.Movie.R3Placement
