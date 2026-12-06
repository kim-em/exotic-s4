module

public import ExoticS4.Lib.Movie.ExceptionalQuadrupleFamily
import Mathlib.Topology.Instances.Sign

/-!
# Crossing order of the two-parameter MM10 stills

F l.599–601 and Bar-Natan Fig. 12, l.1285–1291 and 1313–1319.
The six labelled pairwise crossings of a regular still have a constant
order on each oriented strand when the height varies continuously in one
of the gaps between successive Reidemeister III levels.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.ExceptionalQuadruple

open Set

/-- Source coordinate on the first sheet of its crossing with the second
sheet in the specified still. -/
def crossingSource (m r s t : ℝ) (i j : Fin 4) : ℝ :=
  ![![0, 0, -t, (r * t - s) / m],
    ![0, 0, t, s - r * t],
    ![-t, 0, 0, ((r + 1) * t - s) / (m - 1)],
    ![(r * t - s) / m, 0, ((r + 1) * t - s) / (m - 1), 0]] i j

/-- Each pair of distinct strands has exactly the indicated crossing. -/
theorem stillCrossing_iff {m : ℝ} (hm : 1 < m) (r s t : ℝ)
    {i j : Fin 4} (hij : i ≠ j) (u v : ℝ) :
    (heightSlopeSheet m r s i (u, t)).1.1 = (heightSlopeSheet m r s j (v, t)).1.1 ↔
      u = crossingSource m r s t i j ∧ v = crossingSource m r s t j i := by
  have hm₀ : m ≠ 0 := by linarith
  have hm₁ : m - 1 ≠ 0 := sub_ne_zero.mpr hm.ne'
  fin_cases i <;> fin_cases j <;> try contradiction
  all_goals norm_num [heightSlopeSheet, sheet, crossingSource, Prod.ext_iff,
    eq_div_iff hm₀, eq_div_iff hm₁]
  all_goals grind

/-- Moving within the chamber moves the named crossings continuously. -/
theorem continuous_crossingSource {P : Type*} [TopologicalSpace P] {m r s t : P → ℝ}
    (hm : ∀ p, 1 < m p) (hmc : Continuous m) (hrc : Continuous r)
    (hsc : Continuous s) (htc : Continuous t) (i j : Fin 4) :
    Continuous fun p => crossingSource (m p) (r p) (s p) (t p) i j := by
  have hm₀ (p : P) : m p ≠ 0 := by linarith [hm p]
  have hm₁ (p : P) : m p - 1 ≠ 0 := sub_ne_zero.mpr (hm p).ne'
  fin_cases i <;> fin_cases j <;> simp only [crossingSource] <;> fun_prop

/-- Crossings of different pairs on the same strand cannot coincide at a
regular level. Their coincidence is a three-sheet incidence. -/
theorem crossingSource_ne_of_regular {m r s t : ℝ} (hm : 1 < m) (hr : 0 < r)
    (ht : ∀ l, t ≠ heightSlopeTriple m r s l)
    {i j k : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    crossingSource m r s t i j ≠ crossingSource m r s t i k := by
  intro he
  obtain ⟨l, hl⟩ : ∃ l : Fin 4, ∀ a ≠ l, a = i ∨ a = j ∨ a = k := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> first | contradiction | decide
  let point := (heightSlopeSheet m r s i (crossingSource m r s t i j, t)).1.1
  have on_i : heightSlopeEquation m r s t i point = 0 :=
    (mem_heightSlopeSheet_iff m r s t i point).mp ⟨_, rfl⟩
  have on_j : heightSlopeEquation m r s t j point = 0 :=
    (mem_heightSlopeSheet_iff m r s t j point).mp
      ⟨_, ((stillCrossing_iff hm r s t hij _ _).mpr ⟨rfl, rfl⟩).symm⟩
  have on_k : heightSlopeEquation m r s t k point = 0 :=
    (mem_heightSlopeSheet_iff m r s t k point).mp
      ⟨_, ((stillCrossing_iff hm r s t hik _ _).mpr ⟨he, rfl⟩).symm⟩
  have htriple (a : Fin 4) (ha : a ≠ l) : heightSlopeEquation m r s t a point = 0 := by
    rcases hl a ha with rfl | rfl | rfl
    · exact on_i
    · exact on_j
    · exact on_k
  exact ht l ((heightSlope_triple_iff hm hr s t point l).mp htriple).1

/-- No two crossings exchange order along any oriented strand in a
connected family of regular stills in the chamber. -/
theorem stillCrossing_order {P : Type*} [TopologicalSpace P] [PreconnectedSpace P]
    {m r s t : P → ℝ} (hm : ∀ p, 1 < m p) (hr : ∀ p, 0 < r p)
    (hmc : Continuous m) (hrc : Continuous r) (hsc : Continuous s) (htc : Continuous t)
    (ht : ∀ p l, t p ≠ heightSlopeTriple (m p) (r p) (s p) l)
    (p q : P) {i j k : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    crossingSource (m p) (r p) (s p) (t p) i j < crossingSource (m p) (r p) (s p) (t p) i k ↔
      crossingSource (m q) (r q) (s q) (t q) i j <
        crossingSource (m q) (r q) (s q) (t q) i k := by
  let f (b : P) := crossingSource (m b) (r b) (s b) (t b) i k -
    crossingSource (m b) (r b) (s b) (t b) i j
  have hc : Continuous f := (continuous_crossingSource hm hmc hrc hsc htc i k).sub
    (continuous_crossingSource hm hmc hrc hsc htc i j)
  have hne (b : P) : f b ≠ 0 :=
    sub_ne_zero.mpr (crossingSource_ne_of_regular (hm b) (hr b) (ht b) hij hik hjk).symm
  have hs := isPreconnected_univ.sign_eq_of_continuousOn hc.continuousOn
    (fun b _ => hne b) (mem_univ p) (mem_univ q)
  simp_rw [← sub_pos (b := crossingSource _ _ _ _ i j)]
  change 0 < f p ↔ 0 < f q
  rw [← sign_eq_one_iff, ← sign_eq_one_iff, hs]

/-- Choose a regular level below, between or above the four positive-side events. -/
def positiveGapHeight (m r s : ℝ) (j : Fin 5) : ℝ :=
  let h := heightSlopeTriple m r s
  ![-1, h 1 / 2, (h 1 + h 0) / 2, (h 0 + h 2) / 2, h 2 + 1] j

private theorem positiveGapHeight_regular {m r s : ℝ} (hm : 1 < m) (hr : 0 < r)
    (hs : 0 < s) (j : Fin 5) (l : Fin 4) :
    positiveGapHeight m r s j ≠ heightSlopeTriple m r s l := by
  obtain ⟨h₁, h₂, h₃⟩ := heightSlope_order_pos hm hr hs
  norm_num [heightSlopeTriple] at h₁ h₂ h₃
  fin_cases j <;> fin_cases l <;> norm_num [positiveGapHeight, heightSlopeTriple] <;> try linarith
  exact ⟨hs.ne', by linarith⟩

private theorem heightSlopeTriple_neg (m r s : ℝ) (l : Fin 4) :
    heightSlopeTriple m r (-s) l = -heightSlopeTriple m r s l := by
  fin_cases l <;> simp [heightSlopeTriple, neg_div]

/-- A continuous choice of regular height in each of the five gaps.
The positions are listed upward for positive outer time and downward
for negative outer time, as in the two sides of the circular clip. -/
def gapHeight (m r s : ℝ) (j : Fin 5) : ℝ :=
  if 0 < s then positiveGapHeight m r s j else -positiveGapHeight m r (-s) j

private theorem gapHeight_regular {m r s : ℝ} (hm : 1 < m) (hr : 0 < r)
    (hs : s ≠ 0) (j : Fin 5) (l : Fin 4) :
    gapHeight m r s j ≠ heightSlopeTriple m r s l := by
  by_cases hpos : 0 < s
  · simpa only [gapHeight, ite_eq_left hpos] using positiveGapHeight_regular hm hr hpos j l
  · have hneg : 0 < -s := neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hpos) hs)
    intro he
    rw [gapHeight, ite_eq_right hpos] at he
    exact positiveGapHeight_regular hm hr hneg j l (by
      simpa only [neg_neg, heightSlopeTriple_neg] using congrArg (fun x : ℝ => -x) he)

private theorem continuous_positiveGapHeight (s : ℝ) (j : Fin 5) :
    Continuous fun p : heightSlopeFamily.Parameter => positiveGapHeight p.val.1 p.val.2 s j := by
  have hm (p : heightSlopeFamily.Parameter) : 1 < p.val.1 := p.prop.1
  have hr (p : heightSlopeFamily.Parameter) : 0 < p.val.2 := p.prop.2
  have hmr (p : heightSlopeFamily.Parameter) : p.val.1 + p.val.2 ≠ 0 := by
    linarith [hm p, hr p]
  have hr₁ (p : heightSlopeFamily.Parameter) : p.val.2 + 1 ≠ 0 := by
    linarith [hr p]
  have hr₀ (p : heightSlopeFamily.Parameter) : p.val.2 ≠ 0 := (hr p).ne'
  fin_cases j <;> simp only [positiveGapHeight, heightSlopeTriple, Matrix.cons_val_zero,
    Fin.zero_eta] <;> fun_prop

/-- Across the entire two-parameter chamber, every labelled strand sees
its crossings in reference order in each of the regular scenes on both
sides of the move. The projected signs at these scenes are given by
`heightSlope_crossing_sign`. -/
theorem gapCrossing_order_reference {s : ℝ} (hs : s ≠ 0) (stage : Fin 5)
    (p : heightSlopeFamily.Parameter)
    {i j k : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    let t := gapHeight p.val.1 p.val.2 s stage
    let t₀ := gapHeight 2 1 s stage
    crossingSource p.val.1 p.val.2 s t i j < crossingSource p.val.1 p.val.2 s t i k ↔
      crossingSource 2 1 s t₀ i j < crossingSource 2 1 s t₀ i k := by
  have ht : Continuous fun q : heightSlopeFamily.Parameter =>
      gapHeight q.val.1 q.val.2 s stage := by
    by_cases hpos : 0 < s
    · simpa only [gapHeight, ite_eq_left hpos] using continuous_positiveGapHeight s stage
    · simpa only [gapHeight, ite_eq_right hpos, Pi.neg_def] using
        (continuous_positiveGapHeight (-s) stage).neg
  exact (@stillCrossing_order heightSlopeFamily.Parameter heightSlopeFamily.topology
    heightSlopeFamily.preconnected _ _ _ _) (fun q => q.prop.1) (fun q => q.prop.2)
    continuous_subtypeVal.fst continuous_subtypeVal.snd continuous_const ht
    (fun q => gapHeight_regular q.prop.1 q.prop.2 hs stage)
    p heightSlopeFamily.reference hij hik hjk

end ExoticS4.Movie.ExceptionalQuadruple
