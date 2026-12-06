module

public import ExoticS4.Lib.Movie.ExceptionalQuadrupleWord

/-!
# Stationary framed end collars for the affine MM10 reference movie

F lines 596–601 and Bar-Natan Fig. 12. A common cutoff outside all six
crossings straightens both braid ends for every outer time and height in
the reference window. The lateral graph equation and depth offset provide
the complete ordered normal coordinates on those collars.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.ExceptionalQuadruple.ReferenceWord.Placed

open scoped ContDiff

/-- Lateral position of each affine strand at a given braid coordinate.
The four graph formulas use the geometric coordinates (lateral, axis), in
the original orientation of the plane. -/
def graph (s t b : ℝ) : Fin 4 → ℝ :=
  ![b, -5 * b / 7, -t, (-5 * b - 12 * s + 12 * t) / 19]

/-- This cutoff keeps the six crossings and is zero on both end collars. -/
def cutoff (b : ℝ) : ℝ := Real.smoothTransition ((289 - b ^ 2) / 33)

/-- The outer-time and height offsets taper to zero before the two ends.
All graph strands therefore use the same collar for the entire comparison. -/
def collaredGraph (s t b : ℝ) (i : Fin 4) : ℝ := graph (cutoff b * s) (cutoff b * t) b i

/-- Full ordered graph normal, including lateral displacement and depth, on
the ambient tube rather than only on its zero locus. -/
def normal (s t b : ℝ) (i : Fin 4) (lateral depth : ℝ) : ℝ × ℝ :=
  (lateral - collaredGraph s t b i, depth - (i.val : ℝ))

/-- The graph coordinate is the lateral coordinate of the actual lifted strand. -/
theorem graph_eq (s t b : ℝ) (i : Fin 4) :
    graph s t b i = lateral (heightSlopeSheet 2 1 s i (sourceAtAxis s t b i, t)).1.1 := by
  fin_cases i <;> norm_num [graph, lateral, heightSlopeSheet, sheet, sourceAtAxis] <;> ring

/-- The entire crossing region is unchanged. -/
theorem cutoff_core {b : ℝ} (hb : |b| ≤ 16) : cutoff b = 1 :=
  Real.smoothTransition.one_of_one_le (by
    nlinarith [sq_abs b, mul_self_le_mul_self (abs_nonneg b) hb])

/-- Both ends are fixed beyond the transition region. -/
theorem cutoff_end {b : ℝ} (hb : 17 ≤ |b|) : cutoff b = 0 :=
  Real.smoothTransition.zero_of_nonpos (by
    nlinarith [sq_abs b, mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 17) hb])

/-- Smooth lifted strands over the whole parameter and height window. -/
theorem smooth_collaredGraph (i : Fin 4) :
    ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ => collaredGraph z.1 z.2.1 z.2.2 i) := by
  fin_cases i <;> dsimp [collaredGraph, graph, cutoff] <;> fun_prop

/-- Throughout the full reference band each pair meets strictly between
the two core cuts. The outermost possible coordinate has magnitude 74/5. -/
theorem crossing_in_core {s t b : ℝ} (hs : |s| ≤ 1) (ht : |t| ≤ 2)
    {i j : Fin 4} (hij : i ≠ j) (he : graph s t b i = graph s t b j) : |b| < 16 := by
  have hst := And.intro (abs_le.mp hs) (abs_le.mp ht)
  fin_cases i <;> fin_cases j <;> norm_num [graph, abs_lt] at * <;> constructor <;> linarith

private theorem abs_cutoff_mul_le (b a : ℝ) : |cutoff b * a| ≤ |a| := by
  simpa only [cutoff, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)] using
    mul_le_of_le_one_left (abs_nonneg a) (Real.smoothTransition.le_one _ : cutoff b ≤ 1)

/-- The tapered family has exactly the original projected crossings,
including in the transition regions of its two fixed collars. -/
theorem collared_crossing_iff {s t : ℝ} (hs : |s| ≤ 1) (ht : |t| ≤ 2)
    (b : ℝ) {i j : Fin 4} (hij : i ≠ j) :
    collaredGraph s t b i = collaredGraph s t b j ↔ graph s t b i = graph s t b j := by
  by_cases hb : |b| ≤ 16
  · simp [collaredGraph, cutoff_core hb]
  · exact iff_of_false
      (fun he => hb (crossing_in_core ((abs_cutoff_mul_le b s).trans hs)
        ((abs_cutoff_mul_le b t).trans ht) hij he).le)
      (fun he => hb (crossing_in_core hs ht hij he).le)

/-- The two ordered defining functions agree on the entire central band,
including off each sheet, with the untapered affine lifted graph. -/
theorem normal_core (s t b : ℝ) (hb : |b| ≤ 16) (i : Fin 4) (y d : ℝ) :
    normal s t b i y d = (y - graph s t b i, d - (i.val : ℝ)) := by
  simp [normal, collaredGraph, cutoff_core hb]

/-- All reference movies and adjacent pieces use exactly the same full
normal maps on the padded end collars, for every outer time and height. -/
theorem normal_collar (s t s' t' b : ℝ) (hb : 17 ≤ |b|) (i : Fin 4) (y d : ℝ) :
    normal s t b i y d = normal s' t' b i y d := by
  simp [normal, collaredGraph, cutoff_end hb]

/-- Replacing the reference sheets with the collared graphs preserves every
labelled triple incidence in the entire height window. -/
theorem collared_triple_iff {s t : ℝ} (hs : |s| ≤ 1) (ht : |t| ≤ 2)
    (i : Fin 4) (b : ℝ) :
    (∀ j : Fin 3, collaredGraph s t b (i.succAbove j) = collaredGraph s t b (i.succAbove 0)) ↔
      ∀ j : Fin 3, graph s t b (i.succAbove j) = graph s t b (i.succAbove 0) := by
  apply forall_congr'
  exact fun j => if h : i.succAbove j = i.succAbove 0 then by simp [h]
    else collared_crossing_iff hs ht b h

/-- A depth cutoff separates the fourth sheet from the first three on open tubes. -/
def depthWeight (d : ℝ) : ℝ := Real.smoothTransition (2 * (d - 9 / 4))

/-- On a tube of radius one quarter the weight is constant, including off the sheet. -/
theorem depthWeight_tube (i : Fin 4) {d : ℝ} (hd : |d - (i.val : ℝ)| ≤ 1 / 4) :
    depthWeight d = if i = 3 then 1 else 0 := by
  obtain ⟨hl, hu⟩ := abs_le.mp hd
  fin_cases i <;> norm_num [depthWeight] at * <;> linarith

/-- Lateral coordinate of the ambient depth-dependent shear changing the outer
parameter. The braid coordinate, depth and movie height remain fixed. -/
def shear (s s' b d y : ℝ) : ℝ := y - 12 / 19 * (s' - s) * cutoff b * depthWeight d

/-- All parameters of the ambient shear vary smoothly together. -/
theorem smooth_shear : ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ × ℝ × ℝ =>
    shear z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) := by
  dsimp [shear, cutoff, depthWeight]
  fun_prop

/-- Exchanging outer parameters gives the smooth inverse on the whole band. -/
theorem shear_inverse (s s' b d y : ℝ) : shear s' s b d (shear s s' b d y) = y := by
  unfold shear
  ring

/-- The ambient comparison fixes both exterior braid-end collars pointwise. -/
theorem shear_end (s s' d y : ℝ) {b : ℝ} (hb : 17 ≤ |b|) : shear s s' b d y = y := by
  simp [shear, cutoff_end hb]

/-- The ambient comparison preserves both ordered defining functions throughout
each sheet tube. This supplies a framed comparison on any common height band. -/
theorem normal_shear (s s' t b : ℝ) (i : Fin 4) (y d : ℝ)
    (hd : |d - (i.val : ℝ)| ≤ 1 / 4) :
    normal s' t b i (shear s s' b d y) d = normal s t b i y d := by
  unfold normal shear
  rw [depthWeight_tube i hd]
  fin_cases i <;> norm_num [collaredGraph, graph]
  ring


/-- The upper and lower movie-height collars contain no triple for any outer
parameter. Thus the smooth framed comparisons there run through ordinary cuts. -/
theorem no_triple_height_collar {s t : ℝ} (hs : |s| ≤ 1) (ht : 1 < |t|) (ht' : |t| ≤ 2)
    (i : Fin 4) (b : ℝ) :
    ¬ ∀ j : Fin 3, collaredGraph s t b (i.succAbove j) = collaredGraph s t b (i.succAbove 0) := by
  intro h
  have hc := (collared_triple_iff hs ht' i b).mp h
  have h1 := hc 1
  have h2 := hc 2
  have hst := abs_le.mp hs
  rcases lt_abs.mp ht with hu | hl <;>
    fin_cases i <;> norm_num [graph, Fin.succAbove] at * <;> linarith


end ExoticS4.Movie.ExceptionalQuadruple.ReferenceWord.Placed
