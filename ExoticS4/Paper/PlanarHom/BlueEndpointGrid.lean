module

public import ExoticS4.Paper.PlanarHom.BlueEndpointMotion
public import ExoticS4.Lib.Gl2.Tangle.Movie.GridRegionSampling

/-!
# Signed readings at finite cuts of a supported braid word

Transport each filled contour region and each regular probe by the actual
word of half-twists. At any finite set of cut times, independent incident
squares on sufficiently fine meshes give the original dot, Morse and pocket
readings (F l.1257–1262, 1272–1302; BHPW l.1444–1492, 1555–1591).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle.BraidLetter

open Set Filter MovieMove.Grid TauCeti.Contour
open scoped Topology

variable {n : ℕ}

theorem continuous_wordMotion (w : List (BraidLetter (Fin n))) (t : ℝ) :
    Continuous (wordMotion w t) :=
  (contDiff_wordMotion w).continuous.comp (continuous_const.prodMk continuous_id)

/-- Read an actual transported completed face on an independent incident
square. The original index of each red and blue contour is retained. -/
def sampleMoved (w : List (BraidLetter (Fin n))) (t : ℝ) {ι μ : Type*}
    (C : ι → Cycle) {δ : ℝ} (hδ : 0 < δ) (q : μ → Point) (i : ι) (j : μ) : Bool :=
  decide (regionWinding (occupied ((contourRegion_compact (C i)).image
    (continuous_wordMotion w t)) hδ) (q j) ≠ 0)

/-- A common fineness bound works at all the cut times of a standard braid
word. Every choice of incident squares gives the independently computed
physical winding bits. The meshes at different cuts can be chosen separately
within this bound (BHPW l.1444–1492 and 1555–1591). -/
theorem word_cut_readings (w : List (BraidLetter (Fin n))) {ι μ κ : Type*}
    [Finite ι] [Finite μ] [Finite κ] (C : ι → Cycle) (z : μ → ℂ)
    (regular : ∀ i j, z j ∉ (C i).trace) (cut : κ → ℝ) :
    ∀ᶠ δ in 𝓝[>] 0, ∀ (hδ : 0 < δ) (p : κ) (q : μ → Point),
      (∀ j, wordMotion w (cut p) (z j) ∈ gridSquare δ (q j)) →
      sampleMoved w (cut p) C hδ q = fun i j => decide (Cycle.windingNumber (z j) (C i) ≠ 0) := by
  classical
  have h := eventually_all.2 fun p : κ =>
    common_mesh (fun i => wordMotion w (cut p) '' contourRegion (C i))
      (fun i => (contourRegion_compact (C i)).image (continuous_wordMotion w (cut p)))
      (fun j => wordMotion w (cut p) (z j))
  filter_upwards [h] with δ hs hδ p q hq
  funext i j
  unfold sampleMoved
  rw [hs p hδ i j _ (hq j), (wordMotion_injective w (cut p)).mem_set_image,
    mem_contourRegion (regular i j)]
  split <;> simp_all

/-- Both sides of any finite recut of a transported completion compute the
reference plain-event phases and the full pocket data. The regular probes,
including each marked red edge's probe, move with the same ambient word.
No completion is selected by the blue endpoint permutation (F l.1272–1302). -/
theorem word_cut_signs (w : List (BraidLetter (Fin n))) {ι μ κ : Type*}
    [Finite ι] [Finite μ] [Finite κ] (C : ι → Cycle) (z : μ → ℂ)
    (regular : ∀ i j, z j ∉ (C i).trace) (cut : κ → ℝ) :
    ∀ᶠ δ in 𝓝[>] 0, ∀ (hδ : 0 < δ) (p : κ) (q : μ → Point),
      (∀ j, wordMotion w (cut p) (z j) ∈ gridSquare δ (q j)) →
      let grid := sampleMoved w (cut p) C hδ q
      let physical i j := decide (Cycle.windingNumber (z j) (C i) ≠ 0)
      ∀ blue red active x, markedRead grid blue red x = markedRead physical blue red x ∧
        markedEdge grid blue active red x = markedEdge physical blue active red x := by
  filter_upwards [word_cut_readings w C z regular cut] with δ h hδ p q hq
  dsimp only
  rw [h hδ p q hq]
  exact fun _ _ _ _ => ⟨rfl, rfl⟩

end ExoticS4.Gl2.Tangle.BraidLetter
