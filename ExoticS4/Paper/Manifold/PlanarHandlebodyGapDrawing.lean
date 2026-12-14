import ExoticS4.Paper.Manifold.PlanarHandlebodyGapCircles
import ExoticS4.Paper.Manifold.KnotBarPantsTwoPage
import ExoticS4.Paper.Manifold.KnotBarTriangulationEdges

/-! # Disjoint gap circles for both C7 pages

For X 1489–1496, separate all incident edge endpoints inside the same
real gap. Nested or separated diameter intervals give disjoint complete
circles on each cap. Opposite pages lie on disjoint caps.
-/

open TauCeti Set Topology Function
open scoped Manifold ContDiff
noncomputable section

namespace ExoticS4.KnotBar.PlanarHandlebody

/-- Circles on strictly separated real diameters are disjoint
(X 1493–1496). -/
theorem realDiameterCircles_disjoint_separated {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (hbc : b < c) :
    Disjoint (range (realDiameterCircle a b)) (range (realDiameterCircle c d)) := by
  exact disjoint_left.mpr fun _ ⟨u, hu⟩ ⟨v, hv⟩ =>
    (not_lt_of_ge ((realDiameterCircle_re_mem hcd v).1.trans
      ((congrArg Complex.re (hv.trans hu.symm)).trans_le (realDiameterCircle_re_mem hab u).2))) hbc

/-- Strictly nested real diameters give disjoint complete circles
(X 1493–1496). -/
theorem realDiameterCircles_disjoint_nested {a b c d : ℝ}
    (hac : a < c) (hcd : c ≤ d) (hdb : d < b) :
    Disjoint (range (realDiameterCircle a b)) (range (realDiameterCircle c d)) := by
  refine disjoint_left.mpr ?_
  rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
  have hx := realDiameterCircle_re_mem hcd v
  have he := (realDiameterCircle_equation a b u)
  rw [← hv] at he
  nlinarith [realDiameterCircle_equation c d v,
    mul_pos (sub_pos.mpr hac) (sub_pos.mpr (hx.2.trans_lt hdb)),
    mul_nonneg (sub_nonneg.mpr hdb.le) (sub_nonneg.mpr hx.1)]

/-- A uniform scale for separating incident endpoints inside each gap
(X 1493–1496). -/
def gapSeparationScale (g : ℕ) : ℝ := (8 * ((g : ℝ) + 1))⁻¹

/-- The separation scale is positive (X 1493–1496). -/
theorem gapSeparationScale_pos (g : ℕ) : 0 < gapSeparationScale g := by
  unfold gapSeparationScale; positivity

/-- All endpoint displacements are bounded uniformly (X 1493–1496). -/
theorem gapSeparationScale_mul (g : ℕ) :
    ((g : ℝ) + 1) * gapSeparationScale g = 1 / 8 := by
  unfold gapSeparationScale; field_simp

/-- Left endpoints move rightward, in decreasing order of their right
vertices (X 1493–1496). -/
def gapLeftShift {g : ℕ} (j : Fin (g + 1)) : ℝ :=
  ((g : ℝ) + 1 - j.val) * gapSeparationScale g

/-- Right endpoints move leftward, in decreasing order of their left
vertices (X 1493–1496). -/
def gapRightShift {g : ℕ} (i : Fin (g + 1)) : ℝ :=
  -((i.val : ℝ) + 1) * gapSeparationScale g

/-- Left endpoint displacement lies inside the allowed gap interval
(X 1493–1496). -/
theorem gapLeftShift_mem {g : ℕ} (j : Fin (g + 1)) :
    gapLeftShift j ∈ GapShift := by
  have hj : (j.val : ℝ) ≤ g := Nat.cast_le.mpr (by omega)
  constructor <;> dsimp [gapLeftShift] <;> nlinarith [gapSeparationScale_mul g,
    gapSeparationScale_pos g, mul_nonneg (Nat.cast_nonneg (α := ℝ) j.val)
      (gapSeparationScale_pos g).le,
    mul_nonneg (sub_nonneg.mpr hj) (gapSeparationScale_pos g).le]

/-- Right endpoint displacement lies inside the allowed gap interval
(X 1493–1496). -/
theorem gapRightShift_mem {g : ℕ} (i : Fin (g + 1)) :
    gapRightShift i ∈ GapShift := by
  have hi : (i.val : ℝ) ≤ g := Nat.cast_le.mpr (by omega)
  constructor <;> dsimp [gapRightShift] <;> nlinarith [gapSeparationScale_mul g,
    gapSeparationScale_pos g, mul_nonneg (Nat.cast_nonneg (α := ℝ) i.val)
      (gapSeparationScale_pos g).le,
    mul_nonneg (sub_nonneg.mpr hi) (gapSeparationScale_pos g).le]

/-- The two separated real diameter endpoints of an ordered gap pair
(X 1493–1496). -/
def separatedGapLeft {g : ℕ} (i j : Fin (g + 1)) : ℝ :=
  gapAbscissa i.val + gapLeftShift j

/-- The right endpoint retains its gap and the opposite endpoint's order
(X 1493–1496). -/
def separatedGapRight {g : ℕ} (i j : Fin (g + 1)) : ℝ :=
  gapAbscissa j.val + gapRightShift i

/-- Ordered gaps give a nondegenerate separated circle (X 1493–1496). -/
theorem separatedGapLeft_lt_right {g : ℕ} {i j : Fin (g + 1)} (hij : i < j) :
    separatedGapLeft i j < separatedGapRight i j := by
  exact gapAbscissa_shifts_lt hij (gapLeftShift_mem j).2 (gapRightShift_mem i).1

/-- Left endpoints in different gaps retain their order (X 1493–1496). -/
theorem separatedGapLeft_lt_of_lt {g : ℕ} {i k : Fin (g + 1)} (hik : i < k)
    (j l : Fin (g + 1)) : separatedGapLeft i j < separatedGapLeft k l := by
  exact gapAbscissa_shifts_lt hik (gapLeftShift_mem j).2 (gapLeftShift_mem l).1

/-- Right endpoints in different gaps retain their order (X 1493–1496). -/
theorem separatedGapRight_lt_of_lt {g : ℕ} {j l : Fin (g + 1)} (hjl : j < l)
    (i k : Fin (g + 1)) : separatedGapRight i j < separatedGapRight k l := by
  exact gapAbscissa_shifts_lt hjl (gapRightShift_mem i).2 (gapRightShift_mem k).1

/-- At a shared left vertex the outer interval starts first (X 1493–1496). -/
theorem separatedGapLeft_lt_same {g : ℕ} (i : Fin (g + 1))
    {j l : Fin (g + 1)} (hlj : l < j) : separatedGapLeft i j < separatedGapLeft i l := by
  have h : (l.val : ℝ) < j.val := Nat.cast_lt.mpr hlj
  exact add_lt_add_right (mul_lt_mul_of_pos_right (sub_lt_sub_left h _)
    (gapSeparationScale_pos g)) _

/-- At a shared right vertex the inner interval ends first (X 1493–1496). -/
theorem separatedGapRight_lt_same {g : ℕ} (j : Fin (g + 1))
    {i k : Fin (g + 1)} (hki : k < i) : separatedGapRight i j < separatedGapRight k j := by
  have h : (k.val : ℝ) < i.val := Nat.cast_lt.mpr hki
  dsimp [separatedGapRight, gapRightShift]
  nlinarith [mul_pos (sub_pos.mpr h) (gapSeparationScale_pos g)]

/-- Left endpoints lie strictly to the right of their chosen gap point
(X 1493–1496). -/
theorem gapLeftShift_pos {g : ℕ} (j : Fin (g + 1)) : 0 < gapLeftShift j := by
  exact mul_pos (by linarith [show (j.val : ℝ) ≤ g from Nat.cast_le.mpr (by omega)])
    (gapSeparationScale_pos g)

/-- Right endpoints lie strictly to the left of their chosen gap point
(X 1493–1496). -/
theorem gapRightShift_neg {g : ℕ} (i : Fin (g + 1)) : gapRightShift i < 0 := by
  exact mul_neg_of_neg_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) i.val])
    (gapSeparationScale_pos g)

/-- Intervals meeting in a vertex become strictly separated, as do
already separated intervals (X 1493–1496). -/
theorem separatedGapRight_lt_left {g : ℕ} {j k : Fin (g + 1)} (hjk : j ≤ k)
    (i l : Fin (g + 1)) : separatedGapRight i j < separatedGapLeft k l := by
  rcases lt_or_eq_of_le hjk with h | rfl
  · exact gapAbscissa_shifts_lt h (gapRightShift_mem i).2 (gapLeftShift_mem l).1
  · simpa only [separatedGapRight, separatedGapLeft, add_comm] using
      add_lt_add_left ((gapRightShift_neg i).trans (gapLeftShift_pos l)) (gapAbscissa j.val)

/-- Distinct nested gap intervals become strictly nested at both ends
(X 1493–1496). -/
theorem separatedGap_nested {g : ℕ} {i j k l : Fin (g + 1)}
    (hik : i ≤ k) (hlj : l ≤ j) (hne : (i, j) ≠ (k, l)) :
    separatedGapLeft i j < separatedGapLeft k l ∧
      separatedGapRight k l < separatedGapRight i j := by
  rcases lt_or_eq_of_le hik with hik | rfl <;> rcases lt_or_eq_of_le hlj with hlj | rfl
  · exact ⟨separatedGapLeft_lt_of_lt hik j l, separatedGapRight_lt_of_lt hlj k i⟩
  · exact ⟨separatedGapLeft_lt_of_lt hik l l, separatedGapRight_lt_same l hik⟩
  · exact ⟨separatedGapLeft_lt_same i hlj, separatedGapRight_lt_of_lt hlj i i⟩
  · exact (hne rfl).elim

/-- The complete separated circle for an ordered pair of gaps
(X 1493–1496). -/
def separatedGapCircle {g : ℕ} (top : Bool) {i j : Fin (g + 1)} (hij : i < j) :
    Circle → Boundary g :=
  gapCircle top hij ⟨gapLeftShift j, gapLeftShift_mem j⟩
    ⟨gapRightShift i, gapRightShift_mem i⟩

/-- Separation retains smoothness of the entire cuff (X 1493–1496). -/
theorem separatedGapCircle_smooth {g : ℕ} (top : Bool) {i j : Fin (g + 1)} (hij : i < j) :
    ContMDiff (𝓡 1) (𝓡 2) ∞ (separatedGapCircle top hij) := by
  exact gapCircle_smooth top hij _ _

/-- Noninterleaving, distinct gap pairs give disjoint complete planar
circles after separating their endpoints (X 1493–1496). -/
theorem separatedGapDiameters_disjoint {g : ℕ} {i j k l : Fin (g + 1)}
    (hij : i < j) (hkl : k < l) (hne : (i, j) ≠ (k, l))
    (hn : ¬ Pants.Interleaves i j k l) :
    Disjoint (range (realDiameterCircle (separatedGapLeft i j) (separatedGapRight i j)))
      (range (realDiameterCircle (separatedGapLeft k l) (separatedGapRight k l))) := by
  have hs : j ≤ k ∨ l ≤ i ∨ (i ≤ k ∧ l ≤ j) ∨ (k ≤ i ∧ j ≤ l) := by
    simp only [Pants.Interleaves, min_eq_left hij.le, max_eq_right hij.le,
      min_eq_left hkl.le, max_eq_right hkl.le] at hn
    grind
  rcases hs with hs | hs | hs | hs
  · exact realDiameterCircles_disjoint_separated (separatedGapLeft_lt_right hij).le
      (separatedGapLeft_lt_right hkl).le (separatedGapRight_lt_left hs i l)
  · exact (realDiameterCircles_disjoint_separated (separatedGapLeft_lt_right hkl).le
      (separatedGapLeft_lt_right hij).le (separatedGapRight_lt_left hs k j)).symm
  · exact realDiameterCircles_disjoint_nested (separatedGap_nested hs.1 hs.2 hne).1
      (separatedGapLeft_lt_right hkl).le (separatedGap_nested hs.1 hs.2 hne).2
  · exact (realDiameterCircles_disjoint_nested (separatedGap_nested hs.1 hs.2 hne.symm).1
      (separatedGapLeft_lt_right hij).le (separatedGap_nested hs.1 hs.2 hne.symm).2).symm

/-- Disjoint planar circles remain disjoint on a fixed actual cap
(X 1493–1496). -/
theorem separatedGapCircles_disjoint {g : ℕ} (top : Bool) {i j k l : Fin (g + 1)}
    (hij : i < j) (hkl : k < l) (hne : (i, j) ≠ (k, l))
    (hn : ¬ Pants.Interleaves i j k l) :
    Disjoint (range (separatedGapCircle top hij)) (range (separatedGapCircle top hkl)) := by
  exact disjoint_left.mpr fun _ ⟨u, hu⟩ ⟨v, hv⟩ =>
    (disjoint_left.mp (separatedGapDiameters_disjoint hij hkl hne hn)) ⟨u, rfl⟩
      ⟨v, congrArg (fun z : Boundary g => z.val.val.1) (hv.trans hu.symm)⟩

/-- Both endpoints of every original labelled triangulation edge are
real gaps, in their Hamiltonian order (X 1493–1496). -/
def gapEdgePair {n : ℕ} (e : Pants.Edge n) :
    Fin (Pants.genus n + 1) × Fin (Pants.genus n + 1) :=
  (min (Pants.hamiltonianPosition (Pants.edge e).1)
    (Pants.hamiltonianPosition (Pants.edge e).2),
   max (Pants.hamiltonianPosition (Pants.edge e).1)
    (Pants.hamiltonianPosition (Pants.edge e).2))

private theorem edge_endpoints_ne {n : ℕ} (e : Pants.Edge n) :
    (Pants.edge e).1 ≠ (Pants.edge e).2 := by
  obtain ⟨r, hr⟩ := (Pants.mem_incident (Pants.incident e).1 e).mpr (Or.inl rfl)
  have hc : (Pants.edgeVertices e).card = 2 :=
    hr ▸ Pants.card_edgeVertices_pants (Pants.incident e).1 r
  aesop (add simp [Pants.edgeVertices])

/-- Every labelled gap pair is strictly ordered (X 1493–1496). -/
theorem gapEdgePair_lt {n : ℕ} (e : Pants.Edge n) : (gapEdgePair e).1 < (gapEdgePair e).2 := by
  exact min_lt_max.mpr ((Pants.hamiltonianPosition_bijective n).injective.ne
    (edge_endpoints_ne e))

private theorem gap_pair_min_max {α : Type*} [LinearOrder α] (a b : α) :
    ({min a b, max a b} : Finset α) = {a, b} := by
  rcases le_total a b with h | h <;> simp [h, Finset.pair_comm]

/-- Ordered gap endpoints recover the original edge label (X 1493–1496). -/
theorem gapEdgePair_injective (n : ℕ) : Injective (gapEdgePair (n := n)) := by
  intro e f h
  apply Pants.edgeVertices_injective n
  apply Finset.image_injective (Pants.hamiltonianPosition_bijective n).injective
  simpa only [gapEdgePair, gap_pair_min_max, Pants.edgeVertices,
    Finset.image_insert, Finset.image_singleton] using
    congrArg (fun p => ({p.1, p.2} : Finset (Fin (Pants.genus n + 1)))) h

/-- The new gap labels retain both noninterleaving pages (X 1493–1496). -/
theorem gapEdgePairs_noninterleaving {n : ℕ} (e f : Pants.Edge n)
    (h : Pants.edgePage e = Pants.edgePage f) :
    ¬ Pants.Interleaves (gapEdgePair e).1 (gapEdgePair e).2
      (gapEdgePair f).1 (gapEdgePair f).2 := by
  have h0 := ((Pants.interleaves_strictMono
    (fun i : Fin (Pants.genus n + 1) => i.val) (fun _ _ h => h)
    (Pants.hamiltonianPosition (Pants.edge e).1) (Pants.hamiltonianPosition (Pants.edge e).2)
    (Pants.hamiltonianPosition (Pants.edge f).1)
    (Pants.hamiltonianPosition (Pants.edge f).2)).not).mp
      (Pants.edgePage_noninterleaving e f h)
  simpa only [gapEdgePair, Pants.Interleaves, min_eq_left min_le_max,
    max_eq_right min_le_max] using h0

/-- The complete smooth gap cuff of every original triangulation edge
on its prescribed cap (X 1493–1496). -/
def drawingGapCuff {n : ℕ} (e : Pants.Edge n) : Circle → Boundary (Pants.genus n) :=
  separatedGapCircle (Pants.edgePage e) (gapEdgePair_lt e)

/-- Every labelled cuff is smooth (X 1493–1496). -/
theorem drawingGapCuff_smooth {n : ℕ} (e : Pants.Edge n) :
    ContMDiff (𝓡 1) (𝓡 2) ∞ (drawingGapCuff e) := by
  exact separatedGapCircle_smooth _ _

/-- Every complete labelled cuff is closed embedded (X 1493–1496). -/
theorem drawingGapCuff_isClosedEmbedding {n : ℕ} (e : Pants.Edge n) :
    IsClosedEmbedding (drawingGapCuff e) := by
  exact gapCircle_isClosedEmbedding _ _ _ _

/-- Opposite pages give disjoint complete cuffs on the actual boundary
(X 1493–1496). -/
theorem drawingGapCuffs_opposite_disjoint {n : ℕ} (e f : Pants.Edge n)
    (h : Pants.edgePage e ≠ Pants.edgePage f) :
    Disjoint (range (drawingGapCuff e)) (range (drawingGapCuff f)) := by
  refine disjoint_left.mpr ?_
  rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
  have hm : drawingGapCuff e u ∈ range (capGraph (Pants.genus n) (Pants.edgePage e)) := ⟨_, rfl⟩
  have hn : drawingGapCuff e u ∈ range (capGraph (Pants.genus n) (Pants.edgePage f)) := ⟨_, hv⟩
  cases he : Pants.edgePage e <;> cases hf : Pants.edgePage f <;> simp_all only [ne_eq]
  · exact disjoint_left.mp (capGraphs_disjoint _) hn hm
  · exact disjoint_left.mp (capGraphs_disjoint _) hm hn

/-- All original triangulation edges give pairwise disjoint entire
smooth cuffs on the actual model boundary, at every refinement
(X 1493–1496). -/
theorem drawingGapCuffs_pairwise_disjoint (n : ℕ) :
    Pairwise (fun e f : Pants.Edge n => Disjoint (range (drawingGapCuff e))
      (range (drawingGapCuff f))) := by
  intro e f hef
  by_cases h : Pants.edgePage e = Pants.edgePage f
  · simpa only [drawingGapCuff, ← h] using separatedGapCircles_disjoint
      (Pants.edgePage e) (gapEdgePair_lt e) (gapEdgePair_lt f)
      ((gapEdgePair_injective n).ne hef) (gapEdgePairs_noninterleaving e f h)
  · exact drawingGapCuffs_opposite_disjoint e f h

/-- Order of incident seed edges around a real gap disk. The top side
is traversed from right to left and the bottom side from left to right
(X 1493–1496). Only incident edges are used. -/
def seedGapIncidenceKey (v : Fin 28) (e : Fin 78) : ℕ :=
  let w := if (Pants.Seed.edge e).1 = v then (Pants.Seed.edge e).2 else (Pants.Seed.edge e).1
  let r := (Pants.Seed.hamiltonianPosition w).val
  if Pants.Seed.edgePage e then
    if (Pants.Seed.hamiltonianPosition v).val < r then r else 28 + r
  else if r < (Pants.Seed.hamiltonianPosition v).val then 56 + (28 - r)
    else 84 + (28 - r)

/-- Strict cyclic betweenness in the ordered incident-edge parameters
of a gap disk (X 1493–1496). -/
def gapCyclicBetween (a b c : ℕ) : Prop :=
  if a < b then a < c ∧ c < b else a < c ∨ c < b

deriving instance Decidable for gapCyclicBetween

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1600000 in
-- Kernel reduction checks all 52 × 3 corners against all 78 incident-edge candidates.
/-- Every original triangle corner joins consecutive incident edges in
the actual prescribed two-page order, including mixed-page triangles
(X 1493–1496). This finite certificate asserts no smooth pants placement. -/
theorem seedGap_triangle_corners : ∀ (P : Fin 52) (r : Fin 3) (e : Fin 78),
    ((Pants.Seed.edge e).1 = Pants.Seed.face P r ∨
      (Pants.Seed.edge e).2 = Pants.Seed.face P r) →
    ¬ gapCyclicBetween
      (seedGapIncidenceKey (Pants.Seed.face P r) (Pants.Seed.pants P (r + 2)))
      (seedGapIncidenceKey (Pants.Seed.face P r) (Pants.Seed.pants P r))
      (seedGapIncidenceKey (Pants.Seed.face P r) e) := by
  decide +kernel

end ExoticS4.KnotBar.PlanarHandlebody
