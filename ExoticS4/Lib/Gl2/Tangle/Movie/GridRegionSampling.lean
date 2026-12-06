module

public import ExoticS4.Lib.Gl2.Tangle.Movie.GridEventSigns
public import Mathlib.Topology.OpenPartialHomeomorph.Defs
public import TauCeti.Analysis.Contour.Grid
public import TauCeti.Analysis.Contour.Cycle.Winding

/-!
# Simultaneous grid sampling of compact completed faces

BHPW lines 1444–1492 and 1555–1591. A completed oriented Jordan loop
bounds a compact region. A sufficiently fine mesh records membership in
each of finitely many such regions at all regular probes, including the
probes to the left of the marked red edges. The same mesh works on
protected sets disjoint from the closed region. Regions retain their
original identities when their boundary is written as a sum of squares.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.MovieMove.Grid

open Set Filter TauCeti.Contour
open scoped Topology

/-- The positively oriented unit-square boundary with southwest corner at this cell. -/
def cellBoundary (p : Point) : Outline :=
  ⟨p, [(p.1+1,p.2), (p.1+1,p.2+1), (p.1,p.2+1)]⟩

/-- A ray from a cell center counts this square exactly at its own cell. -/
theorem cell_winding (p q : Point) :
    (cellBoundary p).winding q = if q = p then 1 else 0 := by
  rcases p with ⟨x,y⟩
  rcases q with ⟨u,v⟩
  simp [cellBoundary, Outline.winding, path, edge, level, Prod.mk.injEq]
  split_ifs <;> omega

/-- Internal edges cancel in the oriented sum of occupied squares. This
keeps the winding test for one bounded face separate from all other faces. -/
def regionWinding (cells : Finset Point) (q : Point) : ℤ :=
  ∑ p ∈ cells, (cellBoundary p).winding q

theorem regionWinding_eq (cells : Finset Point) (q : Point) :
    regionWinding cells q = if q ∈ cells then 1 else 0 := by
  simp [regionWinding, cell_winding]

/-- The finite cells that meet one compact physical region. -/
def occupied {K : Set ℂ} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) : Finset Point :=
  (finite_gridIndices hδ hK.isBounded).toFinset

/-- A protected set outside a closed region can be read at any point in
any incident mesh square, uniformly as the mesh tends to zero. -/
theorem eventually_misses {K V : Set ℂ} (hK : IsCompact K) (hV : IsClosed V)
    (disjoint : Disjoint K V) :
    ∀ᶠ δ in 𝓝[>] 0, ∀ q ∈ gridIndices δ K, Disjoint (gridSquare δ q) V := by
  filter_upwards [hK.eventually_gridCover_subset hV.isOpen_compl
    (Set.disjoint_left.mp disjoint)] with δ h q hq
  exact Set.disjoint_left.mpr fun z hz => h (mem_gridCover.mpr ⟨q, hq, hz⟩)

/-- At a point of the disk every incident square is occupied. At an
outside probe all sufficiently fine incident squares miss the disk.
A mesh-line probe can therefore use either adjacent cell. -/
theorem eventually_reads_region {K : Set ℂ} (hK : IsCompact K) (z : ℂ) :
    ∀ᶠ δ in 𝓝[>] 0, ∀ q, z ∈ gridSquare δ q → (q ∈ gridIndices δ K ↔ z ∈ K) := by
  by_cases hz : z ∈ K
  · exact Eventually.of_forall fun _ q hq => ⟨fun _ => hz, fun _ => mem_gridIndices.mpr ⟨z, hq, hz⟩⟩
  · filter_upwards [eventually_misses hK isClosed_singleton
      (Set.disjoint_singleton_right.mpr hz)] with δ h q hq
    exact ⟨fun hm => False.elim ((Set.disjoint_left.mp (h q hm)) hq rfl), False.elim ∘ hz⟩

private theorem first_entry {f : ℤ → Prop} {lo hi : ℤ} (order : lo ≤ hi)
    (left : ¬ f lo) (right : f hi) :
    ∃ j, lo ≤ j ∧ j < hi ∧ ¬ f j ∧ f (j + 1) := by
  classical
  let hits := (Finset.Icc lo hi).filter f
  have hi_mem : hi ∈ hits := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨order, le_rfl⟩, right⟩
  let k := hits.min' ⟨hi, hi_mem⟩
  have mem := Finset.mem_filter.mp (Finset.min'_mem hits ⟨hi, hi_mem⟩)
  have bounds : lo ≤ k ∧ k ≤ hi := Finset.mem_Icc.mp mem.1
  have hk : f k := mem.2
  have ne : k ≠ lo := fun he => left (he ▸ hk)
  refine ⟨k-1, by omega, by omega, ?_, by simpa using hk⟩
  intro h
  have earlier : k - 1 ∈ hits :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, h⟩
  have least : k ≤ k - 1 := Finset.min'_le hits _ earlier
  omega

/-- A transverse mark produces an actual horizontal boundary edge in its
prescribed bracket. Its north cell is occupied and its south cell is empty.
Both incident closed squares contain the same physical point on the transverse
segment, so an eastward red edge reads the north cell on its left. -/
theorem marked_boundary_edge {K : Set ℂ} (compact : IsCompact K) (x lo hi : ℝ)
    (order : lo ≤ hi) (outside : (⟨x,lo⟩ : ℂ) ∉ K) (inside : (⟨x,hi⟩ : ℂ) ∈ K) :
    ∀ᶠ δ in 𝓝[>] 0, ∀ hδ : 0 < δ, ∃ j : ℤ, ∃ y ∈ Icc lo hi,
      (⌊x / δ⌋, j) ∉ occupied compact hδ ∧ (⌊x / δ⌋, j + 1) ∈ occupied compact hδ ∧
      (⟨x,y⟩ : ℂ) ∈ gridSquare δ (⌊x / δ⌋, j) ∧
      (⟨x,y⟩ : ℂ) ∈ gridSquare δ (⌊x / δ⌋, j + 1) := by
  filter_upwards [eventually_reads_region compact ⟨x,lo⟩] with δ low hδ
  have col := TauCeti.mem_Icc_mul_floor_div hδ x
  have lowCell := TauCeti.mem_Icc_mul_floor_div hδ lo
  have highCell := TauCeti.mem_Icc_mul_floor_div hδ hi
  have ends := Int.floor_mono (div_le_div_of_nonneg_right order hδ.le)
  have south : (⌊x / δ⌋, ⌊lo / δ⌋) ∉ gridIndices δ K :=
    fun h => outside ((low _ (mem_gridSquare.mpr ⟨col, lowCell⟩)).mp h)
  have north : (⌊x / δ⌋, ⌊hi / δ⌋) ∈ gridIndices δ K :=
    mem_gridIndices.mpr ⟨⟨x,hi⟩, mem_gridSquare.mpr ⟨col, highCell⟩, inside⟩
  obtain ⟨j, hj, hj', south', north'⟩ :=
    first_entry (f := fun n => (⌊x / δ⌋, n) ∈ gridIndices δ K) ends south north
  have lower : (⌊lo / δ⌋ : ℝ) + 1 ≤ (j : ℝ) + 1 := by
    exact_mod_cast (by omega : ⌊lo / δ⌋+1 ≤ j+1)
  have upper : (j : ℝ) + 1 ≤ (⌊hi / δ⌋ : ℝ) := by exact_mod_cast (by omega : j+1 ≤ ⌊hi / δ⌋)
  refine ⟨j, δ * ((j : ℝ)+1), ⟨lowCell.2.trans (mul_le_mul_of_nonneg_left lower hδ.le),
    (mul_le_mul_of_nonneg_left upper hδ.le).trans highCell.1⟩, ?_, ?_, ?_, ?_⟩
  · simpa [occupied] using south'
  · simpa [occupied] using north'
  · refine mem_gridSquare.mpr ⟨col, ?_⟩
    exact ⟨by dsimp; linarith, le_rfl⟩
  · refine mem_gridSquare.mpr ⟨col, ?_⟩
    simp only [Set.mem_Icc, Int.cast_add, Int.cast_one]
    exact ⟨le_rfl, by linarith⟩

/-- A transverse bracket in a closed collar can carry the markings of every
other blue or red contour. All those regions either contain or miss the collar.
Both incident cells give their same physical reading, even when the active
red contour changes the color across the selected edge. -/
theorem marked_boundary_samples {ι : Type*} [Finite ι] {K S : Set ℂ} (compact : IsCompact K)
    (closed : IsClosed S) (x lo hi : ℝ) (order : lo ≤ hi)
    (outside : (⟨x,lo⟩ : ℂ) ∉ K) (inside : (⟨x,hi⟩ : ℂ) ∈ K)
    (bracket : ∀ y ∈ Icc lo hi, (⟨x,y⟩ : ℂ) ∈ S)
    (other : ι → Set ℂ) (bounded : ∀ i, IsCompact (other i))
    (stable : ∀ i, S ⊆ other i ∨ Disjoint (other i) S) :
    ∀ᶠ δ in 𝓝[>] 0, ∀ hδ : 0 < δ, ∃ j : ℤ,
      (⌊x / δ⌋, j) ∉ occupied compact hδ ∧ (⌊x / δ⌋, j + 1) ∈ occupied compact hδ ∧
      ∀ i, ∀ n ∈ ({j,j+1} : Finset ℤ),
        ((⌊x / δ⌋, n) ∈ occupied (bounded i) hδ ↔ (⟨x,hi⟩ : ℂ) ∈ other i) := by
  have upper := bracket hi ⟨order, le_rfl⟩
  have each (i) : ∀ᶠ δ in 𝓝[>] 0, ∀ z ∈ S, ∀ q, z ∈ gridSquare δ q →
      (q ∈ gridIndices δ (other i) ↔ (⟨x,hi⟩ : ℂ) ∈ other i) := by
    rcases stable i with incl | apart
    · exact Eventually.of_forall fun _ z hz q hq =>
        ⟨fun _ => incl upper, fun _ => mem_gridIndices.mpr ⟨z, hq, incl hz⟩⟩
    · filter_upwards [eventually_misses (bounded i) closed apart] with δ h z hz q hq
      exact ⟨fun hm => ((Set.disjoint_left.mp (h q hm)) hq hz).elim,
        fun hm => (Set.disjoint_left.mp apart hm upper).elim⟩
  filter_upwards [marked_boundary_edge compact x lo hi order outside inside,
    eventually_all.2 each] with δ edge same hδ
  obtain ⟨j, y, hy, south, north, hs, hn⟩ := edge hδ
  refine ⟨j, south, north, ?_⟩
  intro i n h
  have atEdge := same i _ (bracket y hy)
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl
  · simpa [occupied] using atEdge _ hs
  · simpa [occupied] using atEdge _ hn

/-- One finite mesh reads all faces and all marked probes. The input is the
plane region of each completed face, before sampling. -/
theorem common_mesh {ι μ : Type*} [Finite ι] [Finite μ] (K : ι → Set ℂ)
    (hK : ∀ i, IsCompact (K i)) (z : μ → ℂ) [∀ i, DecidablePred (· ∈ K i)] :
    ∀ᶠ δ in 𝓝[>] 0, ∀ hδ : 0 < δ, ∀ i j q, z j ∈ gridSquare δ q →
      regionWinding (occupied (hK i) hδ) q = if z j ∈ K i then 1 else 0 := by
  classical
  have together := eventually_all.2 fun i => eventually_all.2 fun j =>
    eventually_reads_region (hK i) (z j)
  filter_upwards [together] with δ h hδ i j q hq
  simp [regionWinding_eq, occupied, (h i j q hq)]

/-- Change of physical placement by a local planar chart. All closed faces and
marked probes lie in its source. The original and transported probes can each
use any incident square on the same mesh. For an oriented placement the left
probes are transported with the distinguished edges. -/
theorem common_mesh_chart {ι μ : Type*} [Finite ι] [Finite μ] (e : OpenPartialHomeomorph ℂ ℂ)
    (K : ι → Set ℂ) (compact : ∀ i, IsCompact (K i)) (covered : ∀ i, K i ⊆ e.source)
    (z : μ → ℂ) (marks : ∀ j, z j ∈ e.source) :
    ∀ᶠ δ in 𝓝[>] 0, ∀ hδ : 0 < δ, ∀ i j q q', z j ∈ gridSquare δ q →
      e (z j) ∈ gridSquare δ q' →
      regionWinding (occupied (compact i) hδ) q =
        regionWinding (occupied ((compact i).image_of_continuousOn
          (e.continuousOn.mono (covered i))) hδ) q' := by
  classical
  have imageCompact (i) := (compact i).image_of_continuousOn (e.continuousOn.mono (covered i))
  filter_upwards [common_mesh K compact z,
    common_mesh (fun i => e '' K i) imageCompact (fun j => e (z j))] with δ hs ht hδ i j q q' hq hq'
  have same : e (z j) ∈ e '' K i ↔ z j ∈ K i := by
    constructor
    · rintro ⟨x, hx, he⟩
      exact e.injOn (covered i hx) (marks j) he ▸ hx
    · exact fun h => ⟨z j, h, rfl⟩
  rw [hs hδ i j q hq, ht hδ i j q' hq', same]

/-- The closed region cut out by the nonzero winding of a physical contour cycle. -/
def contourRegion (C : Cycle) : Set ℂ := tsupport (fun z => Cycle.windingNumber z C)

theorem contourRegion_compact (C : Cycle) : IsCompact (contourRegion C) := by
  obtain ⟨K, hK, hfar⟩ := Filter.mem_cocompact.mp C.windingNumber_eventually_zero_cocompact
  apply HasCompactSupport.of_support_subset_isCompact hK
  intro z hz
  by_contra ho
  exact Function.mem_support.mp hz (hfar ho).2

/-- The nonzero-index test at a regular mark agrees with membership in the closed face. -/
theorem mem_contourRegion {C : Cycle} {z : ℂ} (hz : z ∉ C.trace) :
    z ∈ contourRegion C ↔ Cycle.windingNumber z C ≠ 0 := by
  constructor
  · intro hm he
    apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hm
    filter_upwards [C.windingNumber_eventuallyEq hz] with w hw
    exact hw.trans he
  · exact fun h => subset_tsupport _ (Function.mem_support.mpr h)

/-- All red and blue winding tests at all the marked physical points are preserved
by one mesh of square boundaries. The mesh and tie choices are shared by every event. -/
theorem contour_reads {ι μ : Type*} [Finite ι] [Finite μ] (C : ι → Cycle) (z : μ → ℂ)
    (regular : ∀ i j, z j ∉ (C i).trace) :
    ∀ᶠ δ in 𝓝[>] 0, ∀ hδ : 0 < δ, ∀ q : μ → Point, (∀ j, z j ∈ gridSquare δ (q j)) →
      (fun i j => decide (regionWinding (occupied (contourRegion_compact (C i)) hδ) (q j) ≠ 0)) =
      (fun i j => decide (Cycle.windingNumber (z j) (C i) ≠ 0)) := by
  classical
  filter_upwards [common_mesh (fun i => contourRegion (C i)) (fun i => contourRegion_compact (C i))
    z] with δ h hδ q hq
  funext i j
  rw [h hδ i j _ (hq j), mem_contourRegion (regular i j)]
  split <;> simp_all

/-- Blue distance and the dashed-edge adjustment from the two-color winding tests. -/
def markedLoop {ι μ : Type*} (inside : ι → μ → Bool) (blue : List ι)
    (red : List (ι × μ)) (p : μ) (r : ι × μ) : R1Bordered.SurroundingLoop :=
  let shade (tags : List ι) (j : μ) := tags.foldr (fun i rest => inside i j ^^ rest) false
  ⟨inside r.1 r.2, (shade blue p ^^ shade blue r.2) ^^
    (shade blue r.2 ^^ shade (red.map Prod.fst) r.2)⟩

/-- Dot and plain Morse phases from the sampled faces at the event and the marked edges. -/
def markedRead {ι μ : Type*} (inside : ι → μ → Bool) (blue : List ι)
    (red : List (ι × μ)) (p : μ) : ℤ × ℤ :=
  ((-1) ^ red.countP (fun r => inside r.1 p),
    (-1) ^ red.countP (fun r => inside r.1 p && (markedLoop inside blue red p r).contributes))

/-- Active and passive pocket data from the same containment readings. -/
def markedEdge {ι μ : Type*} (inside : ι → μ → Bool) (blue : List ι)
    (active : ι × μ) (passive : List (ι × μ)) (p : μ) : R1Bordered.Completion :=
  let loop := markedLoop inside blue (active :: passive) p
  ⟨(passive.filter (fun r => inside r.1 p)).map loop, loop active⟩

private theorem dark_fold (blue : List Outline) (p : Point) :
    blue.foldr (fun o rest => o.inside p ^^ rest) false = dark blue p := by
  induction blue <;> simp [dark, *]

/-- On a completed drawing these are exactly the independently defined BHPW readings. -/
theorem markedRead_drawing (d : Drawing) (p : Point) :
    markedRead Outline.inside d.blue (d.red.map fun r => (r.outline, r.sample)) p =
      (d.dotSign p, d.morseSign p) := by
  simp [markedRead, markedLoop, Drawing.morseSign, Drawing.dotSign, Drawing.morseExponent,
    Drawing.dotExponent, Drawing.measure, Drawing.solid, Drawing.white, dark_fold,
    List.map_map, List.countP_map, Function.comp_def]

/-- The two pocket exponents are computed by the original zip/unzip formula
because the entire active/passive data agrees. -/
theorem markedEdge_drawing (blue : List Outline) (active : Red) (passive : List Red) (p : Point) :
    markedEdge Outline.inside blue (active.outline, active.sample)
      (passive.map fun r => (r.outline, r.sample)) p = edgeCompletion blue active passive p := by
  simp [markedEdge, markedLoop, edgeCompletion, Drawing.measure, Drawing.solid, Drawing.white,
    dark_fold, List.map_map, List.filter_map, Function.comp_def, dark]

/-- Common square-boundary data for every incoming event and pocket. Cell
choices exist even when a regular physical probe lies on a grid line.
The same probes work for all four plain Morse directions and both pocket directions. -/
theorem contour_signs {ι μ : Type*} [Finite ι] [Finite μ] (C : ι → Cycle) (z : μ → ℂ)
    (regular : ∀ i j, z j ∉ (C i).trace) :
    ∀ᶠ δ in 𝓝[>] 0, ∀ hδ : 0 < δ, ∃ q : μ → Point, (∀ j, z j ∈ gridSquare δ (q j)) ∧
      let grid i j := decide (regionWinding (occupied (contourRegion_compact (C i)) hδ) (q j) ≠ 0)
      let physical i j := decide (Cycle.windingNumber (z j) (C i) ≠ 0)
      ∀ blue red active p, markedRead grid blue red p = markedRead physical blue red p ∧
        markedEdge grid blue active red p = markedEdge physical blue active red p := by
  classical
  filter_upwards [contour_reads C z regular] with δ h hδ
  choose q hq using fun j => exists_mem_gridSquare hδ (z j)
  refine ⟨q, hq, ?_⟩
  dsimp only
  rw [h hδ q hq]
  exact fun _ _ _ _ => ⟨rfl, rfl⟩

end ExoticS4.Gl2.Tangle.MovieMove.Grid
