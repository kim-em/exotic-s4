module

public import ExoticS4.Lib.Gl2.Tangle.Movie.GridEventSigns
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
open scoped Topology Classical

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

/-- One finite mesh reads all faces and all marked probes. The input is the
plane region of each completed face, before sampling. -/
theorem common_mesh {ι μ : Type*} [Finite ι] [Finite μ] (K : ι → Set ℂ)
    (hK : ∀ i, IsCompact (K i)) (z : μ → ℂ) :
    ∀ᶠ δ in 𝓝[>] 0, ∀ hδ : 0 < δ, ∀ i j q, z j ∈ gridSquare δ q →
      regionWinding (occupied (hK i) hδ) q = if z j ∈ K i then 1 else 0 := by
  classical
  have together := eventually_all.2 fun i => eventually_all.2 fun j =>
    eventually_reads_region (hK i) (z j)
  filter_upwards [together] with δ h hδ i j q hq
  simp [regionWinding_eq, occupied, (h i j q hq)]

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
