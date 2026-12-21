/- Simultaneous polygonal approximations of smooth links (F l.582–586, 1189–1195). -/
module

public import ExoticS4.Lib.Movie.PolygonLink
public import ExoticS4.Lib.Movie.SmoothLinkPolygonIsotopy
public import TauCeti.KnotTheory.SmoothLink.Basic
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Disjoint inscribed polygons for a finite smooth link

All components use the same mesh. Disjointness and one ambient topological isotopy
are proved simultaneously, including between different components. A smooth framed
isotopy and an algebraic `FramedDiagram` remain separate constructions (F l.1189–1195, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set Filter Function Metric TauCeti
open scoped Topology Manifold ContDiff

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Fine inscribed polygons remain in every prescribed open neighbourhood of a
continuous periodic curve. This controls the whole edges, not just the vertices
(F l.582–586). -/
theorem eventually_boundary_inscribed_subset {γ : ℝ → V} {T : ℝ}
    (hT : 0 < T) (hγ : Continuous γ) (hper : Periodic γ T)
    {U : Set V} (hU : IsOpen U) (hsub : Set.range γ ⊆ U) :
    ∀ᶠ m : ℕ in atTop, (Polygon.inscribed γ T m).boundary ℝ ⊆ U := by
  obtain ⟨ε, hε, hεU⟩ := (isCompact_Icc.image hγ).exists_thickening_subset_open hU
    ((Set.image_subset_range γ (Icc 0 T)).trans hsub)
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc : IsCompact (Icc (0 : ℝ) T)).uniformContinuousOn_of_continuous
      hγ.continuousOn) ε hε
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    (tendsto_const_div_atTop_nhds_zero_nat T).eventually (gt_mem_nhds hδ)] with m hm hmesh
  simp only [Polygon.boundary, iUnion_subset_iff, Polygon.edgeSet_inscribed hper]
  intro i
  have hi : (i : ℝ) + 1 ≤ m := by exact_mod_cast i.isLt
  have hstep : 0 < T / (m : ℝ) := div_pos hT (Nat.cast_pos.mpr hm)
  have hlast : ((i : ℝ) + 1) * (T / m) ≤ T := by
    nlinarith [mul_div_cancel₀ T (show (m : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr hm.ne')]
  have hfirst : (i : ℝ) * (T / m) ∈ Icc (0 : ℝ) T :=
    ⟨mul_nonneg (Nat.cast_nonneg _) hstep.le, (by nlinarith)⟩
  have hnext : ((i : ℝ) + 1) * (T / m) ∈ Icc (0 : ℝ) T :=
    ⟨mul_nonneg (by positivity) hstep.le, hlast⟩
  have hd : dist (γ (((i : ℝ) + 1) * (T / m))) (γ ((i : ℝ) * (T / m))) < ε :=
    hclose _ hnext _ hfirst (by
      simpa only [Real.dist_eq, add_mul, one_mul, add_sub_cancel_left, abs_of_pos hstep]
        using hmesh)
  exact ((convex_ball _ ε).segment_subset (mem_ball_self hε) hd).trans
    ((ball_subset_thickening (mem_image_of_mem γ hfirst) ε).trans hεU)

/-- Inscribed polygons of disjoint continuous circles are eventually disjoint as
whole subsets, including between different link components (F l.582–586). -/
theorem eventually_disjoint_inscribed {f g : Circle → V} (hf : Continuous f)
    (hg : Continuous g) (hfg : Disjoint (Set.range f) (Set.range g)) :
    ∀ᶠ m : ℕ in atTop,
      Disjoint ((Polygon.inscribed (f ∘ Circle.exp) (2 * Real.pi) m).boundary ℝ)
        ((Polygon.inscribed (g ∘ Circle.exp) (2 * Real.pi) m).boundary ℝ) := by
  obtain ⟨ε, hε, hsep⟩ := hfg.exists_thickenings (isCompact_range hf)
    (isCompact_range hg).isClosed
  have hnear (u : Circle → V) (hu : Continuous u) :=
    eventually_boundary_inscribed_subset Real.two_pi_pos (hu.comp Circle.exp.continuous)
      (fun t => congrArg u (Circle.periodic_exp t)) isOpen_thickening
      (fun _ ⟨t, ht⟩ => self_subset_thickening hε (Set.range u)
        (ht ▸ mem_range_self (Circle.exp t)))
  exact (hnear f hf).and (hnear g hg) |>.mono fun _ h => hsep.mono h.1 h.2

namespace SmoothLinkPolygons

variable {n : ℕ} (K : SmoothLinkEmbedding 𝓘(ℝ, V) V n)

/-- Every component is sampled in its original orientation with the same mesh
(F l.582–586). -/
def family (m : ℕ) : PolygonFamily V where
  count := n
  size _ := m
  component i := Polygon.inscribed (K i ∘ Circle.exp) (2 * Real.pi) m

/-- For one sufficiently fine common mesh all component polygons are simple
(F l.582–586). -/
theorem eventually_simple : ∀ᶠ m : ℕ in atTop,
    ∀ i, ((family K m).component i).IsSimple ℝ := by
  exact Filter.eventually_all.mpr fun i => (K i).eventually_isSimple_inscribed (by simp)

/-- The whole polygon boundaries are pairwise disjoint for every sufficiently
fine common mesh (F l.582–586). -/
theorem eventually_disjoint : ∀ᶠ m : ℕ in atTop,
    Pairwise (fun i j => Disjoint (((family K m).component i).boundary ℝ)
      (((family K m).component j).boundary ℝ)) := by
  exact Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j =>
    Filter.eventually_all.mpr fun hij => eventually_disjoint_inscribed
      (K i).contMDiff.continuous (K j).contMDiff.continuous (K.pairwiseDisjoint_range hij)

/-- Each whole polygon lies in its component's chosen open neighbourhood for
all sufficiently fine common meshes (F l.582–586). -/
theorem eventually_subset (U : Fin n → Set V) (hU : ∀ i, IsOpen (U i))
    (hKU : ∀ i, Set.range (K i) ⊆ U i) :
    ∀ᶠ m : ℕ in atTop, ∀ i, ((family K m).component i).boundary ℝ ⊆ U i := by
  exact Filter.eventually_all.mpr fun i => eventually_boundary_inscribed_subset
    Real.two_pi_pos ((K i).contMDiff.continuous.comp Circle.exp.continuous)
    (fun t => congrArg (K i) (Circle.periodic_exp t)) (hU i)
    (fun _ ⟨t, ht⟩ => hKU i (ht ▸ mem_range_self (Circle.exp t)))

/-- Arbitrarily fine simultaneous inscribed simple polygons have disjoint whole
boundaries and remain in independently prescribed component neighbourhoods.
One ambient isotopy carries all original components to these polygons simultaneously,
fixing the complement of the prescribed neighbourhoods. The empty link is included
(F l.582–586, 1189–1195). -/
theorem exists_inscribed (N : ℕ) (U : Fin n → Set V) (hU : ∀ i, IsOpen (U i))
    (hKU : ∀ i, Set.range (K i) ⊆ U i) :
    ∃ m : ℕ, N ≤ m ∧ 0 < m ∧
      (∀ i, ((family K m).component i).IsSimple ℝ) ∧
      Pairwise (fun i j => Disjoint (((family K m).component i).boundary ℝ)
        (((family K m).component j).boundary ℝ)) ∧
      (∀ i, ((family K m).component i).boundary ℝ ⊆ U i) ∧
      ∃ Φ : AmbientIsotopy V,
        (∀ i, Φ.final '' Set.range (K i) = ((family K m).component i).boundary ℝ) ∧
        ∀ t x, (∀ i, x ∉ U i) → Φ.toContinuousMap (t, x) = x := by
  exact ((eventually_ge_atTop N).and ((eventually_gt_atTop (0 : ℕ)).and
    ((eventually_simple K).and ((eventually_disjoint K).and
      ((eventually_subset K U hU hKU).and
        (eventually_exists_simultaneous K U hU hKU)))))).exists

/-- A common inscribed mesh, chosen with at least three vertices per component
(F l.582–586). -/
def mesh : ℕ :=
  (exists_inscribed K 3 (fun _ => univ) (fun _ => isOpen_univ)
    (fun _ => subset_univ _)).choose

/-- The chosen mesh has at least three vertices (F l.582–586). -/
theorem three_le_mesh : 3 ≤ mesh K :=
  (exists_inscribed K 3 (fun _ => univ) (fun _ => isOpen_univ)
    (fun _ => subset_univ _)).choose_spec.1

/-- The chosen common mesh is nonzero (F l.582–586). -/
instance : NeZero (mesh K) := ⟨(lt_of_lt_of_le (by decide : 0 < 3) (three_le_mesh K)).ne'⟩

/-- Every inscribed component at the chosen common mesh is simple (F l.582–586). -/
theorem simple_mesh (i : Fin n) : ((family K (mesh K)).component i).IsSimple ℝ :=
  (exists_inscribed K 3 (fun _ => univ) (fun _ => isOpen_univ)
    (fun _ => subset_univ _)).choose_spec.2.2.1 i

/-- Distinct components at the chosen mesh have disjoint entire boundaries
(F l.582–586). -/
theorem disjoint_mesh : Pairwise (fun i j =>
    Disjoint (((family K (mesh K)).component i).boundary ℝ)
      (((family K (mesh K)).component j).boundary ℝ)) :=
  (exists_inscribed K 3 (fun _ => univ) (fun _ => isOpen_univ)
    (fun _ => subset_univ _)).choose_spec.2.2.2.1

/-- A constructed polygonal link sampled from the actual smooth component maps.
The simultaneous topological comparison is proved below; smooth framing transport
is a separate construction (F l.1189–1195). -/
def polygonal : PolygonLink V where
  count := n
  component i := ⟨mesh K, (family K (mesh K)).component i, simple_mesh K i⟩
  disjoint := disjoint_mesh K

/-- The polygonal link retains the original number of components (F l.582–586). -/
@[simp] theorem count_polygonal : (polygonal K).count = n := rfl

/-- The chosen polygonal link uses the same inscribed family in the projection
construction (F l.582–586). -/
@[simp] theorem toFamily_polygonal : (polygonal K).toFamily = family K (mesh K) := rfl

/-- Every polygon vertex is the specified point on the original oriented circle
(F l.582–586). -/
@[simp] theorem vertex_polygonal (i : Fin n) (j : Fin (mesh K)) :
    ((polygonal K).component i).toPolygon j = K i (Circle.exp (j * (2 * Real.pi / mesh K))) :=
  Polygon.inscribed_apply _ _ _ _

/-- Polygon vertices belong to their original smooth component (F l.582–586). -/
theorem vertex_mem_range (i : Fin n) (j : Fin (mesh K)) :
    ((polygonal K).component i).toPolygon j ∈ Set.range (K i) :=
  ⟨Circle.exp (j * (2 * Real.pi / mesh K)), (vertex_polygonal K i j).symm⟩

/-- The constructed polygonal link admits one regular projection controlling
self-crossings and crossings between different components (F l.582–586). -/
theorem exists_regular_projection (hV : Module.finrank ℝ V = 3) (p₀ : V) :
    ∃ d : V, d ≠ 0 ∧
      (polygonal K).toFamily.IsRegularProjection (TauCeti.projAlong ℝ p₀ d) ∧
      ((polygonal K).toFamily.doublePoints (TauCeti.projAlong ℝ p₀ d)).Finite :=
  (polygonal K).exists_ne_zero_isRegularProjection hV p₀

/-- The same chosen polygons used for vertices and physical crossings are ambient
isotopic to the entire original link, with each original component label retained.
This is one topological ambient isotopy, not independent componentwise comparisons.
F l.582–586, 1189–1195. -/
theorem exists_ambientIsotopy_polygonal : ∃ Φ : AmbientIsotopy V,
    ∀ i, Φ.final '' Set.range (K i) = ((polygonal K).component i).toPolygon.boundary ℝ := by
  exact (exists_inscribed K 3 (fun _ => univ) (fun _ => isOpen_univ)
    (fun _ => subset_univ _)).choose_spec.2.2.2.2.2.elim fun Φ hΦ => ⟨Φ, hΦ.1⟩

/-- The simultaneous ambient comparison carries the full smooth link range onto
exactly the chosen polygonal support. F l.582–586, 1189–1195. -/
theorem exists_ambientIsotopy_support : ∃ Φ : AmbientIsotopy V,
    Φ.final '' K.range = (polygonal K).support := by
  obtain ⟨Φ, hΦ⟩ := exists_ambientIsotopy_polygonal K
  have hKrange : K.range = ⋃ i, Set.range (K i) := Set.ext fun x => by
    simp only [SmoothLinkEmbedding.mem_range_iff, mem_iUnion, mem_range]
  exact ⟨Φ, by simpa only [hKrange, PolygonLink.support, polygonal, image_iUnion]
    using congrArg (fun S : Fin n → Set V => ⋃ i, S i) (funext hΦ)⟩

end SmoothLinkPolygons

end ExoticS4.Movie
