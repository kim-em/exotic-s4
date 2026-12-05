/-
Finite-component polygon projections for GM.1 (F l.582–586, 590–598).
-/
module

public import TauCeti.Geometry.Polygon.DoublePoint

/-!
# One regular projection for a finite family of polygons

Componentwise regularity does not exclude triple points involving different components.
We cover all component edges by one auxiliary polygonal walk and apply TauCeti's
regular-projection theorem once. The extra joining edges belong only to that auxiliary
walk; they are never included in the realized link. Simplicity of the walk is unnecessary.
This is a polygonal leaf of GM.1, not a smooth framed-link presentation theorem.
-/

@[expose] public section

namespace ExoticS4.Movie

open Set

variable {V : Type*}

/-- An auxiliary polygon visiting the endpoints of each segment in turn, then `p₀`.
Its even-numbered edges are exactly the specified segments. -/
def segmentCover {n : ℕ} (p₀ : V) (a b : Fin n → V) : Polygon V (2 * n + 1) :=
  ⟨fun j => if h : j.val / 2 < n then
    if j.val % 2 = 0 then a ⟨j.val / 2, h⟩ else b ⟨j.val / 2, h⟩ else p₀⟩

private theorem segmentCover_even {n : ℕ} (p₀ : V) (a b : Fin n → V) (i : Fin n) :
    segmentCover p₀ a b ⟨2 * i.val, by omega⟩ = a i := by
  simp [segmentCover, i.isLt]

private theorem segmentCover_odd {n : ℕ} (p₀ : V) (a b : Fin n → V) (i : Fin n) :
    segmentCover p₀ a b ⟨2 * i.val + 1, by omega⟩ = b i := by
  simp [segmentCover, Nat.add_div, i.isLt]

section Algebraic

variable [AddCommGroup V] [Module ℝ V]

private theorem segmentCover_edgePath {n : ℕ} (p₀ : V) (a b : Fin n → V) (i : Fin n) :
    (segmentCover p₀ a b).edgePath ℝ ⟨2 * i.val, by omega⟩ =
      AffineMap.lineMap (a i) (b i) := by
  simp only [Polygon.edgePath, finRotate_of_lt (show 2 * i.val < 2 * n by omega),
    segmentCover_even, segmentCover_odd]

private theorem segment_subset_segmentCover {n : ℕ} (p₀ : V) (a b : Fin n → V)
    (i : Fin n) : affineSegment ℝ (a i) (b i) ⊆ (segmentCover p₀ a b).boundary ℝ := by
  simpa only [Polygon.boundary, Polygon.edgeSet, finRotate_of_lt (show 2 * i.val < 2 * n by omega),
    segmentCover_even, segmentCover_odd] using
    (subset_iUnion (fun j => (segmentCover p₀ a b).edgeSet ℝ j)
      (⟨2 * i.val, by omega⟩ : Fin (2 * n + 1)))

/-- A finite family of cyclic polygonal components, before imposing embedding conditions.
The cyclic vertex order records the traversal direction. F l.582–586. -/
structure PolygonFamily (V : Type*) where
  count : ℕ
  size : Fin count → ℕ
  component : (i : Fin count) → Polygon V (size i)

namespace PolygonFamily

variable (L : PolygonFamily V)

/-- The union of the component boundaries, with no auxiliary joining edges. -/
def support : Set V := ⋃ i, (L.component i).boundary ℝ

/-- The finite index type of all component edges (equivalently, all listed vertices). -/
abbrev Edge := (i : Fin L.count) × Fin (L.size i)

/-- A finite enumeration used only to apply TauCeti's single-polygon theorem. -/
noncomputable def edgeEnumeration : Fin (Fintype.card L.Edge) ≃ L.Edge :=
  (Fintype.equivFin L.Edge).symm

/-- An auxiliary walk containing every component edge; joining segments are not link data. -/
noncomputable def cover (p₀ : V) : Polygon V (2 * Fintype.card L.Edge + 1) :=
  segmentCover p₀ (fun j => L.component (L.edgeEnumeration j).1 (L.edgeEnumeration j).2)
    (fun j => L.component (L.edgeEnumeration j).1
      (finRotate _ (L.edgeEnumeration j).2))

/-- Every original edge is contained in the auxiliary walk. -/
theorem edge_subset_cover (p₀ : V) (i : Fin L.count) (j : Fin (L.size i)) :
    (L.component i).edgeSet ℝ j ⊆ (L.cover p₀).boundary ℝ := by
  exact Eq.mp (congrArg
    (fun e : L.Edge => affineSegment ℝ (L.component e.1 e.2)
      (L.component e.1 (finRotate _ e.2)) ⊆ (L.cover p₀).boundary ℝ)
    (L.edgeEnumeration.apply_symm_apply ⟨i, j⟩))
    (segment_subset_segmentCover p₀
      (fun k => L.component (L.edgeEnumeration k).1 (L.edgeEnumeration k).2)
      (fun k => L.component (L.edgeEnumeration k).1
        (finRotate _ (L.edgeEnumeration k).2)) (L.edgeEnumeration.symm ⟨i, j⟩))

/-- The entire family support is contained in one polygon boundary. -/
theorem support_subset_cover (p₀ : V) : L.support ⊆ (L.cover p₀).boundary ℝ := by
  simpa only [support, Polygon.boundary] using
    iUnion_subset (fun i => iUnion_subset (fun j => L.edge_subset_cover p₀ i j))

omit [AddCommGroup V] [Module ℝ V] in
/-- Every component vertex is a vertex of the auxiliary walk. -/
theorem exists_cover_vertex (p₀ : V) (i : Fin L.count) (j : Fin (L.size i)) :
    ∃ k, L.cover p₀ k = L.component i j := by
  exact ⟨⟨2 * (L.edgeEnumeration.symm ⟨i, j⟩).val, by omega⟩,
    (segmentCover_even p₀
      (fun k => L.component (L.edgeEnumeration k).1 (L.edgeEnumeration k).2)
      (fun k => L.component (L.edgeEnumeration k).1
        (finRotate _ (L.edgeEnumeration k).2)) _).trans
      (congrArg (fun e : L.Edge => L.component e.1 e.2)
        (L.edgeEnumeration.apply_symm_apply ⟨i, j⟩))⟩

/-- Global regularity: at most two support points per fibre, and no vertex shares a
fibre with another point of any component. This includes intercomponent crossings. -/
structure IsRegularProjection {Q : Type*} (π : V → Q) : Prop where
  eq_or_eq_or_eq_of_apply_eq {x y z : V} : x ∈ L.support → y ∈ L.support →
    z ∈ L.support → π x = π y → π x = π z → x = y ∨ x = z ∨ y = z
  eq_vertex_of_apply_eq (i : Fin L.count) (j : Fin (L.size i)) {x : V} :
    x ∈ L.support → π x = π (L.component i j) → x = L.component i j

/-- Restrict TauCeti regularity of the auxiliary walk to global family regularity. -/
theorem isRegularProjection_of_cover {Q : Type*} {π : V → Q} (p₀ : V)
    (hπ : (L.cover p₀).IsRegularProjection ℝ π) : L.IsRegularProjection π := by
  refine ⟨fun hx hy hz => hπ.eq_or_eq_or_eq_of_apply_eq
    (L.support_subset_cover p₀ hx) (L.support_subset_cover p₀ hy)
    (L.support_subset_cover p₀ hz), ?_⟩
  intro i j x hx hxi
  obtain ⟨k, hk⟩ := L.exists_cover_vertex p₀ i j
  exact (hπ.eq_vertex_of_apply_eq k (L.support_subset_cover p₀ hx)
    (hxi.trans (congrArg π hk.symm))).trans hk

/-- Double points on the union, including pairs from different components. -/
def doublePoints {Q : Type*} (π : V → Q) : Set V :=
  {x | x ∈ L.support ∧ ∃ y ∈ L.support, y ≠ x ∧ π y = π x}

/-- The auxiliary walk controls all actual double points, including mixed crossings. -/
theorem doublePoints_subset_cover {Q : Type*} (π : V → Q) (p₀ : V) :
    L.doublePoints π ⊆ (L.cover p₀).doublePoints ℝ π := by
  exact fun _ ⟨hx, y, hy, hne, heq⟩ =>
    Polygon.mem_doublePoints.mpr
      ⟨L.support_subset_cover p₀ hx, y, L.support_subset_cover p₀ hy, hne, heq⟩

/-- F l.582–586: finitely many polygonal components have a common nonzero regular
projection, with finitely many double points on their union. The proof reuses TauCeti
for the auxiliary walk and then discards its joining segments. -/
theorem exists_ne_zero_isRegularProjection (hV : Module.finrank ℝ V = 3) (p₀ : V) :
    ∃ d : V, d ≠ 0 ∧ L.IsRegularProjection (Polygon.projAlong ℝ p₀ d) ∧
      (L.doublePoints (Polygon.projAlong ℝ p₀ d)).Finite := by
  obtain ⟨d, hd, hπ⟩ := Polygon.exists_ne_zero_isRegularProjection hV (L.cover p₀) p₀
  exact ⟨d, hd, L.isRegularProjection_of_cover p₀ hπ,
    hπ.finite_doublePoints.subset (L.doublePoints_subset_cover _ p₀)⟩

end PolygonFamily

end Algebraic

namespace PolygonFamily

variable [NormedAddCommGroup V] [NormedSpace ℝ V] (L : PolygonFamily V)

/-- A common regular direction can be chosen arbitrarily close to any direction.
F l.582–586; density comes from TauCeti's single auxiliary polygon, rather than an
intersection of componentwise dense sets. -/
theorem dense_setOf_isRegularProjection (hV : Module.finrank ℝ V = 3) (p₀ : V) :
    Dense {d : V | L.IsRegularProjection (Polygon.projAlong ℝ p₀ d) ∧
      (L.doublePoints (Polygon.projAlong ℝ p₀ d)).Finite} := by
  exact Dense.mono (s₁ := {d : V |
    (L.cover p₀).IsRegularProjection ℝ (Polygon.projAlong ℝ p₀ d)})
    (fun {d} (hπ : (L.cover p₀).IsRegularProjection ℝ (Polygon.projAlong ℝ p₀ d)) =>
      ⟨L.isRegularProjection_of_cover p₀ hπ,
        hπ.finite_doublePoints.subset (L.doublePoints_subset_cover _ p₀)⟩)
    (Polygon.dense_setOf_isRegularProjection hV (L.cover p₀) p₀)

end PolygonFamily

end ExoticS4.Movie
