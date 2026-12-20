/- Physical crossing pairs in a polygonal link (F l.582–586, 1272–1283). -/
module

public import ExoticS4.Lib.Movie.PolygonLink

/-!
# Crossing sheets of a globally regular polygonal link projection

The partner involution includes self-crossings and crossings between distinct
components. Its two points are actual spatial points, and their components are
recovered from the embedded polygonal link. This does not identify the signs or
framing corrections of algebraic crossing leaves (F l.1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.PolygonLink

open Set Function TauCeti

variable {V Q : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (L : PolygonLink V) (π : V → Q)

/-- Spatial points on the actual link lying over double points (F l.582–586). -/
abbrev CrossingPoint := L.toFamily.doublePoints π

/-- The other actual spatial point in the same projection fibre (F l.582–586). -/
def partnerPoint (x : L.CrossingPoint π) : V := x.property.2.choose

/-- The partner belongs to the original link support (F l.582–586). -/
theorem partnerPoint_mem (x : L.CrossingPoint π) : L.partnerPoint π x ∈ L.support :=
  x.property.2.choose_spec.1

/-- The partner is a distinct spatial point (F l.582–586). -/
theorem partnerPoint_ne (x : L.CrossingPoint π) : L.partnerPoint π x ≠ x :=
  x.property.2.choose_spec.2.1

/-- The partner has the same projected point (F l.582–586). -/
theorem project_partnerPoint (x : L.CrossingPoint π) : π (L.partnerPoint π x) = π x :=
  x.property.2.choose_spec.2.2

/-- Global regularity makes the other spatial sheet unique, including at a
crossing between distinct components (F l.582–586). -/
theorem eq_partnerPoint (hπ : L.toFamily.IsRegularProjection π) (x : L.CrossingPoint π)
    {y : V} (hy : y ∈ L.support) (hne : y ≠ x) (heq : π y = π x) :
    y = L.partnerPoint π x := by
  exact (hπ.eq_or_eq_or_eq_of_apply_eq x.property.1 hy (L.partnerPoint_mem π x)
    heq.symm (L.project_partnerPoint π x).symm).resolve_left hne.symm
      |>.resolve_left (L.partnerPoint_ne π x).symm

/-- The other crossing sheet, retaining its double-point certificate
(F l.582–586). -/
def partner (x : L.CrossingPoint π) : L.CrossingPoint π :=
  ⟨L.partnerPoint π x, L.partnerPoint_mem π x, x, x.property.1,
    (L.partnerPoint_ne π x).symm, (L.project_partnerPoint π x).symm⟩

/-- Partner points are the actual distinct spatial sheets (F l.582–586). -/
@[simp] theorem coe_partner (x : L.CrossingPoint π) :
    (L.partner π x : V) = L.partnerPoint π x := rfl

/-- Partner exchange preserves the actual projection (F l.582–586). -/
theorem project_partner (x : L.CrossingPoint π) : π (L.partner π x) = π x :=
  L.project_partnerPoint π x

/-- Global regularity makes exchanging the two crossing sheets an involution
(F l.582–586). -/
theorem involutive_partner (hπ : L.toFamily.IsRegularProjection π) :
    Involutive (L.partner π) := by
  intro x
  exact Subtype.ext (L.eq_partnerPoint π hπ (L.partner π x) x.property.1
    (L.partnerPoint_ne π x).symm (L.project_partner π x).symm).symm

/-- No spatial sheet is its own partner (F l.582–586). -/
theorem partner_ne (x : L.CrossingPoint π) : L.partner π x ≠ x :=
  fun h => L.partnerPoint_ne π x (congrArg Subtype.val h)

/-- The actual double points are paired by crossings, including mixed-component
crossings (F l.582–586). -/
def crossingMatching (hπ : L.toFamily.IsRegularProjection π) :
    PerfectMatching (L.CrossingPoint π) :=
  PerfectMatching.ofInvolutive (L.involutive_partner π hπ) (L.partner_ne π)

/-- Recover the original component containing an actual support point
(F l.582–586). -/
def componentIndex (x : L.support) : Fin L.count := (mem_iUnion.mp x.property).choose

/-- The recovered component contains the specified spatial point (F l.582–586). -/
theorem mem_componentIndex (x : L.support) :
    (x : V) ∈ ((L.component (L.componentIndex x)).toPolygon.boundary ℝ) :=
  (mem_iUnion.mp x.property).choose_spec

/-- Component recovery is independent of the membership witness, by disjointness
of the entire original component boundaries (F l.582–586). -/
theorem componentIndex_eq (x : L.support) (i : Fin L.count)
    (hi : (x : V) ∈ (L.component i).toPolygon.boundary ℝ) : L.componentIndex x = i := by
  by_contra hne
  exact Set.disjoint_left.mp (L.disjoint hne) (L.mem_componentIndex x) hi

/-- Signed displacement from the other crossing sheet in the viewing direction.
Positive displacement means over, as viewed from the side towards `d`
(F l.582–586; the mirrored algebraic sign at 1273 is a separate comparison). -/
def separation (p₀ d : V) (x : L.CrossingPoint (TauCeti.projAlong ℝ p₀ d)) : ℝ :=
  (TauCeti.projAlong_eq_projAlong_iff.mp (L.project_partner _ x).symm).choose

/-- The signed displacement is computed from the two actual spatial sheets
(F l.582–586). -/
theorem separation_smul (p₀ d : V) (x : L.CrossingPoint (TauCeti.projAlong ℝ p₀ d)) :
    L.separation p₀ d x • d = (x : V) - L.partner _ x :=
  (TauCeti.projAlong_eq_projAlong_iff.mp (L.project_partner _ x).symm).choose_spec

/-- Actual distinct crossing sheets have nonzero displacement (F l.582–586). -/
theorem separation_ne_zero (p₀ d : V)
    (x : L.CrossingPoint (TauCeti.projAlong ℝ p₀ d)) : L.separation p₀ d x ≠ 0 := by
  intro hzero
  exact L.partnerPoint_ne _ x ((sub_eq_zero.mp
    (show (x : V) - L.partner _ x = 0 from
      (L.separation_smul p₀ d x).symm.trans (by rw [hzero, zero_smul]))).symm)

/-- Exchanging the two actual sheets reverses their signed spatial displacement
(F l.582–586). -/
theorem separation_partner (p₀ d : V) (hd : d ≠ 0)
    (hπ : L.toFamily.IsRegularProjection (TauCeti.projAlong ℝ p₀ d))
    (x : L.CrossingPoint (TauCeti.projAlong ℝ p₀ d)) :
    L.separation p₀ d (L.partner _ x) = -L.separation p₀ d x := by
  apply smul_left_injective ℝ hd
  simp only [L.separation_smul, neg_smul, L.involutive_partner _ hπ x, neg_sub]

/-- Exactly one of the two physical sheets has positive displacement
(F l.582–586). The disjointness assertion is `not_positive_partner` below. -/
theorem positive_or_positive_partner (p₀ d : V) (hd : d ≠ 0)
    (hπ : L.toFamily.IsRegularProjection (TauCeti.projAlong ℝ p₀ d))
    (x : L.CrossingPoint (TauCeti.projAlong ℝ p₀ d)) :
    0 < L.separation p₀ d x ∨ 0 < L.separation p₀ d (L.partner _ x) := by
  simpa only [L.separation_partner p₀ d hd hπ, neg_pos, or_comm] using
    lt_or_gt_of_ne (L.separation_ne_zero p₀ d x)

/-- Both sheets cannot be the over sheet at the same crossing (F l.582–586). -/
theorem not_positive_partner (p₀ d : V) (hd : d ≠ 0)
    (hπ : L.toFamily.IsRegularProjection (TauCeti.projAlong ℝ p₀ d))
    (x : L.CrossingPoint (TauCeti.projAlong ℝ p₀ d)) (hx : 0 < L.separation p₀ d x) :
    ¬0 < L.separation p₀ d (L.partner _ x) := by
  simpa only [L.separation_partner p₀ d hd hπ, neg_pos] using not_lt_of_ge hx.le

/-- Crossings indexed by their unique over sheet in the original spatial link.
This convention includes mixed-component crossings (F l.582–586). -/
abbrev Crossing (p₀ d : V) :=
  {x : L.CrossingPoint (TauCeti.projAlong ℝ p₀ d) // 0 < L.separation p₀ d x}

/-- A projection with finitely many double points has finitely many actual
crossings, with no auxiliary joining-edge crossings (F l.582–586). -/
theorem finite_crossing (p₀ d : V)
    (hfin : (L.toFamily.doublePoints (TauCeti.projAlong ℝ p₀ d)).Finite) :
    Finite (L.Crossing p₀ d) := by
  let := hfin.to_subtype
  infer_instance

/-- Enumerate only actual crossings of the link projection (F l.582–586). -/
def crossingEnumeration (p₀ d : V)
    (hfin : (L.toFamily.doublePoints (TauCeti.projAlong ℝ p₀ d)).Finite) :
    Fin (Nat.card (L.Crossing p₀ d)) ≃ L.Crossing p₀ d :=
  (@Finite.equivFin _ (L.finite_crossing p₀ d hfin)).symm

/-- The actual over sheet of a crossing (F l.582–586). -/
def overPoint {p₀ d : V} (c : L.Crossing p₀ d) : V := c.val.val

/-- The actual under sheet of the same crossing (F l.582–586). -/
def underPoint {p₀ d : V} (c : L.Crossing p₀ d) : V := L.partner _ c.val

/-- The two physical sheets are distinct (F l.582–586). -/
theorem overPoint_ne_underPoint {p₀ d : V} (c : L.Crossing p₀ d) :
    L.overPoint c ≠ L.underPoint c := (L.partnerPoint_ne _ c.val).symm

/-- Both physical sheets have the same projected point (F l.582–586). -/
theorem project_overPoint_eq_underPoint {p₀ d : V} (c : L.Crossing p₀ d) :
    TauCeti.projAlong ℝ p₀ d (L.overPoint c) =
      TauCeti.projAlong ℝ p₀ d (L.underPoint c) := (L.project_partner _ c.val).symm

/-- The over sheet lies a positive distance in the viewing direction from the
under sheet. This is a spatial over/under statement, not a crossing-sign choice
(F l.582–586, 1273). -/
theorem exists_pos_smul_eq_overPoint_sub_underPoint {p₀ d : V} (c : L.Crossing p₀ d) :
    ∃ a : ℝ, 0 < a ∧ a • d = L.overPoint c - L.underPoint c :=
  ⟨L.separation p₀ d c.val, c.property, L.separation_smul p₀ d c.val⟩

/-- The actual component of the over sheet (F l.582–586). -/
def overComponent {p₀ d : V} (c : L.Crossing p₀ d) : Fin L.count :=
  L.componentIndex ⟨L.overPoint c, c.val.property.1⟩

/-- The actual component of the under sheet, which need not equal the over
component (F l.582–586). -/
def underComponent {p₀ d : V} (c : L.Crossing p₀ d) : Fin L.count :=
  L.componentIndex ⟨L.underPoint c, L.partnerPoint_mem _ c.val⟩

/-- The over-component label belongs to the actual sheet (F l.582–586). -/
theorem overPoint_mem_component {p₀ d : V} (c : L.Crossing p₀ d) :
    L.overPoint c ∈ (L.component (L.overComponent c)).toPolygon.boundary ℝ :=
  L.mem_componentIndex ⟨L.overPoint c, c.val.property.1⟩

/-- The under-component label belongs to the actual sheet (F l.582–586). -/
theorem underPoint_mem_component {p₀ d : V} (c : L.Crossing p₀ d) :
    L.underPoint c ∈ (L.component (L.underComponent c)).toPolygon.boundary ℝ :=
  L.mem_componentIndex ⟨L.underPoint c, L.partnerPoint_mem _ c.val⟩

/-- Every spatial double point occurs as one of the two physical sheets of an
actual crossing; no self-crossing or mixed crossing is omitted (F l.582–586). -/
theorem exists_crossing_of_doublePoint (p₀ d : V) (hd : d ≠ 0)
    (hπ : L.toFamily.IsRegularProjection (TauCeti.projAlong ℝ p₀ d))
    (x : L.CrossingPoint (TauCeti.projAlong ℝ p₀ d)) :
    ∃ c : L.Crossing p₀ d, (x : V) = L.overPoint c ∨ (x : V) = L.underPoint c := by
  rcases L.positive_or_positive_partner p₀ d hd hπ x with hx | hx
  · exact ⟨⟨x, hx⟩, Or.inl rfl⟩
  · exact ⟨⟨L.partner _ x, hx⟩, Or.inr
      (congrArg Subtype.val (L.involutive_partner _ hπ x)).symm⟩

/-- Each projected crossing has exactly one over-sheet index. Thus the finite
crossing enumeration neither omits nor duplicates a projected crossing
(F l.582–586). -/
theorem crossing_projection_injective (p₀ d : V) (hd : d ≠ 0)
    (hπ : L.toFamily.IsRegularProjection (TauCeti.projAlong ℝ p₀ d)) :
    Injective (fun c : L.Crossing p₀ d => TauCeti.projAlong ℝ p₀ d (L.overPoint c)) := by
  refine fun c e heq => Subtype.ext (Subtype.ext ?_)
  by_contra hne
  have hp : e.val = L.partner _ c.val := Subtype.ext
    (L.eq_partnerPoint _ hπ c.val e.val.property.1 (Ne.symm hne) heq.symm)
  exact L.not_positive_partner p₀ d hd hπ c.val c.property (hp ▸ e.property)

/-- No original component vertex is a double point of the globally regular
projection (F l.582–586). -/
theorem vertex_not_doublePoint (hπ : L.toFamily.IsRegularProjection π)
    (i : Fin L.count) (j : Fin (L.component i).numVertices) :
    (L.component i).toPolygon j ∉ L.toFamily.doublePoints π := by
  intro hx
  exact L.partnerPoint_ne π ⟨_, hx⟩ (hπ.eq_vertex_of_apply_eq i j
    (L.partnerPoint_mem π ⟨_, hx⟩) (L.project_partnerPoint π ⟨_, hx⟩))

/-- Every physical crossing sheet lies in the interior of an original edge of
its recovered component (F l.582–586). -/
theorem exists_open_edge_of_doublePoint (hπ : L.toFamily.IsRegularProjection π)
    (x : L.CrossingPoint π) :
    ∃ j : Fin (L.component (L.componentIndex ⟨x, x.property.1⟩)).numVertices,
      ∃ t ∈ Ioo (0 : ℝ) 1,
        (L.component (L.componentIndex ⟨x, x.property.1⟩)).toPolygon.edgePath ℝ j t = x := by
  obtain ⟨j, t, ht, heq⟩ := Polygon.mem_boundary_iff.mp
    (L.mem_componentIndex ⟨x, x.property.1⟩)
  have h0 : t ≠ 0 := fun h => L.vertex_not_doublePoint π hπ
    (L.componentIndex ⟨x, x.property.1⟩) j
    ((congrArg (fun y : V => y ∈ L.toFamily.doublePoints π)
      (heq.symm.trans (by simp only [h, Polygon.edgePath, AffineMap.lineMap_apply_zero]))).mp
        x.property)
  have h1 : t ≠ 1 := fun h => L.vertex_not_doublePoint π hπ
    (L.componentIndex ⟨x, x.property.1⟩) (finRotate _ j)
    ((congrArg (fun y : V => y ∈ L.toFamily.doublePoints π)
      (heq.symm.trans (by simp only [h, Polygon.edgePath, AffineMap.lineMap_apply_one]))).mp
        x.property)
  exact ⟨j, t, ⟨lt_of_le_of_ne ht.1 h0.symm, lt_of_le_of_ne ht.2 h1⟩, heq⟩

end ExoticS4.Movie.PolygonLink
