/- Exterior cuts at actual vertex squares (F l.1189–1195, 1272–1275). -/
module

public import ExoticS4.Lib.Movie.SmoothProjectionSquares

/-!
# Source parameters of the physical square ports

The boundaries of the disjoint vertex squares meet only regular source points.
Their preimages are finite. These actual parameters subdivide the original
positive arcs before the exterior intervals are selected.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.SmoothSphericalCrossings

open Set Function TauCeti Topology
open scoped ContDiff Manifold Topology

variable {L : FramedLink} {p : LinkPole L}

/-- Every actual vertex square is compact, including its physical ports
(F l.1189–1195, 1272–1275). -/
theorem IsVertexSquare.isCompact {v : projectionVertices L p} {K : Set (ℝ × ℝ)}
    (h : IsVertexSquare L p v K) : IsCompact K := by
  rcases h with ⟨δ, -, -, -, rfl, -⟩ | ⟨c, δ, -, -, -, rfl, -⟩
  · exact (isCompact_closedBall _ _).image (contDiff_arcParametrization L p _).continuous
  · exact (isCompact_closedBall _ _).image (contDiff_crossingParametrization c).continuous

/-- Every physical square includes its frontier (F l.1189–1195). -/
theorem IsVertexSquare.isClosed {v : projectionVertices L p} {K : Set (ℝ × ℝ)}
    (h : IsVertexSquare L p v K) : IsClosed K := h.isCompact.isClosed

variable (L p) (K : projectionVertices L p → Set (ℝ × ℝ))
    (hK : ∀ v, IsVertexSquare L p v (K v))
    (hdisj : Pairwise (fun v w => Disjoint (K v) (K w)))

include hK hdisj

/-- No actual projected vertex lies on any of the square frontiers
(F l.1189–1195, 1272–1275). -/
theorem vertex_notMem_square_frontier (v w : projectionVertices L p) :
    w.val ∉ frontier (K v) := by
  by_cases h : w = v
  · exact fun hf => disjoint_left.mp disjoint_interior_frontier ((hK v).mem_interior)
      (h ▸ hf)
  · exact fun hf => disjoint_left.mp (hdisj h)
      (interior_subset ((hK w).mem_interior))
      ((hK v).isClosed.closure_eq ▸ frontier_subset_closure hf)

omit hK hdisj in
/-- All physical ports on the simultaneous vertex-square frontiers
(F l.1189–1195, 1272–1275). -/
def squarePorts : Set (ℝ × ℝ) :=
  ⋃ v, frontier (K v) ∩ range (projectedPoint L p)

omit hdisj in
/-- Only finitely many physical ports occur (F l.1189–1195). -/
theorem finite_squarePorts : (squarePorts L p K).Finite :=
  finite_iUnion fun v => (hK v).finite_frontier_inter

/-- The physical ports are disjoint from all actual projected vertices
(F l.1189–1195, 1272–1275). -/
theorem squarePorts_notMem_vertices {y : ℝ × ℝ} (hy : y ∈ squarePorts L p K) :
    y ∉ projectionVertices L p :=
  fun hv => (mem_iUnion.mp hy).elim fun v hp =>
    vertex_notMem_square_frontier L p K hK hdisj v ⟨y, hv⟩ hp.1

omit hK hdisj in
/-- Every source above the complement of the projected vertices is regular
in the full projection (F l.1189–1195, 1272–1275). -/
theorem isRegularArcPoint_of_projected_notMem_vertices {x : Parameter L}
    (hx : projectedPoint L p x ∉ projectionVertices L p) : IsRegularArcPoint L p x := by
  rcases regular_or_crossing L p x with h | ⟨c, h⟩
  · exact h
  · exact (hx (h.elim
      (fun h => ⟨overVertex L p c, congrArg (projectedPoint L p) h.symm⟩)
      (fun h => ⟨underVertex L p c, congrArg (projectedPoint L p) h.symm⟩))).elim

/-- Projection is injective on all source points above physical ports.
In particular no crossing sheet is mistaken for a port
(F l.1189–1195, 1272–1275). -/
theorem injOn_projected_squarePorts :
    InjOn (projectedPoint L p) ((projectedPoint L p) ⁻¹' squarePorts L p K) :=
  fun _ hx y _ hxy => ((isRegularArcPoint_of_projected_notMem_vertices L p
    (squarePorts_notMem_vertices L p K hK hdisj hx)) y
      (congrArg Complex.equivRealProdCLM.symm hxy.symm)).symm

/-- There are finitely many actual source points above the physical ports
(F l.1189–1195, 1272–1275). -/
theorem finite_squarePortSources :
    ((projectedPoint L p) ⁻¹' squarePorts L p K).Finite :=
  (finite_squarePorts L p K hK).preimage (injOn_projected_squarePorts L p K hK hdisj)

omit hK hdisj in
/-- Source points on a specified original component above physical ports
(F l.1189–1195, 1272–1275). -/
def squarePortSourcesOn (i : Fin (SphericalLinkCircles.count L)) : Set (Parameter L) :=
  {x | x.1 = i ∧ projectedPoint L p x ∈ squarePorts L p K}

/-- Every component has finitely many physical port sources
(F l.1189–1195, 1272–1275). -/
theorem finite_squarePortSourcesOn (i : Fin (SphericalLinkCircles.count L)) :
    (squarePortSourcesOn L p K i).Finite :=
  (finite_squarePortSources L p K hK hdisj).subset (fun _ hx => hx.2)

/-- Subdivide at the actual source parameters of every square port, retaining
all original cuts and the same positive component parametrizations
(F l.1189–1195, 1272–1275). -/
def portCutAngles (i : Fin (SphericalLinkCircles.count L)) : Finset ℝ :=
  cutAngles L p ∪ ((finite_squarePortSourcesOn L p K hK hdisj i).image
    (fun x : Parameter L => Complex.arg x.2)).toFinset

variable (i : Fin (SphericalLinkCircles.count L))

/-- The new finite subdivision retains every original cut
(F l.1189–1195, 1272–1275). -/
theorem cutAngles_subset_portCutAngles : cutAngles L p ⊆ portCutAngles L p K hK hdisj i :=
  Finset.subset_union_left

/-- Every new cut lies in the same closed angular period
(F l.1189–1195, 1272–1275). -/
theorem portCutAngles_subset : (portCutAngles L p K hK hdisj i : Set ℝ) ⊆
    Icc (-Real.pi) Real.pi := by
  intro t ht
  rcases Finset.mem_union.mp ht with ht | ht
  · exact cutAngles_subset L p ht
  · exact (((finite_squarePortSourcesOn L p K hK hdisj i).image
      (fun x : Parameter L => Complex.arg x.2)).mem_toFinset.mp ht).elim fun x hx =>
      hx.2 ▸ ⟨(Complex.neg_pi_lt_arg x.2).le, Complex.arg_le_pi x.2⟩

/-- The original angular cuts and every physical port subdivide each
positive component circle into consecutive intervals
(F l.1189–1195, 1272–1275). -/
def PortCutInterval (i : Fin (SphericalLinkCircles.count L)) :=
  {q : ℝ × ℝ // q.1 ∈ portCutAngles L p K hK hdisj i ∧
  q.2 ∈ portCutAngles L p K hK hdisj i ∧ q.1 < q.2 ∧
    ∀ t ∈ portCutAngles L p K hK hdisj i, t ∉ Ioo q.1 q.2}

/-- The simultaneous square-port subdivision has finitely many intervals
(F l.1189–1195). -/
instance : Finite (PortCutInterval L p K hK hdisj i) :=
  Finite.of_injective (fun e : PortCutInterval L p K hK hdisj i =>
    ((⟨e.val.1, e.property.1⟩, ⟨e.val.2, e.property.2.1⟩) :
      ↥(portCutAngles L p K hK hdisj i) × ↥(portCutAngles L p K hK hdisj i)))
    (fun _ _ h => Subtype.ext (Prod.ext (congrArg (fun q => q.1.val) h)
      (congrArg (fun q => q.2.val) h)))

namespace PortCutInterval

variable {L p K hK hdisj i} (e : PortCutInterval L p K hK hdisj i)

/-- Initial angle in the original positive parametrization (F l.1189–1195). -/
def lower : ℝ := e.val.1

/-- Final angle in the same positive parametrization (F l.1189–1195). -/
def upper : ℝ := e.val.2

/-- Each refined interval has positive length (F l.1189–1195). -/
theorem lower_lt_upper : e.lower < e.upper := e.property.2.2.1

/-- No original cut or physical port parameter lies inside a refined interval
(F l.1189–1195, 1272–1275). -/
theorem notMem_portCutAngles {t : ℝ} (ht : t ∈ Ioo e.lower e.upper) :
    t ∉ portCutAngles L p K hK hdisj i := fun hc => e.property.2.2.2 t hc ht

/-- A refined interval has no original vertex parameters in its interior
(F l.1189–1195, 1272–1275). -/
theorem notMem_cutAngles {t : ℝ} (ht : t ∈ Ioo e.lower e.upper) :
    t ∉ cutAngles L p := fun hc => e.notMem_portCutAngles ht
      (cutAngles_subset_portCutAngles L p K hK hdisj i hc)

/-- All closed refined intervals stay in the original angular period
(F l.1189–1195). -/
theorem Icc_subset : Icc e.lower e.upper ⊆ Icc (-Real.pi) Real.pi :=
  fun _ ht => ⟨(portCutAngles_subset L p K hK hdisj i e.property.1).1.trans ht.1,
    ht.2.trans (portCutAngles_subset L p K hK hdisj i e.property.2.1).2⟩

/-- The angular parameter is recovered throughout every open refined interval
(F l.1189–1195, 1272–1275). -/
theorem arg_exp {t : ℝ} (ht : t ∈ Ioo e.lower e.upper) :
    Complex.arg (Circle.exp t) = t :=
  Circle.arg_exp ((portCutAngles_subset L p K hK hdisj i e.property.1).1.trans_lt ht.1)
    (ht.2.le.trans (portCutAngles_subset L p K hK hdisj i e.property.2.1).2)

end PortCutInterval

/-- Every parameter away from the original vertices and physical ports
belongs to a refined open interval, selected by its adjacent cuts
(F l.1189–1195, 1272–1275). -/
theorem exists_portCutInterval_of_notMem {t : ℝ} (ht : t ∈ Icc (-Real.pi) Real.pi)
    (hnot : t ∉ portCutAngles L p K hK hdisj i) :
    ∃ e : PortCutInterval L p K hK hdisj i, t ∈ Ioo e.lower e.upper :=
  let s := (portCutAngles L p K hK hdisj i).filter (· ≤ t)
  let r := (portCutAngles L p K hK hdisj i).filter (t ≤ ·)
  have hs : s.Nonempty := ⟨-Real.pi, Finset.mem_filter.mpr
    ⟨cutAngles_subset_portCutAngles L p K hK hdisj i
      (distinguished_mem_cutAngles L p).1, ht.1⟩⟩
  have hr : r.Nonempty := ⟨Real.pi, Finset.mem_filter.mpr
    ⟨cutAngles_subset_portCutAngles L p K hK hdisj i
      (distinguished_mem_cutAngles L p).2.2, ht.2⟩⟩
  have ha := Finset.mem_filter.mp (s.max'_mem hs)
  have hb := Finset.mem_filter.mp (r.min'_mem hr)
  have hat : s.max' hs < t := lt_of_le_of_ne ha.2 (fun h => hnot (h ▸ ha.1))
  have htb : t < r.min' hr := lt_of_le_of_ne hb.2 (fun h => hnot (h.symm ▸ hb.1))
  have hgap : ∀ u ∈ portCutAngles L p K hK hdisj i,
      u ∉ Ioo (s.max' hs) (r.min' hr) :=
    fun u hu huh => if hut : u ≤ t then
      (s.le_max' u (Finset.mem_filter.mpr ⟨hu, hut⟩)).not_gt huh.1
    else
      (r.min'_le u (Finset.mem_filter.mpr ⟨hu, (not_le.mp hut).le⟩)).not_gt huh.2
  ⟨⟨(s.max' hs, r.min' hr), ha.1, hb.1, hat.trans htb, hgap⟩, hat, htb⟩

/-- Every physical port source contributes its actual principal argument
(F l.1189–1195, 1272–1275). -/
theorem arg_mem_portCutAngles {x : Parameter L}
    (hx : projectedPoint L p x ∈ squarePorts L p K) (hi : x.1 = i) :
    Complex.arg x.2 ∈ portCutAngles L p K hK hdisj i :=
  Finset.mem_union.mpr (Or.inr
    (((finite_squarePortSourcesOn L p K hK hdisj i).image
      (fun x : Parameter L => Complex.arg x.2)).mem_toFinset.mpr ⟨x, ⟨hi, hx⟩, rfl⟩))

namespace PortCutInterval

variable {L p K hK hdisj i} (e : PortCutInterval L p K hK hdisj i)

/-- An open refined interval meets none of the physical ports
(F l.1189–1195, 1272–1275). -/
theorem notMem_squarePorts {t : ℝ} (ht : t ∈ Ioo e.lower e.upper) :
    projectedPoint L p ⟨i, Circle.exp t⟩ ∉ squarePorts L p K :=
  fun hp => e.notMem_portCutAngles ht
    ((e.arg_exp ht) ▸ arg_mem_portCutAngles L p K hK hdisj i hp rfl)

/-- Every refined open interval lies on the same actual regular source arcs
(F l.1189–1195, 1272–1275). -/
theorem isRegularArcPoint {t : ℝ} (ht : t ∈ Ioo e.lower e.upper) :
    IsRegularArcPoint L p ⟨i, Circle.exp t⟩ :=
  have harg : ∀ y : Parameter L, (⟨i, Circle.exp t⟩ : Parameter L) = y →
      t = Complex.arg y.2 := fun _ h => (e.arg_exp ht).symm.trans
        (congrArg (fun x : Parameter L => Complex.arg x.2) h)
  isRegularArcPoint_of_ne_crossing L p fun c =>
    ⟨fun h => e.notMem_cutAngles ht ((harg _ h).symm ▸
      (crossing_args_mem_cutAngles L p c).1),
     fun h => e.notMem_cutAngles ht ((harg _ h).symm ▸
      (crossing_args_mem_cutAngles L p c).2)⟩

/-- Distinct parameters in a refined open interval project to distinct
physical points (F l.1189–1195, 1272–1275). -/
theorem injOn_projected :
    InjOn (fun t : ℝ => projectedPoint L p ⟨i, Circle.exp t⟩) (Ioo e.lower e.upper) :=
  fun _ ht _ hu h => ((e.arg_exp hu).symm.trans
    ((congrArg (fun x : Parameter L => Complex.arg x.2)
      (e.isRegularArcPoint ht ⟨i, Circle.exp _⟩
        (congrArg Complex.equivRealProdCLM.symm h.symm))).trans (e.arg_exp ht))).symm

end PortCutInterval

/-- A new cut on this component which is not an original vertex is an
actual physical port on this same component (F l.1189–1195, 1272–1275). -/
theorem projected_mem_squarePorts_of_portCut {t : ℝ}
    (ht : t ∈ portCutAngles L p K hK hdisj i) (hn : t ∉ cutAngles L p) :
    projectedPoint L p ⟨i, Circle.exp t⟩ ∈ squarePorts L p K :=
  (((finite_squarePortSourcesOn L p K hK hdisj i).image
    (fun x : Parameter L => Complex.arg x.2)).mem_toFinset.mp
      ((Finset.mem_union.mp ht).resolve_left hn)).elim fun x hx =>
    (show x = ⟨i, Circle.exp t⟩ from Sigma.ext hx.1.1
      (heq_of_eq ((Circle.exp_arg x.2).symm.trans (congrArg Circle.exp hx.2)))) ▸ hx.1.2

namespace PortCutInterval

variable {L p K hK hdisj i} {e f : PortCutInterval L p K hK hdisj i}

/-- Every open refined parameter determines a unique refined interval
(F l.1189–1195, 1272–1275). -/
theorem eq_of_mem_Ioo {t : ℝ} (he : t ∈ Ioo e.lower e.upper)
    (hf : t ∈ Ioo f.lower f.upper) : e = f :=
  have hlo : e.lower = f.lower := le_antisymm
    (le_of_not_gt fun h => f.notMem_portCutAngles ⟨h, he.1.trans hf.2⟩ e.property.1)
    (le_of_not_gt fun h => e.notMem_portCutAngles ⟨h, hf.1.trans he.2⟩ f.property.1)
  have hhi : e.upper = f.upper := le_antisymm
    (le_of_not_gt fun h => e.notMem_portCutAngles ⟨he.1.trans hf.2, h⟩ f.property.2.1)
    (le_of_not_gt fun h => f.notMem_portCutAngles ⟨hf.1.trans he.2, h⟩ e.property.2.1)
  Subtype.ext (Prod.ext hlo hhi)

/-- A source cut has only one following refined interval
(F l.1189–1195, 1272–1275). -/
theorem eq_of_lower_eq (h : e.lower = f.lower) : e = f :=
  have hhi : e.upper = f.upper := le_antisymm
    (le_of_not_gt fun hlt => e.notMem_portCutAngles
      ⟨h.symm ▸ f.lower_lt_upper, hlt⟩ f.property.2.1)
    (le_of_not_gt fun hlt => f.notMem_portCutAngles
      ⟨h ▸ e.lower_lt_upper, hlt⟩ e.property.2.1)
  Subtype.ext (Prod.ext h hhi)

/-- A source cut has only one preceding refined interval
(F l.1189–1195, 1272–1275). -/
theorem eq_of_upper_eq (h : e.upper = f.upper) : e = f :=
  have hlo : e.lower = f.lower := le_antisymm
    (le_of_not_gt fun hlt => f.notMem_portCutAngles
      ⟨hlt, h ▸ e.lower_lt_upper⟩ e.property.1)
    (le_of_not_gt fun hlt => e.notMem_portCutAngles
      ⟨hlt, h.symm ▸ f.lower_lt_upper⟩ f.property.1)
  Subtype.ext (Prod.ext hlo h)

end PortCutInterval

end ExoticS4.Movie.SmoothSphericalCrossings
