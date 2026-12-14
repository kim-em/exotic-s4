/- Exact exterior coverage at physical ports (F l.1189–1195, 1272–1275). -/
module

public import ExoticS4.Lib.Movie.SmoothExteriorArcs
public import ExoticS4.Lib.Movie.SmoothSquarePortSides

/-!
# Closed exterior coverage and port incidence

The actual radial curves through the square ports prove that none is an
isolated point of the exterior. Compactness of the finite family of embedded
exterior intervals then gives coverage at every physical attachment.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.SmoothSphericalCrossings

open Set Function TauCeti Topology Filter SmoothLinkProjectionGenericity
open scoped ContDiff Manifold Topology

variable {L : FramedLink} {p : LinkPole L}
    {K : projectionVertices L p → Set (ℝ × ℝ)}
    {hK : ∀ v, IsVertexSquare L p v (K v)}
    {hdisj : Pairwise (fun v w => Disjoint (K v) (K w))}

include hK hdisj in
/-- Every physical port is approached by the actual link outside all closed
vertex squares simultaneously (F l.1189–1195, 1272–1275). -/
theorem squarePort_mem_closure_exterior {y : ℝ × ℝ} (hy : y ∈ squarePorts L p K) :
    y ∈ closure (range (projectedPoint L p) \ ⋃ v, K v) :=
  (mem_iUnion.mp hy).elim fun v hv =>
    let U := (⋃ w : {w : projectionVertices L p // w ≠ v}, K w.val)ᶜ
    have hU : IsOpen U := (isClosed_iUnion_of_finite
      fun w : {w : projectionVertices L p // w ≠ v} => (hK w.val).isClosed).isOpen_compl
    have hyU : y ∈ U := fun hm => (mem_iUnion.mp hm).elim fun w hw =>
      disjoint_left.mp (hdisj w.property) hw
        ((hK v).isClosed.closure_eq ▸ frontier_subset_closure hv.1)
    have hdensity := ((hK v).port_mem_closure L p hv).2
    closure_mono (show (range (projectedPoint L p) \ K v) ∩ U ⊆
        range (projectedPoint L p) \ ⋃ w, K w from fun _ hz =>
      ⟨hz.1.1, fun hm => (mem_iUnion.mp hm).elim fun w hw =>
        (eq_or_ne w v).elim (fun he => hz.1.2 (he ▸ hw))
          (fun h => hz.2 (mem_iUnion.mpr ⟨⟨w, h⟩, hw⟩))⟩)
      (hU.closure_inter ⟨hdensity, hyU⟩)

/-- The actual closed exterior, as a finite union of embedded intervals
(F l.1189–1195, 1272–1275). -/
def closedExterior : Set (ℝ × ℝ) :=
  ⋃ a : ExteriorArc (K := K) (hK := hK) (hdisj := hdisj), range a.projectedArc

/-- The finite closed exterior is closed in the actual plane
(F l.1189–1195, 1272–1275). -/
theorem isClosed_closedExterior : IsClosed (closedExterior (K := K) (hK := hK) (hdisj := hdisj)) :=
  isClosed_iUnion_of_finite fun a => a.isClosedEmbedding_projectedArc.isClosed_range

/-- The whole link outside all closed squares belongs to the constructed
closed exterior (F l.1189–1195, 1272–1275). -/
theorem exterior_subset_closedExterior :
    range (projectedPoint L p) \ ⋃ v, K v ⊆
      closedExterior (K := K) (hK := hK) (hdisj := hdisj) := by
  rw [← range_projected_openExterior (hK := hK) (hdisj := hdisj)]
  exact fun _ ⟨x, he⟩ => he ▸ mem_iUnion.mpr
    ⟨x.1, ⟨⟨x.2.val, x.2.property.1.le, x.2.property.2.le⟩, rfl⟩⟩

/-- No physical port is omitted by the constructed closed exterior
(F l.1189–1195, 1272–1275). -/
theorem squarePorts_subset_closedExterior : squarePorts L p K ⊆
    closedExterior (K := K) (hK := hK) (hdisj := hdisj) :=
  fun _ hy => closure_minimal exterior_subset_closedExterior isClosed_closedExterior
    (squarePort_mem_closure_exterior (hK := hK) (hdisj := hdisj) hy)

/-- The finite embedded closed exterior arcs cover exactly the actual link
outside the open vertex-square interiors, including every boundary port
(F l.1189–1195, 1272–1275). -/
theorem closedExterior_eq : closedExterior (K := K) (hK := hK) (hdisj := hdisj) =
    range (projectedPoint L p) \ ⋃ v, interior (K v) :=
  Subset.antisymm
    (fun _ hy => (mem_iUnion.mp hy).elim fun a ⟨t, he⟩ => he ▸
      ⟨mem_range_self _, fun hm => (mem_iUnion.mp hm).elim fun v hv =>
        a.closed_outside_interior v t t.property hv⟩)
    (fun y hy => Classical.byCases
      (fun hm : y ∈ ⋃ v, K v => (mem_iUnion.mp hm).elim fun v hv =>
        squarePorts_subset_closedExterior (mem_iUnion.mpr
          ⟨v, (mem_frontier_iff_notMem_interior hv).mpr
            (fun hi => hy.2 (mem_iUnion.mpr ⟨v, hi⟩)), hy.1⟩))
      (fun hm : y ∉ ⋃ v, K v => exterior_subset_closedExterior ⟨hy.1, hm⟩))

/-- Each physical port is an endpoint of a constructed exterior arc, rather
than an isolated point or an artificial cut on another component
(F l.1189–1195, 1272–1275). -/
theorem exists_exteriorArc_endpoint_at_port {y : ℝ × ℝ} (hy : y ∈ squarePorts L p K) :
    ∃ a : ExteriorArc (K := K) (hK := hK) (hdisj := hdisj),
      y = a.initialPort.val ∨ y = a.finalPort.val :=
  (mem_iUnion.mp (squarePorts_subset_closedExterior hy)).elim fun a ⟨t, he⟩ =>
    have hnot : t.val ∉ Ioo a.interval.lower a.interval.upper :=
      fun ht => (mem_iUnion.mp hy).elim fun v hv => a.outside v t ht
        (show a.projectedArc t ∈ K v from
          he.symm ▸ ((hK v).isClosed.closure_eq ▸ frontier_subset_closure hv.1))
    have hends : t.val = a.interval.lower ∨ t.val = a.interval.upper :=
      Classical.byCases (fun hlo : t.val = a.interval.lower => Or.inl hlo)
        (fun hlo : t.val ≠ a.interval.lower => Or.inr
          (le_antisymm t.property.2 (le_of_not_gt fun hhi =>
            hnot ⟨lt_of_le_of_ne t.property.1 hlo.symm, hhi⟩)))
    ⟨a, hends.imp
      (fun hlo => he.symm.trans (congrArg
        (fun r => projectedPoint L p ⟨a.component, Circle.exp r⟩) hlo))
      (fun hhi => he.symm.trans (congrArg
        (fun r => projectedPoint L p ⟨a.component, Circle.exp r⟩) hhi))⟩

namespace ExteriorArc

variable (a b : ExteriorArc (K := K) (hK := hK) (hdisj := hdisj))

/-- An incoming and an outgoing exterior arc cannot share a physical port.
Otherwise their source intervals give an exterior neighborhood, contradicting
the actual link trace on the inward side (F l.1189–1195, 1272–1275). -/
theorem finalPort_ne_initialPort : a.finalPort ≠ b.initialPort :=
  fun he =>
    have ha : a.interval.upper ∈ Icc a.interval.lower a.interval.upper :=
      right_mem_Icc.mpr a.interval.lower_lt_upper.le
    have hb : b.interval.lower ∈ Icc b.interval.lower b.interval.upper :=
      left_mem_Icc.mpr b.interval.lower_lt_upper.le
    have hs : (⟨b.component, Circle.exp b.interval.lower⟩ : Parameter L) =
        ⟨a.component, Circle.exp a.interval.upper⟩ :=
      (isRegularArcPoint_of_projected_notMem_vertices L p (a.notMem_vertices ha)) _
        (congrArg Complex.equivRealProdCLM.symm (congrArg Subtype.val he).symm)
    have hcomp : a.component = b.component := (congrArg Sigma.fst hs).symm
    have hangle : a.interval.upper = b.interval.lower :=
      ((b.arg_exp hb).symm.trans
        ((congrArg (fun x : Parameter L => Complex.arg x.2) hs).trans (a.arg_exp ha))).symm
    let U := componentParameter a.component '' Ioo a.interval.lower b.interval.upper
    have hU : IsOpen U := isOpenMap_componentParameter a.component _ isOpen_Ioo
    have hxU : (⟨a.component, Circle.exp a.interval.upper⟩ : Parameter L) ∈ U :=
      ⟨a.interval.upper, ⟨a.interval.lower_lt_upper,
        hangle.trans_lt b.interval.lower_lt_upper⟩, rfl⟩
    (exists_regular_ball_preimage_subset L p
      (isRegularArcPoint_of_projected_notMem_vertices L p (a.notMem_vertices ha)) hU hxU).elim
      fun r hr =>
        (mem_iUnion.mp a.upper_mem_squarePorts).elim fun v hv =>
          have havoid : ∀ x ∈ U, projectedPoint L p x ∉ interior (K v) :=
            fun _ ⟨t, ht, htx⟩ => htx ▸ Classical.byCases
              (fun hle : t ≤ a.interval.upper => a.closed_outside_interior v t ⟨ht.1.le, hle⟩)
              (fun hle : ¬t ≤ a.interval.upper =>
                have htb : t ∈ Icc b.interval.lower b.interval.upper :=
                  ⟨hangle ▸ (not_le.mp hle).le, ht.2.le⟩
                by simpa only [hcomp, componentParameter] using b.closed_outside_interior v t htb)
          (Metric.mem_closure_iff.mp ((hK v).port_mem_closure L p hv).1 r hr.1).elim
            fun z hz => hz.1.1.elim fun x hx =>
              havoid x (hr.2 (Metric.mem_ball.mpr
                ((dist_comm _ _).trans_lt (hx.symm ▸ hz.2))))
                (hx.symm ▸ hz.1.2)

/-- The original component and initial parameter determine an exterior arc
(F l.1189–1195, 1272–1275). -/
theorem eq_of_component_lower (hc : a.component = b.component)
    (ht : a.interval.lower = b.interval.lower) : a = b := by
  rcases a with ⟨⟨i, e⟩, ha⟩
  rcases b with ⟨⟨j, f⟩, hb⟩
  cases hc
  exact Subtype.ext (Sigma.ext rfl (heq_of_eq (PortCutInterval.eq_of_lower_eq ht)))

/-- The original component and final parameter likewise determine an
exterior arc (F l.1189–1195, 1272–1275). -/
theorem eq_of_component_upper (hc : a.component = b.component)
    (ht : a.interval.upper = b.interval.upper) : a = b := by
  rcases a with ⟨⟨i, e⟩, ha⟩
  rcases b with ⟨⟨j, f⟩, hb⟩
  cases hc
  exact Subtype.ext (Sigma.ext rfl (heq_of_eq (PortCutInterval.eq_of_upper_eq ht)))

/-- Every initial physical port has at most one outgoing exterior arc
(F l.1189–1195, 1272–1275). -/
theorem eq_of_initialPort_eq (he : a.initialPort = b.initialPort) : a = b :=
  have ha : a.interval.lower ∈ Icc a.interval.lower a.interval.upper :=
    left_mem_Icc.mpr a.interval.lower_lt_upper.le
  have hb : b.interval.lower ∈ Icc b.interval.lower b.interval.upper :=
    left_mem_Icc.mpr b.interval.lower_lt_upper.le
  have hs : (⟨b.component, Circle.exp b.interval.lower⟩ : Parameter L) =
      ⟨a.component, Circle.exp a.interval.lower⟩ :=
    (isRegularArcPoint_of_projected_notMem_vertices L p (a.notMem_vertices ha)) _
      (congrArg Complex.equivRealProdCLM.symm (congrArg Subtype.val he).symm)
  a.eq_of_component_lower b ((congrArg Sigma.fst hs).symm)
    (((b.arg_exp hb).symm.trans
      ((congrArg (fun x : Parameter L => Complex.arg x.2) hs).trans (a.arg_exp ha))).symm)

/-- Every final physical port has at most one incoming exterior arc
(F l.1189–1195, 1272–1275). -/
theorem eq_of_finalPort_eq (he : a.finalPort = b.finalPort) : a = b :=
  have ha : a.interval.upper ∈ Icc a.interval.lower a.interval.upper :=
    right_mem_Icc.mpr a.interval.lower_lt_upper.le
  have hb : b.interval.upper ∈ Icc b.interval.lower b.interval.upper :=
    right_mem_Icc.mpr b.interval.lower_lt_upper.le
  have hs : (⟨b.component, Circle.exp b.interval.upper⟩ : Parameter L) =
      ⟨a.component, Circle.exp a.interval.upper⟩ :=
    (isRegularArcPoint_of_projected_notMem_vertices L p (a.notMem_vertices ha)) _
      (congrArg Complex.equivRealProdCLM.symm (congrArg Subtype.val he).symm)
  a.eq_of_component_upper b ((congrArg Sigma.fst hs).symm)
    (((b.arg_exp hb).symm.trans
      ((congrArg (fun x : Parameter L => Complex.arg x.2) hs).trans (a.arg_exp ha))).symm)

end ExteriorArc

/-- The actual port attached to each exterior arc end; false is initial
and true is final in the original positive component order
(F l.1189–1195, 1272–1275). -/
def exteriorPort (x : ExteriorArc (K := K) (hK := hK) (hdisj := hdisj) × Bool) :
    squarePorts L p K :=
  match x.2 with
  | false => x.1.initialPort
  | true => x.1.finalPort

/-- Each physical port is attached to at most one exterior arc end
(F l.1189–1195, 1272–1275). -/
theorem injective_exteriorPort :
    Injective (exteriorPort (K := K) (hK := hK) (hdisj := hdisj)) := by
  rintro ⟨a, s⟩ ⟨b, t⟩ h
  cases s
  all_goals cases t
  · exact Prod.ext (a.eq_of_initialPort_eq b h) rfl
  · exact (b.finalPort_ne_initialPort a h.symm).elim
  · exact (a.finalPort_ne_initialPort b h).elim
  · exact Prod.ext (a.eq_of_finalPort_eq b h) rfl

/-- Every physical port is used by an exterior arc end
(F l.1189–1195, 1272–1275). -/
theorem surjective_exteriorPort :
    Surjective (exteriorPort (K := K) (hK := hK) (hdisj := hdisj)) :=
  fun y => (exists_exteriorArc_endpoint_at_port (hK := hK) (hdisj := hdisj) y.property).elim
    fun a ha => ha.elim
      (fun he => ⟨(a, false), Subtype.ext he.symm⟩)
      (fun he => ⟨(a, true), Subtype.ext he.symm⟩)

/-- The physical boundary ports are exactly the two ends of the finite
family of exterior arcs, with their original positive orientation
(F l.1189–1195, 1272–1275). -/
def exteriorPortEquiv :
    (ExteriorArc (K := K) (hK := hK) (hdisj := hdisj) × Bool) ≃ squarePorts L p K :=
  Equiv.ofBijective exteriorPort ⟨injective_exteriorPort, surjective_exteriorPort⟩

namespace ExteriorArc

variable (a : ExteriorArc (K := K) (hK := hK) (hdisj := hdisj))

/-- Every closed parameter is an initial end, a final end, or an interior
parameter (F l.1189–1195, 1272–1275). -/
theorem parameter_cases (t : Icc a.interval.lower a.interval.upper) :
    t.val = a.interval.lower ∨ t.val = a.interval.upper ∨
      t.val ∈ Ioo a.interval.lower a.interval.upper :=
  Classical.byCases (fun h : t.val = a.interval.lower => Or.inl h)
    (fun hl : t.val ≠ a.interval.lower => Or.inr (Classical.byCases
      (fun h : t.val = a.interval.upper => Or.inl h)
      (fun hu : t.val ≠ a.interval.upper => Or.inr
        ⟨lt_of_le_of_ne t.property.1 hl.symm, lt_of_le_of_ne t.property.2 hu⟩)))

/-- A closed exterior point lying on a physical port is one of the two
actual end attachments (F l.1189–1195, 1272–1275). -/
theorem exists_endpoint_of_mem_ports (t : Icc a.interval.lower a.interval.upper)
    (hp : a.projectedArc t ∈ squarePorts L p K) :
    ∃ s : Bool, (exteriorPort (a, s)).val = a.projectedArc t :=
  (a.parameter_cases t).elim
    (fun hl => ⟨false, (congrArg
      (fun r => projectedPoint L p ⟨a.component, Circle.exp r⟩) hl).symm⟩)
    (fun h => h.elim
      (fun hu => ⟨true, (congrArg
        (fun r => projectedPoint L p ⟨a.component, Circle.exp r⟩) hu).symm⟩)
      (fun ht => (a.interval.notMem_squarePorts ht hp).elim))

/-- A closed exterior point away from every physical port is an interior
parameter (F l.1189–1195, 1272–1275). -/
theorem mem_open_of_notMem_ports (t : Icc a.interval.lower a.interval.upper)
    (hp : a.projectedArc t ∉ squarePorts L p K) :
    t.val ∈ Ioo a.interval.lower a.interval.upper :=
  (a.parameter_cases t).elim
    (fun hl => (hp (by simpa only [projectedArc, hl] using a.lower_mem_squarePorts)).elim)
    (fun h => h.elim
      (fun hu => (hp (by simpa only [projectedArc, hu] using a.upper_mem_squarePorts)).elim) id)

/-- Two closed exterior arcs meeting in the physical plane are the same
arc; the port bijection handles their endpoint case
(F l.1189–1195, 1272–1275). -/
theorem eq_of_projectedArc_eq
    (b : ExteriorArc (K := K) (hK := hK) (hdisj := hdisj))
    (t : Icc a.interval.lower a.interval.upper) (u : Icc b.interval.lower b.interval.upper)
    (h : a.projectedArc t = b.projectedArc u) : a = b :=
  Classical.byCases
    (fun hp : a.projectedArc t ∈ squarePorts L p K =>
      (a.exists_endpoint_of_mem_ports t hp).elim fun _ hs =>
        (b.exists_endpoint_of_mem_ports u (h ▸ hp)).elim fun _ hr =>
          congrArg Prod.fst (injective_exteriorPort (Subtype.ext (hs.trans (h.trans hr.symm)))))
    (fun hp : a.projectedArc t ∉ squarePorts L p K =>
      have ht := a.mem_open_of_notMem_ports t hp
      have hu := b.mem_open_of_notMem_ports u (h ▸ hp)
      congrArg Sigma.fst (show
        (⟨a, ⟨t.val, ht⟩⟩ : OpenExteriorParameter (K := K) (hK := hK) (hdisj := hdisj)) =
          ⟨b, ⟨u.val, hu⟩⟩ from injective_projected_openExterior h))

end ExteriorArc

/-- The actual closed exterior arcs are pairwise disjoint, including all
square-boundary attachments (F l.1189–1195, 1272–1275). -/
theorem pairwise_disjoint_projectedExterior :
    Pairwise (fun a b : ExteriorArc (K := K) (hK := hK) (hdisj := hdisj) =>
      Disjoint (range a.projectedArc) (range b.projectedArc)) :=
  fun a b hab => disjoint_left.mpr fun _ ⟨t, ht⟩ ⟨u, hu⟩ =>
    hab (a.eq_of_projectedArc_eq b t u (ht.trans hu.symm))

/-- The actual projected link admits disjoint vertex squares and a finite
embedded exterior with exact coverage and one exterior end at every physical
port. All data are constructed from the original link and pole
(F l.1189–1195, 1272–1275). -/
theorem exists_vertex_squares_with_exterior (L : FramedLink) (p : LinkPole L) :
    ∃ (K : projectionVertices L p → Set (ℝ × ℝ))
      (hK : ∀ v, IsVertexSquare L p v (K v))
      (hdisj : Pairwise (fun v w => Disjoint (K v) (K w))),
      closedExterior (K := K) (hK := hK) (hdisj := hdisj) =
        range (projectedPoint L p) \ ⋃ v, interior (K v) ∧
      Pairwise (fun a b : ExteriorArc (K := K) (hK := hK) (hdisj := hdisj) =>
        Disjoint (range a.projectedArc) (range b.projectedArc)) ∧
      Bijective (exteriorPort (K := K) (hK := hK) (hdisj := hdisj)) :=
  (exists_disjoint_vertex_squares L p).elim fun K hK =>
    ⟨K, hK.1, hK.2, closedExterior_eq, pairwise_disjoint_projectedExterior,
      injective_exteriorPort, surjective_exteriorPort⟩

end ExoticS4.Movie.SmoothSphericalCrossings
