/- Exterior arcs between physical square ports (F l.1189–1195, 1272–1275). -/
module

public import ExoticS4.Lib.Movie.SmoothVertexTrimming

/-!
# Exterior arcs of the actual projected link

Consecutive physical port parameters subdivide the original component circles.
Connectedness separates intervals inside the vertex squares from intervals in
their exterior. All parametrizations use the original positive source angles.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.SmoothSphericalCrossings

open Set Function TauCeti Topology
open scoped ContDiff Manifold Topology

variable {L : FramedLink} {p : LinkPole L}
    {K : projectionVertices L p → Set (ℝ × ℝ)}
    {hK : ∀ v, IsVertexSquare L p v (K v)}
    {hdisj : Pairwise (fun v w => Disjoint (K v) (K w))}

namespace PortCutInterval

variable {i : Fin (SphericalLinkCircles.count L)}
    (e : PortCutInterval L p K hK hdisj i)

/-- An open refined interval lies entirely inside a given vertex square
or entirely outside that closed square (F l.1189–1195, 1272–1275). -/
theorem inside_or_outside
    (v : projectionVertices L p) :
    (∀ t ∈ Ioo e.lower e.upper, projectedPoint L p ⟨i, Circle.exp t⟩ ∈ interior (K v)) ∨
    (∀ t ∈ Ioo e.lower e.upper, projectedPoint L p ⟨i, Circle.exp t⟩ ∉ K v) :=
  let f := fun t : ℝ => projectedPoint L p ⟨i, Circle.exp t⟩
  have hf : Continuous f := ((contMDiff_projectedPoint L p i).continuous.comp
    (contMDiff_circleExp (m := ∞)).continuous)
  have hfront : ∀ t ∈ Ioo e.lower e.upper, f t ∉ frontier (K v) :=
    fun _ ht h => e.notMem_squarePorts ht (mem_iUnion.mpr ⟨v, h, mem_range_self _⟩)
  have hcover : f '' Ioo e.lower e.upper ⊆ interior (K v) ∪ (K v)ᶜ :=
    fun _ ⟨t, ht, he⟩ => he ▸ (Classical.byCases
      (fun h : f t ∈ K v => Or.inl ((mem_interior_iff_notMem_frontier h).mpr (hfront t ht)))
      (fun h : f t ∉ K v => Or.inr h))
  ((isPreconnected_Ioo.image f hf.continuousOn).subset_or_subset
    isOpen_interior (hK v).isClosed.isOpen_compl
    (disjoint_compl_right.mono_left interior_subset) hcover).imp
      (fun h t ht => h ⟨t, ht, rfl⟩) (fun h t ht => h ⟨t, ht, rfl⟩)

end PortCutInterval

/-- A refined interval on its original component, selected by a point
outside every closed vertex square (F l.1189–1195, 1272–1275). -/
def ExteriorArc := {a : Σ i : Fin (SphericalLinkCircles.count L),
    PortCutInterval L p K hK hdisj i //
  ∃ t ∈ Ioo a.2.lower a.2.upper,
    ∀ v, projectedPoint L p ⟨a.1, Circle.exp t⟩ ∉ K v}

/-- There are finitely many exterior arcs (F l.1189–1195). -/
instance : Finite (ExteriorArc (K := K) (hK := hK) (hdisj := hdisj)) :=
  Finite.of_injective Subtype.val Subtype.val_injective

namespace ExteriorArc

variable (a : ExteriorArc (K := K) (hK := hK) (hdisj := hdisj))

/-- Original component of the exterior arc (F l.1189–1195). -/
def component : Fin (SphericalLinkCircles.count L) := a.val.1

/-- Its interval in the actual positive angular parametrization
(F l.1189–1195, 1272–1275). -/
def interval : PortCutInterval L p K hK hdisj a.component := a.val.2

/-- The whole open exterior arc avoids every closed vertex square
(F l.1189–1195, 1272–1275). -/
theorem outside (v : projectionVertices L p) :
    ∀ t ∈ Ioo a.interval.lower a.interval.upper,
      projectedPoint L p ⟨a.component, Circle.exp t⟩ ∉ K v :=
  (a.interval.inside_or_outside v).resolve_left
    (fun h => a.property.elim fun t ht => ht.2 v (interior_subset (h t ht.1)))

/-- Both endpoint limits lie outside every square interior, so the closed
exterior arc retains its physical attachments (F l.1189–1195, 1272–1275). -/
theorem closed_outside_interior (v : projectionVertices L p) :
    ∀ t ∈ Icc a.interval.lower a.interval.upper,
      projectedPoint L p ⟨a.component, Circle.exp t⟩ ∉ interior (K v) := by
  simpa only [closure_Ioo a.interval.lower_lt_upper.ne, subset_def, mem_preimage,
    mem_compl_iff] using
    (closure_minimal
      (show Ioo a.interval.lower a.interval.upper ⊆
        (fun t : ℝ => projectedPoint L p ⟨a.component, Circle.exp t⟩) ⁻¹' (interior (K v))ᶜ
        from fun _ ht h => a.outside v _ ht (interior_subset h))
      (isClosed_compl_iff.mpr isOpen_interior |>.preimage
        ((contMDiff_projectedPoint L p a.component).continuous.comp
          (contMDiff_circleExp (m := ∞)).continuous)))

/-- No closed exterior arc contains an original projected vertex, even at
its endpoints (F l.1189–1195, 1272–1275). -/
theorem notMem_vertices {t : ℝ} (ht : t ∈ Icc a.interval.lower a.interval.upper) :
    projectedPoint L p ⟨a.component, Circle.exp t⟩ ∉ projectionVertices L p :=
  fun hv => a.closed_outside_interior ⟨_, hv⟩ t ht (hK ⟨_, hv⟩).mem_interior

/-- All closed exterior parameters avoid the original source cuts
(F l.1189–1195, 1272–1275). -/
theorem notMem_cutAngles {t : ℝ} (ht : t ∈ Icc a.interval.lower a.interval.upper) :
    t ∉ cutAngles L p :=
  fun hc => a.notMem_vertices ht ⟨cutVertex L p a.component ⟨t, hc⟩, rfl⟩

/-- Positive angular coordinates remain exact at both exterior attachments
(F l.1189–1195, 1272–1275). -/
theorem arg_exp {t : ℝ} (ht : t ∈ Icc a.interval.lower a.interval.upper) :
    Complex.arg (Circle.exp t) = t :=
  Circle.arg_exp
    (lt_of_le_of_ne (a.interval.Icc_subset ht).1
      (fun h => a.notMem_cutAngles ht (h ▸ (distinguished_mem_cutAngles L p).1)))
    (a.interval.Icc_subset ht).2

/-- The initial exterior endpoint is an actual square port on this component
(F l.1189–1195, 1272–1275). -/
theorem lower_mem_squarePorts :
    projectedPoint L p ⟨a.component, Circle.exp a.interval.lower⟩ ∈ squarePorts L p K :=
  projected_mem_squarePorts_of_portCut L p K hK hdisj a.component a.interval.property.1
    (a.notMem_cutAngles (left_mem_Icc.mpr a.interval.lower_lt_upper.le))

/-- The final exterior endpoint is likewise a physical square port
(F l.1189–1195, 1272–1275). -/
theorem upper_mem_squarePorts :
    projectedPoint L p ⟨a.component, Circle.exp a.interval.upper⟩ ∈ squarePorts L p K :=
  projected_mem_squarePorts_of_portCut L p K hK hdisj a.component a.interval.property.2.1
    (a.notMem_cutAngles (right_mem_Icc.mpr a.interval.lower_lt_upper.le))

/-- The closed physical planar exterior arc, retaining both attachments
(F l.1189–1195, 1272–1275). -/
def projectedArc (t : Icc a.interval.lower a.interval.upper) : ℝ × ℝ :=
  projectedPoint L p ⟨a.component, Circle.exp t⟩

/-- The entire exterior arc is embedded in the physical plane, including
both square-boundary attachments (F l.1189–1195, 1272–1275). -/
theorem isClosedEmbedding_projectedArc : IsClosedEmbedding a.projectedArc :=
  (((contMDiff_projectedPoint L p a.component).continuous.comp
    (contMDiff_circleExp (m := ∞)).continuous).comp continuous_subtypeVal).isClosedEmbedding
      (fun t u h => Subtype.ext (((a.arg_exp u.property).symm.trans
        ((congrArg (fun x : Parameter L => Complex.arg x.2)
          ((isRegularArcPoint_of_projected_notMem_vertices L p
            (a.notMem_vertices t.property)) ⟨a.component, Circle.exp u⟩
              (congrArg Complex.equivRealProdCLM.symm h.symm))).trans
                (a.arg_exp t.property))).symm))

/-- Initial physical port with its actual geometric position
(F l.1189–1195, 1272–1275). -/
def initialPort : squarePorts L p K := ⟨_, a.lower_mem_squarePorts⟩

/-- Final physical port with its actual geometric position
(F l.1189–1195, 1272–1275). -/
def finalPort : squarePorts L p K := ⟨_, a.upper_mem_squarePorts⟩

/-- The two attachments of an exterior arc are distinct physical ports
(F l.1189–1195, 1272–1275). -/
theorem initialPort_ne_finalPort : a.initialPort ≠ a.finalPort :=
  fun h =>
    have he : a.projectedArc ⟨a.interval.lower, left_mem_Icc.mpr a.interval.lower_lt_upper.le⟩ =
        a.projectedArc ⟨a.interval.upper, right_mem_Icc.mpr a.interval.lower_lt_upper.le⟩ :=
      congrArg Subtype.val h
    have ht := a.isClosedEmbedding_projectedArc.injective he
    a.interval.lower_lt_upper.ne (congrArg Subtype.val ht)

end ExteriorArc

include hK hdisj in
/-- Every physical port belongs to exactly one vertex-square boundary
(F l.1189–1195, 1272–1275). -/
theorem exists_unique_square_at_port {y : ℝ × ℝ}
    (hy : y ∈ squarePorts L p K) : ∃! v, y ∈ frontier (K v) :=
  (mem_iUnion.mp hy).elim fun v hv => ⟨v, hv.1, fun w hw =>
    Classical.byContradiction fun h => disjoint_left.mp (hdisj h)
      ((hK w).isClosed.closure_eq ▸ frontier_subset_closure hw)
      ((hK v).isClosed.closure_eq ▸ frontier_subset_closure hv.1)⟩

/-- A physical point outside all closed squares is neither an original
vertex nor a port cut on its component (F l.1189–1195, 1272–1275). -/
theorem arg_notMem_portCutAngles_of_outside (x : Parameter L)
    (hx : ∀ v, projectedPoint L p x ∉ K v) :
    Complex.arg x.2 ∉ portCutAngles L p K hK hdisj x.1 :=
  have hn : Complex.arg x.2 ∉ cutAngles L p :=
    fun hc => hx ⟨_, ⟨⟨x, hc⟩, rfl⟩⟩
      (interior_subset (hK ⟨_, ⟨⟨x, hc⟩, rfl⟩⟩).mem_interior)
  fun hc =>
    have hp : projectedPoint L p x ∈ squarePorts L p K :=
      (show (⟨x.1, Circle.exp (Complex.arg x.2)⟩ : Parameter L) = x from
        Sigma.ext rfl (heq_of_eq (Circle.exp_arg x.2))) ▸
          projected_mem_squarePorts_of_portCut L p K hK hdisj x.1 hc hn
    (mem_iUnion.mp hp).elim fun v hv => hx v
      ((hK v).isClosed.closure_eq ▸ frontier_subset_closure hv.1)

/-- Every point outside all closed squares lies in an actual exterior open
interval on its original component (F l.1189–1195, 1272–1275). -/
theorem exists_exteriorArc_at (x : Parameter L)
    (hx : ∀ v, projectedPoint L p x ∉ K v) :
    ∃ a : ExteriorArc (K := K) (hK := hK) (hdisj := hdisj),
      a.component = x.1 ∧ Complex.arg x.2 ∈ Ioo a.interval.lower a.interval.upper :=
  (exists_portCutInterval_of_notMem L p K hK hdisj x.1
    ⟨(Complex.neg_pi_lt_arg x.2).le, Complex.arg_le_pi x.2⟩
    (arg_notMem_portCutAngles_of_outside x hx)).elim fun e he =>
      ⟨⟨⟨x.1, e⟩, Complex.arg x.2, he,
        (show (⟨x.1, Circle.exp (Complex.arg x.2)⟩ : Parameter L) = x from
          Sigma.ext rfl (heq_of_eq (Circle.exp_arg x.2))).symm ▸ hx⟩, rfl, he⟩

/-- All open exterior parameters with their actual component and interval
(F l.1189–1195, 1272–1275). -/
def OpenExteriorParameter := Σ a : ExteriorArc (K := K) (hK := hK) (hdisj := hdisj),
  Ioo a.interval.lower a.interval.upper

/-- The source parametrization of the physical exterior
(F l.1189–1195, 1272–1275). -/
def openExteriorSource (x : OpenExteriorParameter (K := K) (hK := hK) (hdisj := hdisj)) :
    Parameter L := ⟨x.1.component, Circle.exp x.2⟩

/-- The open exterior arcs cover exactly the actual projection outside all
closed vertex squares (F l.1189–1195, 1272–1275). -/
theorem range_projected_openExterior :
    range (projectedPoint L p ∘ openExteriorSource (K := K) (hK := hK) (hdisj := hdisj)) =
      range (projectedPoint L p) \ ⋃ v, K v := by
  ext y
  constructor
  · exact fun ⟨⟨a, t⟩, he⟩ => he ▸ ⟨mem_range_self _,
      fun hm => (mem_iUnion.mp hm).elim fun v hv => a.outside v t t.property hv⟩
  · rintro ⟨⟨x, rfl⟩, hx⟩
    exact (exists_exteriorArc_at x (fun v hv => hx (mem_iUnion.mpr ⟨v, hv⟩))).elim
      fun a ha => ⟨⟨a, ⟨Complex.arg x.2, ha.2⟩⟩,
        congrArg (projectedPoint L p) (Sigma.ext ha.1 (heq_of_eq (Circle.exp_arg x.2)))⟩

/-- Distinct open exterior parameters project to distinct physical points,
including on different original components (F l.1189–1195, 1272–1275). -/
theorem injective_projected_openExterior :
    Injective (projectedPoint L p ∘ openExteriorSource (K := K) (hK := hK) (hdisj := hdisj)) := by
  rintro ⟨⟨⟨i, e⟩, ha⟩, ⟨t, ht⟩⟩ ⟨⟨⟨j, f⟩, hb⟩, ⟨u, hu⟩⟩ h
  have hs := e.isRegularArcPoint ht ⟨j, Circle.exp u⟩
    (congrArg Complex.equivRealProdCLM.symm h.symm)
  have hu_t : u = t := (f.arg_exp hu).symm.trans
    ((congrArg (fun x : Parameter L => Complex.arg x.2) hs).trans (e.arg_exp ht))
  cases congrArg Sigma.fst hs
  cases hu_t
  cases PortCutInterval.eq_of_mem_Ioo ht hu
  rfl

end ExoticS4.Movie.SmoothSphericalCrossings
