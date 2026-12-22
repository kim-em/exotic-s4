/- The finite graph of the actual link projection (F l.1189–1195, 1272–1275). -/
module

public import ExoticS4.Lib.Movie.SmoothLinkCuts

/-!
# Vertices and edges of the actual projected link

Vertices are images of the constructed cuts on the original component circles.
The open edges are the actual regular projected arcs, not abstract permutation
gluings. The only multiple source points over a vertex are the two sheets of
its physical crossing. This finite graph still needs compatible planar disk
cuts and cyclic checkerboard orders to give a `Gl2.Tangle.Diagram` expression.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.SmoothSphericalCrossings

open Set Function TauCeti Topology
open scoped ContDiff Manifold Topology

variable (L : FramedLink) (p : LinkPole L)

/-- The actual cut points on the original positive component circles,
with the two lifts at `-π` and `π` identified (F l.1189–1195, 1272–1275). -/
def SourceVertex := {x : Parameter L // Complex.arg x.2 ∈ cutAngles L p}

/-- There are finitely many actual source vertices, including on
components without crossings (F l.1189–1195). -/
instance : Finite (SourceVertex L p) :=
  Finite.of_injective (fun x : SourceVertex L p =>
    ((x.val.1, ⟨Complex.arg x.val.2, x.property⟩) :
      Fin (SphericalLinkCircles.count L) × ↥(cutAngles L p))) (by
    intro x y h
    exact Subtype.ext (Sigma.ext (congrArg Prod.fst h)
      (heq_of_eq (Circle.injective_arg (congrArg (fun q => q.2.val) h)))))

/-- All actual projected cut vertices, retaining possible crossing sheets
in their source (F l.1189–1195, 1272–1275). -/
def projectionVertices : Set (ℝ × ℝ) :=
  range (fun x : SourceVertex L p => projectedPoint L p x.val)

/-- The actual projected graph has only finitely many vertices
(F l.1189–1195). -/
theorem finite_projectionVertices : (projectionVertices L p).Finite :=
  finite_range _

/-- The projected vertex type is finite, while the two source sheets of a
crossing remain distinguished (F l.1189–1195, 1272–1275). -/
instance : Finite ↥(projectionVertices L p) :=
  (finite_projectionVertices L p).to_subtype

/-- Choose an actual source vertex over each projected vertex to select
its already proved regular-arc or crossing coordinates (F l.1189–1195). -/
def vertexRepresentative (v : projectionVertices L p) : SourceVertex L p :=
  v.property.choose

/-- The chosen source point projects to exactly the specified geometric
vertex (F l.1189–1195). -/
theorem projected_vertexRepresentative (v : projectionVertices L p) :
    projectedPoint L p (vertexRepresentative L p v).val = v.val :=
  v.property.choose_spec

/-- Every physical crossing sheet is one of the actual source vertices
(F l.1189–1195, 1272–1275). -/
def overVertex (c : Crossing L p) : SourceVertex L p :=
  ⟨overSheet c, (crossing_args_mem_cutAngles L p c).1⟩

/-- The under sheet is retained separately at the same projected vertex
(F l.1189–1195, 1272–1275). -/
def underVertex (c : Crossing L p) : SourceVertex L p :=
  ⟨underSheet c, (crossing_args_mem_cutAngles L p c).2⟩

/-- An open arc cannot meet any projected vertex, including a cut point
on a different component (F l.1189–1195, 1272–1275). -/
theorem openArc_notMem_projectionVertices (x : OpenArcParameter L p) :
    projectedPoint L p (openArcSource L p x) ∉ projectionVertices L p := by
  rintro ⟨v, hv⟩
  have he := CutInterval.isRegularArcPoint x.1 x.2.2.property v.val
    (congrArg Complex.equivRealProdCLM.symm hv)
  exact x.2.1.notMem_cutAngles x.2.2.property
    ((CutInterval.arg_exp x.2.2.property) ▸
      ((congrArg (fun z : Parameter L => Complex.arg z.2) he) ▸ v.property))

/-- The open edges cover exactly the complement of the finite projected
vertices in the actual link projection (F l.1189–1195, 1272–1275). -/
theorem range_projected_openArcs :
    range (projectedPoint L p ∘ openArcSource L p) =
      range (projectedPoint L p) \ projectionVertices L p := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨mem_range_self _, openArc_notMem_projectionVertices L p x⟩
  · rintro ⟨⟨x, rfl⟩, hv⟩
    rcases source_coverage L p x with hc | ⟨e, he⟩
    · exact (hv ⟨⟨x, hc⟩, rfl⟩).elim
    · exact ⟨⟨x.1, e, ⟨Complex.arg x.2, he⟩⟩,
        congrArg (projectedPoint L p) (Sigma.ext rfl (heq_of_eq (Circle.exp_arg x.2)))⟩

/-- The argument cut identifies precisely the two ends of a full period
before the source vertices are formed (F l.1189–1195). -/
theorem exp_neg_pi_eq_exp_pi : Circle.exp (-Real.pi) = Circle.exp Real.pi := by
  exact Circle.exp_eq_exp.mpr ⟨-1, by push_cast; ring⟩

/-- Every selected cut determines an actual source vertex, including the
lift `-π` of the argument cut (F l.1189–1195, 1272–1275). -/
theorem arg_exp_mem_cutAngles {t : ℝ} (ht : t ∈ cutAngles L p) :
    Complex.arg (Circle.exp t) ∈ cutAngles L p := by
  by_cases hb : -Real.pi < t
  · exact (Circle.arg_exp hb (cutAngles_subset L p ht).2).symm ▸ ht
  · have ht0 : t = -Real.pi := le_antisymm (not_lt.mp hb) (cutAngles_subset L p ht).1
    simpa only [ht0, exp_neg_pi_eq_exp_pi,
      Circle.arg_exp (show -Real.pi < Real.pi by linarith [Real.pi_pos]) le_rfl] using
        (distinguished_mem_cutAngles L p).2.2

/-- An endpoint at a selected angular cut on its original component
(F l.1189–1195, 1272–1275). -/
def cutVertex (i : Fin (SphericalLinkCircles.count L))
    (t : ↥(cutAngles L p)) : SourceVertex L p :=
  ⟨⟨i, Circle.exp t⟩, arg_exp_mem_cutAngles L p t.property⟩

/-- The initial endpoint of an oriented arc, with the original component
label retained (F l.1189–1195, 1272–1275). -/
def initialVertex (i : Fin (SphericalLinkCircles.count L)) (e : CutInterval L p) :
    SourceVertex L p := cutVertex L p i ⟨e.lower, e.property.1⟩

/-- The final endpoint of the same positively oriented arc
(F l.1189–1195, 1272–1275). -/
def finalVertex (i : Fin (SphericalLinkCircles.count L)) (e : CutInterval L p) :
    SourceVertex L p := cutVertex L p i ⟨e.upper, e.property.2.1⟩

/-- The two source endpoints of each arc are distinct. Crossingless
components therefore retain edges rather than becoming empty diagrams
(F l.1189–1195, 1272–1275). -/
theorem initialVertex_ne_finalVertex (i : Fin (SphericalLinkCircles.count L))
    (e : CutInterval L p) : initialVertex L p i e ≠ finalVertex L p i e := by
  intro h
  have he := e.exp_injOn (left_mem_Icc.mpr e.lower_lt_upper.le)
    (right_mem_Icc.mpr e.lower_lt_upper.le)
      (congrArg (fun v : SourceVertex L p => v.val.2) h)
  exact e.lower_lt_upper.ne he

/-- Every source vertex has exactly one incoming arc in its original
positive component order, including the argument cut
(F l.1189–1195, 1272–1275). -/
theorem exists_unique_incoming (v : SourceVertex L p) :
    ∃! e : CutInterval L p, finalVertex L p v.val.1 e = v := by
  obtain ⟨e, he⟩ := exists_cutInterval_end L p v.property (Complex.neg_pi_lt_arg v.val.2)
  refine ⟨e, ?_, ?_⟩
  · exact Subtype.ext (Sigma.ext rfl (heq_of_eq
      ((congrArg Circle.exp he).trans (Circle.exp_arg v.val.2))))
  · intro f hf
    have hfarg : Complex.arg (Circle.exp f.upper) = Complex.arg v.val.2 :=
      congrArg (fun x : SourceVertex L p => Complex.arg x.val.2) hf
    exact CutInterval.eq_of_upper_eq
      (((Circle.arg_exp ((cutAngles_subset L p f.property.1).1.trans_lt f.lower_lt_upper)
        (cutAngles_subset L p f.property.2.1).2).symm.trans hfarg).trans he.symm)

/-- Every source vertex has an outgoing arc. At the argument cut it starts
at `-π`, while the incoming arc ends at `π`
(F l.1189–1195, 1272–1275). -/
theorem exists_outgoing (v : SourceVertex L p) :
    ∃ e : CutInterval L p, initialVertex L p v.val.1 e = v := by
  by_cases h : Complex.arg v.val.2 < Real.pi
  · obtain ⟨e, he⟩ := exists_cutInterval_start L p v.property h
    exact ⟨e, Subtype.ext (Sigma.ext rfl (heq_of_eq
      ((congrArg Circle.exp he).trans (Circle.exp_arg v.val.2))))⟩
  · have ha : Complex.arg v.val.2 = Real.pi :=
      le_antisymm (Complex.arg_le_pi _) (not_lt.mp h)
    obtain ⟨e, he⟩ := exists_cutInterval_start L p (distinguished_mem_cutAngles L p).1
      (show -Real.pi < Real.pi by linarith [Real.pi_pos])
    exact ⟨e, Subtype.ext (Sigma.ext rfl (heq_of_eq ((congrArg Circle.exp he).trans
      (exp_neg_pi_eq_exp_pi.trans ((congrArg Circle.exp ha).symm.trans
        (Circle.exp_arg v.val.2))))))⟩

/-- Every source vertex has exactly one outgoing arc. Uniqueness uses a
half-open angular period, so the argument cut introduces no extra edge
(F l.1189–1195, 1272–1275). -/
theorem exists_unique_outgoing (v : SourceVertex L p) :
    ∃! e : CutInterval L p, initialVertex L p v.val.1 e = v := by
  obtain ⟨e, he⟩ := exists_outgoing L p v
  refine ⟨e, he, ?_⟩
  intro f hf
  have hexp : Circle.exp f.lower = Circle.exp e.lower :=
    congrArg (fun x : SourceVertex L p => x.val.2) (hf.trans he.symm)
  exact CutInterval.eq_of_lower_eq
    ((Circle.exp_injOn_Ico (a := -Real.pi) (b := Real.pi) (by linarith))
      ⟨(cutAngles_subset L p f.property.1).1,
        f.lower_lt_upper.trans_le (cutAngles_subset L p f.property.2.1).2⟩
      ⟨(cutAngles_subset L p e.property.1).1,
        e.lower_lt_upper.trans_le (cutAngles_subset L p e.property.2.1).2⟩ hexp)

/-- The two sheets of a physical crossing are distinct source vertices at
the same actual planar vertex (F l.1189–1195, 1272–1275). -/
theorem crossing_vertices (c : Crossing L p) :
    overVertex L p c ≠ underVertex L p c ∧
      projectedPoint L p (overVertex L p c).val =
        projectedPoint L p (underVertex L p c).val :=
  ⟨fun h => over_ne_under c (congrArg Subtype.val h), projected_over_eq_under c⟩

/-- The full vertex fiber of each physical crossing consists of precisely
its original two labelled sheets. No other cut vertex can occur there
(F l.1189–1195, 1272–1275). -/
theorem crossing_vertex_fiber (c : Crossing L p) (v : SourceVertex L p) :
    projectedPoint L p v.val = projectedPoint L p (overSheet c) ↔
      v = overVertex L p c ∨ v = underVertex L p c := by
  constructor
  · intro hv
    exact (no_third_sheet L p (over_ne_under c) (projected_over_eq_under c).symm hv).imp
      Subtype.ext Subtype.ext
  · rintro (rfl | rfl)
    · rfl
    · exact (projected_over_eq_under c).symm

/-- If another source point projects onto a closed arc, their meeting
occurs at an endpoint of that arc. Its open interior has no other strand
(F l.1189–1195, 1272–1275). -/
theorem closedArc_eq_endpoint_of_projected_eq
    (i : Fin (SphericalLinkCircles.count L)) (e : CutInterval L p)
    (t : Icc e.lower e.upper) (y : Parameter L)
    (hne : y ≠ ⟨i, Circle.exp t⟩)
    (hy : projectedPoint L p y = projectedPoint L p ⟨i, Circle.exp t⟩) :
    t.val = e.lower ∨ t.val = e.upper := by
  by_contra h
  have hn := not_or.mp h
  have hi : t.val ∈ Ioo e.lower e.upper :=
    ⟨lt_of_le_of_ne t.property.1 (Ne.symm hn.1), lt_of_le_of_ne t.property.2 hn.2⟩
  exact hne (CutInterval.isRegularArcPoint i hi y
    (congrArg Complex.equivRealProdCLM.symm hy))

/-- Shrinking an actual projection neighborhood preserves its whole-link
one-arc or two-branch model (F l.1189–1195, 1272–1275). -/
theorem projectionNeighborhood_mono {x : Parameter L} {r s : ℝ}
    (hr : IsProjectionNeighborhood L p x r) (hs : 0 < s) (hsr : s ≤ r) :
    IsProjectionNeighborhood L p x s := by
  have hsub := Metric.ball_subset_ball hsr (X := ℝ × ℝ) (x := projectedPoint L p x)
  rcases hr.2 with hreg | ⟨c, hc, hsrc, haxes⟩
  · exact ⟨hs, Or.inl ⟨hreg.1, hsub.trans hreg.2.1,
      fun y hy => hreg.2.2 y (hsub hy)⟩⟩
  · exact ⟨hs, Or.inr ⟨c, hc, hsub.trans hsrc,
      fun y hy => haxes y (hsub hy)⟩⟩

/-- All actual projected vertices admit simultaneous positive model
neighborhoods with pairwise disjoint closed balls. Every ball retains its
full regular-arc or physical-crossing trace (F l.1189–1195, 1272–1275). -/
theorem exists_disjoint_vertex_neighborhoods :
    ∃ r : projectionVertices L p → ℝ,
      (∀ v, IsProjectionNeighborhood L p (vertexRepresentative L p v).val (r v)) ∧
      Pairwise (fun v w => Disjoint
        (Metric.closedBall v.val (r v)) (Metric.closedBall w.val (r w))) := by
  obtain ⟨U, hU, hdisj⟩ := (finite_projectionVertices L p).t2_separation
  have hlocal (v : projectionVertices L p) : ∃ s : ℝ, 0 < s ∧
      IsProjectionNeighborhood L p (vertexRepresentative L p v).val s ∧
        Metric.closedBall v.val s ⊆ U v.val := by
    obtain ⟨a, ha⟩ := exists_projectionNeighborhood L p (vertexRepresentative L p v).val
    obtain ⟨b, hb, hball⟩ := Metric.mem_nhds_iff.mp ((hU v.val).2.mem_nhds (hU v.val).1)
    exact ⟨min a (b / 2), lt_min ha.1 (half_pos hb),
      projectionNeighborhood_mono L p ha (lt_min ha.1 (half_pos hb)) (min_le_left _ _),
      (Metric.closedBall_subset_ball
        ((min_le_right a (b / 2)).trans_lt (half_lt_self hb))).trans hball⟩
  choose r hr using hlocal
  exact ⟨r, fun v => (hr v).2.1, fun v w hvw =>
    (hdisj v.property w.property (fun h => hvw (Subtype.ext h))).mono
      (hr v).2.2 (hr w).2.2⟩

end ExoticS4.Movie.SmoothSphericalCrossings
