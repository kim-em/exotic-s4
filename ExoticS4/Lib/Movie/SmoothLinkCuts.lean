/- Finite cuts of the actual smooth link projection (F l.1189–1195, 1272–1275). -/
module

public import ExoticS4.Lib.Movie.SmoothArcCoordinates
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Atoms.Finite

/-!
# Finite regular arcs of the actual projection

Cut each original positive component circle at the arguments of all physical
crossing sheets and at `-π`, `0`, `π`. The extra cuts retain components without
crossings and separate the two lifts of the argument cut. Consecutive cuts
bound actual smooth spatial arcs. Their projected interiors are regular and
pairwise disjoint. This is a source subdivision; planar disk boundaries and
their cyclic checkerboard orders are still needed for a diagram expression.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.SmoothSphericalCrossings

open Set Function TauCeti Topology
open scoped ContDiff Manifold Topology

variable (L : FramedLink) (p : LinkPole L)

/-- All crossing-sheet arguments, including those of other components, give
one common finite angular subdivision (F l.1189–1195, 1272–1275). -/
def cutAngles : Finset ℝ :=
  {-Real.pi, 0, Real.pi} ∪
    ((finite_range (fun c : Crossing L p => Complex.arg (overSheet c).2)).union
      (finite_range (fun c : Crossing L p => Complex.arg (underSheet c).2))).toFinset

/-- The argument cut and the midpoint are included even when there are no
crossings (F l.1189–1195). -/
theorem distinguished_mem_cutAngles :
    -Real.pi ∈ cutAngles L p ∧ 0 ∈ cutAngles L p ∧ Real.pi ∈ cutAngles L p := by
  simp [cutAngles]

/-- Every actual over and under sheet is a cut in the finite subdivision
(F l.1189–1195, 1272–1275). -/
theorem crossing_args_mem_cutAngles (c : Crossing L p) :
    Complex.arg (overSheet c).2 ∈ cutAngles L p ∧
      Complex.arg (underSheet c).2 ∈ cutAngles L p := by
  simp only [cutAngles, Finset.mem_union, Set.Finite.mem_toFinset, mem_union, mem_range]
  exact ⟨Or.inr (Or.inl ⟨c, rfl⟩), Or.inr (Or.inr ⟨c, rfl⟩)⟩

/-- All selected cuts lie in the same closed angular period
(F l.1189–1195). -/
theorem cutAngles_subset : (cutAngles L p : Set ℝ) ⊆ Icc (-Real.pi) Real.pi := by
  intro t ht
  simp only [cutAngles, Finset.mem_coe, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton, Set.Finite.mem_toFinset, mem_union, mem_range] at ht
  rcases ht with (rfl | rfl | rfl) | (⟨c, rfl⟩ | ⟨c, rfl⟩)
  all_goals exact ⟨by first | linarith [Real.pi_pos] | exact (Complex.neg_pi_lt_arg _).le,
    by first | linarith [Real.pi_pos] | exact Complex.arg_le_pi _⟩

/-- Consecutive distinct cuts, in the positive angular order of the
original components (F l.1189–1195, 1272–1275). -/
def CutInterval := {q : ℝ × ℝ // q.1 ∈ cutAngles L p ∧ q.2 ∈ cutAngles L p ∧
  q.1 < q.2 ∧ ∀ t ∈ cutAngles L p, t ∉ Ioo q.1 q.2}

/-- Only finitely many consecutive cut intervals occur (F l.1189–1195). -/
instance : Finite (CutInterval L p) :=
  Finite.of_injective (fun e : CutInterval L p =>
    ((⟨e.val.1, e.property.1⟩, ⟨e.val.2, e.property.2.1⟩) :
      ↥(cutAngles L p) × ↥(cutAngles L p))) (by
    intro a b h
    exact Subtype.ext (Prod.ext (congrArg (fun q => q.1.val) h)
      (congrArg (fun q => q.2.val) h)))

namespace CutInterval

variable {L p} (e : CutInterval L p)

/-- The initial and final positive angular parameters of this arc
(F l.1189–1195). -/
def lower : ℝ := e.val.1

/-- The final positive angular parameter, before identifying `-π` with `π`
(F l.1189–1195). -/
def upper : ℝ := e.val.2

/-- Consecutive cuts have strictly positive angular length
(F l.1189–1195). -/
theorem lower_lt_upper : e.lower < e.upper := e.property.2.2.1

/-- No selected cut lies in the interior of a consecutive interval
(F l.1189–1195). -/
theorem notMem_cutAngles {t : ℝ} (ht : t ∈ Ioo e.lower e.upper) :
    t ∉ cutAngles L p := fun hc => e.property.2.2.2 t hc ht

/-- The full closed interval is contained in the fixed angular period
(F l.1189–1195). -/
theorem Icc_subset : Icc e.lower e.upper ⊆ Icc (-Real.pi) Real.pi := by
  exact fun _ ht => ⟨(cutAngles_subset L p e.property.1).1.trans ht.1,
    ht.2.trans (cutAngles_subset L p e.property.2.1).2⟩

/-- The midpoint cut keeps every closed arc shorter than a full period.
Thus the argument cut never identifies the two ends of one arc
(F l.1189–1195). -/
theorem length_lt_period : e.upper - e.lower < 2 * Real.pi := by
  have ha : -Real.pi ≤ e.lower := (cutAngles_subset L p e.property.1).1
  have hb : e.upper ≤ Real.pi := (cutAngles_subset L p e.property.2.1).2
  have hz := e.property.2.2.2 0 (distinguished_mem_cutAngles L p).2.1
  change ¬(e.lower < 0 ∧ 0 < e.upper) at hz
  by_cases h : e.lower < 0
  · have hn : e.upper ≤ 0 := not_lt.mp (fun hp => hz ⟨h, hp⟩)
    linarith only [ha, hn, Real.pi_pos]
  · linarith only [hb, not_lt.mp h, Real.pi_pos]

/-- The angular parametrization is injective on the full closed arc,
including its two distinct source endpoints (F l.1189–1195). -/
theorem exp_injOn : InjOn Circle.exp (Icc e.lower e.upper) :=
  Circle.exp_injOn_Icc e.length_lt_period

end CutInterval

namespace CutInterval

variable {L p} {e f : CutInterval L p}

/-- A non-cut parameter belongs to exactly one open interval. Thus the
positive cyclic source order is not an arbitrary permutation of ends
(F l.1189–1195, 1272–1275). -/
theorem eq_of_mem_Ioo {t : ℝ} (he : t ∈ Ioo e.lower e.upper)
    (hf : t ∈ Ioo f.lower f.upper) : e = f := by
  have hlo : e.lower = f.lower := le_antisymm
    (le_of_not_gt fun h => f.notMem_cutAngles ⟨h, he.1.trans hf.2⟩ e.property.1)
    (le_of_not_gt fun h => e.notMem_cutAngles ⟨h, hf.1.trans he.2⟩ f.property.1)
  have hhi : e.upper = f.upper := le_antisymm
    (le_of_not_gt fun h => e.notMem_cutAngles ⟨he.1.trans hf.2, h⟩ f.property.2.1)
    (le_of_not_gt fun h => f.notMem_cutAngles ⟨hf.1.trans he.2, h⟩ e.property.2.1)
  exact Subtype.ext (Prod.ext hlo hhi)

/-- Interior angular parameters are the principal arguments of their
actual circle points, even for intervals adjacent to the argument cut
(F l.1189–1195). -/
theorem arg_exp {t : ℝ} (ht : t ∈ Ioo e.lower e.upper) :
    Complex.arg (Circle.exp t) = t :=
  Circle.arg_exp ((cutAngles_subset L p e.property.1).1.trans_lt ht.1)
    (ht.2.le.trans (cutAngles_subset L p e.property.2.1).2)

/-- Every point in an open arc is regular in the full projected link,
including when its component has self-crossings elsewhere
(F l.1189–1195, 1272–1275). -/
theorem isRegularArcPoint (i : Fin (SphericalLinkCircles.count L))
    {t : ℝ} (ht : t ∈ Ioo e.lower e.upper) :
    IsRegularArcPoint L p ⟨i, Circle.exp t⟩ := by
  have harg (y : Parameter L) (h : (⟨i, Circle.exp t⟩ : Parameter L) = y) :
      t = Complex.arg y.2 := (arg_exp ht).symm.trans
        (congrArg (fun x : Parameter L => Complex.arg x.2) h)
  exact isRegularArcPoint_of_ne_crossing L p fun c =>
    ⟨fun h => e.notMem_cutAngles ht ((harg _ h).symm ▸
      (crossing_args_mem_cutAngles L p c).1),
      fun h => e.notMem_cutAngles ht ((harg _ h).symm ▸
        (crossing_args_mem_cutAngles L p c).2)⟩

end CutInterval

/-- Every non-cut angular parameter lies between consecutive cuts. The
construction uses the largest preceding and smallest following cuts,
so it requires no assumed subdivision (F l.1189–1195, 1272–1275). -/
theorem exists_cutInterval_of_notMem {t : ℝ} (ht : t ∈ Icc (-Real.pi) Real.pi)
    (hnot : t ∉ cutAngles L p) :
    ∃ e : CutInterval L p, t ∈ Ioo e.lower e.upper := by
  let s := (cutAngles L p).filter (· ≤ t)
  let r := (cutAngles L p).filter (t ≤ ·)
  have hs : s.Nonempty := ⟨-Real.pi,
    Finset.mem_filter.mpr ⟨(distinguished_mem_cutAngles L p).1, ht.1⟩⟩
  have hr : r.Nonempty := ⟨Real.pi,
    Finset.mem_filter.mpr ⟨(distinguished_mem_cutAngles L p).2.2, ht.2⟩⟩
  have ha := Finset.mem_filter.mp (s.max'_mem hs)
  have hb := Finset.mem_filter.mp (r.min'_mem hr)
  have hat : s.max' hs < t := lt_of_le_of_ne ha.2 (fun h => hnot (h ▸ ha.1))
  have htb : t < r.min' hr := lt_of_le_of_ne hb.2 (fun h => hnot (h.symm ▸ hb.1))
  have hgap : ∀ u ∈ cutAngles L p, u ∉ Ioo (s.max' hs) (r.min' hr) := by
    intro u hu huh
    by_cases hut : u ≤ t
    · exact (s.le_max' u (Finset.mem_filter.mpr ⟨hu, hut⟩)).not_gt huh.1
    · exact (r.min'_le u (Finset.mem_filter.mpr ⟨hu, (not_le.mp hut).le⟩)).not_gt huh.2
  exact ⟨⟨(s.max' hs, r.min' hr), ha.1, hb.1, hat.trans htb, hgap⟩, hat, htb⟩

/-- Every original component point is either a cut vertex or lies on a
positive open arc of the constructed finite subdivision. In particular
crossingless components are not discarded (F l.1189–1195, 1272–1275). -/
theorem source_coverage (x : Parameter L) :
    Complex.arg x.2 ∈ cutAngles L p ∨
      ∃ e : CutInterval L p, Complex.arg x.2 ∈ Ioo e.lower e.upper := by
  exact or_iff_not_imp_left.mpr (exists_cutInterval_of_notMem L p
    ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩)

namespace CutInterval

variable {L p} {e f : CutInterval L p}

/-- There is a unique next interval after any fixed source cut
(F l.1189–1195, 1272–1275). -/
theorem eq_of_lower_eq (h : e.lower = f.lower) : e = f := by
  have hhi : e.upper = f.upper := le_antisymm
    (le_of_not_gt fun hlt => e.notMem_cutAngles
      ⟨h.symm ▸ f.lower_lt_upper, hlt⟩ f.property.2.1)
    (le_of_not_gt fun hlt => f.notMem_cutAngles
      ⟨h ▸ e.lower_lt_upper, hlt⟩ e.property.2.1)
  exact Subtype.ext (Prod.ext h hhi)

/-- There is a unique preceding interval at any fixed source cut
(F l.1189–1195, 1272–1275). -/
theorem eq_of_upper_eq (h : e.upper = f.upper) : e = f := by
  have hlo : e.lower = f.lower := le_antisymm
    (le_of_not_gt fun hlt => f.notMem_cutAngles
      ⟨hlt, h ▸ e.lower_lt_upper⟩ e.property.1)
    (le_of_not_gt fun hlt => e.notMem_cutAngles
      ⟨hlt, h.symm ▸ f.lower_lt_upper⟩ f.property.1)
  exact Subtype.ext (Prod.ext hlo h)

end CutInterval

/-- Every cut except the last is the initial endpoint of a consecutive
interval. This proves incidence in the actual positive source order
(F l.1189–1195, 1272–1275). -/
theorem exists_cutInterval_start {t : ℝ} (ht : t ∈ cutAngles L p) (htop : t < Real.pi) :
    ∃ e : CutInterval L p, e.lower = t := by
  obtain ⟨u, hu, -⟩ := exists_covBy_le_of_lt
    (a := (⟨t, ht⟩ : ↥(cutAngles L p)))
    (b := (⟨Real.pi, (distinguished_mem_cutAngles L p).2.2⟩ : ↥(cutAngles L p))) htop
  exact ⟨⟨(t, u.val), ht, u.property, hu.lt,
    fun v hv hvv => hu.2 (c := ⟨v, hv⟩) hvv.1 hvv.2⟩, rfl⟩

/-- Every cut except the first is the final endpoint of a consecutive
interval (F l.1189–1195, 1272–1275). -/
theorem exists_cutInterval_end {t : ℝ} (ht : t ∈ cutAngles L p) (hbot : -Real.pi < t) :
    ∃ e : CutInterval L p, e.upper = t := by
  obtain ⟨u, hu, -⟩ := exists_covBy_le_of_gt
    (a := (⟨t, ht⟩ : ↥(cutAngles L p)))
    (b := (⟨-Real.pi, (distinguished_mem_cutAngles L p).1⟩ : ↥(cutAngles L p))) hbot
  exact ⟨⟨(u.val, t), u.property, ht, hu.lt,
    fun v hv hvv => hu.2 (c := ⟨v, hv⟩) hvv.1 hvv.2⟩, rfl⟩

/-- Closed consecutive intervals cover the entire angular period,
including every original crossing sheet and the argument cut
(F l.1189–1195, 1272–1275). -/
theorem closed_cutInterval_coverage {t : ℝ} (ht : t ∈ Icc (-Real.pi) Real.pi) :
    ∃ e : CutInterval L p, t ∈ Icc e.lower e.upper := by
  by_cases hc : t ∈ cutAngles L p
  · by_cases htop : t < Real.pi
    · obtain ⟨e, he⟩ := exists_cutInterval_start L p hc htop
      exact ⟨e, he ▸ ⟨le_rfl, e.lower_lt_upper.le⟩⟩
    · have hbot : -Real.pi < t := by linarith [Real.pi_pos, not_lt.mp htop]
      obtain ⟨e, he⟩ := exists_cutInterval_end L p hc hbot
      exact ⟨e, he ▸ ⟨e.lower_lt_upper.le, le_rfl⟩⟩
  · exact (exists_cutInterval_of_notMem L p ht hc).imp fun e he => ⟨he.1.le, he.2.le⟩

/-- Original component label, consecutive interval and interior angular
parameter of an actual arc (F l.1189–1195, 1272–1275). -/
def OpenArcParameter := Σ _ : Fin (SphericalLinkCircles.count L),
  Σ e : CutInterval L p, Ioo e.lower e.upper

/-- Place an interior parameter back on its original positive component
circle (F l.1189–1195). -/
def openArcSource (x : OpenArcParameter L p) : Parameter L := ⟨x.1, Circle.exp x.2.2⟩

/-- The projection of all open arcs simultaneously is injective. Distinct
arcs cannot intersect in their interiors, even on different components
(F l.1189–1195, 1272–1275). -/
theorem injective_projected_openArcs :
    Injective (projectedPoint L p ∘ openArcSource L p) := by
  rintro ⟨i, e, ⟨t, ht⟩⟩ ⟨j, f, ⟨u, hu⟩⟩ h
  have hs := CutInterval.isRegularArcPoint i ht ⟨j, Circle.exp u⟩
    (congrArg Complex.equivRealProdCLM.symm h.symm)
  have hi : j = i := congrArg Sigma.fst hs
  have hu_t : u = t := (CutInterval.arg_exp hu).symm.trans
    ((congrArg (fun x : Parameter L => Complex.arg x.2) hs).trans (CutInterval.arg_exp ht))
  cases hi
  cases hu_t
  cases CutInterval.eq_of_mem_Ioo ht hu
  rfl

namespace CutInterval

variable {L p} (e : CutInterval L p)

/-- The actual spatial arc, with both endpoints retained, in the selected
smooth link (F l.1189–1195, 1272–1275). -/
def spatialArc (i : Fin (SphericalLinkCircles.count L))
    (t : Icc e.lower e.upper) : EuclideanSpace ℝ (Fin 3) :=
  point L p ⟨i, Circle.exp t⟩

/-- Each closed spatial arc is embedded. A projected self-loop is allowed
at its endpoints; no planar injectivity at crossing vertices is asserted
(F l.1189–1195, 1272–1275). -/
theorem isClosedEmbedding_spatialArc (i : Fin (SphericalLinkCircles.count L)) :
    IsClosedEmbedding (e.spatialArc i) := by
  exact (((isSmoothEmbedding_component L p i).contMDiff.continuous.comp
    (contMDiff_circleExp (m := ∞)).continuous).comp continuous_subtypeVal).isClosedEmbedding
      (fun a b h => Subtype.ext (e.exp_injOn a.property b.property
        (congrArg Sigma.snd (injective_point L p h))))

end CutInterval

/-- Original component, consecutive interval and closed angular parameter
of an actual spatial arc (F l.1189–1195, 1272–1275). -/
def ClosedArcParameter := Σ _ : Fin (SphericalLinkCircles.count L),
  Σ e : CutInterval L p, Icc e.lower e.upper

/-- The closed arcs use the same original positive circle parameters as
the selected smooth link (F l.1189–1195). -/
def closedArcSource (x : ClosedArcParameter L p) : Parameter L := ⟨x.1, Circle.exp x.2.2⟩

/-- The actual closed arcs cover every original component circle, with no
exception at a crossing or on a crossingless component
(F l.1189–1195, 1272–1275). -/
theorem surjective_closedArcSource : Surjective (closedArcSource L p) := by
  intro x
  obtain ⟨e, he⟩ := closed_cutInterval_coverage L p
    ⟨(Complex.neg_pi_lt_arg x.2).le, Complex.arg_le_pi x.2⟩
  exact ⟨⟨x.1, e, ⟨Complex.arg x.2, he⟩⟩,
    by simp only [closedArcSource, Circle.exp_arg, Sigma.eta]⟩

/-- The union of the finitely many embedded closed spatial arcs is exactly
the whole selected smooth link (F l.1189–1195, 1272–1275). -/
theorem range_spatialArcs :
    (⋃ (i : Fin (SphericalLinkCircles.count L)) (e : CutInterval L p),
      range (e.spatialArc i)) = range (point L p) := by
  ext y
  simp only [mem_iUnion, mem_range]
  constructor
  · rintro ⟨i, e, t, ht⟩
    exact ⟨⟨i, Circle.exp t⟩, ht⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨⟨i, e, t⟩, h⟩ := surjective_closedArcSource L p x
    exact ⟨i, e, t, congrArg (point L p) h⟩

end ExoticS4.Movie.SmoothSphericalCrossings
