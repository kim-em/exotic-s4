/- Winding indices of the actual planar link complement (F l.1189–1195). -/
module

public import ExoticS4.Lib.Movie.SmoothCrossingSigns
public import TauCeti.Topology.Circle.FreeLoop
public import TauCeti.Topology.Circle.Normalize

/-!
# Region indices for the regular projected link

Sum the degrees of the directions from a point to the positively parametrized
component circles. Reduction modulo two is the candidate checkerboard coloring.
It is constructed on the entire actual complement and is constant on every
connected region. The local jump across a regular arc, and the subsequent
translation to the existing algebraic `Diagram`, are separate statements.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.SmoothSphericalCrossings

open Set Function TauCeti
open scoped ContDiff Manifold Topology

variable (L : FramedLink) (p : LinkPole L)

/-- The actual projected point in the standard oriented complex plane
(F l.1189–1195). -/
def complexPoint (x : Parameter L) : ℂ :=
  Complex.equivRealProdCLM.symm (projectedPoint L p x)

/-- Every original projected component is continuous in complex coordinates
(F l.1189–1195). -/
theorem continuous_complexPoint (i : Fin (SphericalLinkCircles.count L)) :
    Continuous (fun z : Circle => complexPoint L p ⟨i, z⟩) :=
  Complex.equivRealProdCLM.symm.continuous.comp (contMDiff_projectedPoint L p i).continuous

/-- The complement of the full actual regular projection, including all
components and both sheets at each crossing (F l.1189–1195). -/
abbrev ProjectionComplement := {y : ℂ // ∀ x : Parameter L, complexPoint L p x ≠ y}

/-- Joint directions from a point of the complement to one actual component.
Avoidance follows from membership in the complement (F l.1189–1195). -/
def componentDirections (i : Fin (SphericalLinkCircles.count L)) :
    C(ProjectionComplement L p × Circle, Circle) :=
  (⟨fun q => complexPoint L p ⟨i, q.2⟩ - q.1.val,
    ((continuous_complexPoint L p i).comp continuous_snd).sub
      (continuous_subtypeVal.comp continuous_fst)⟩ :
        C(ProjectionComplement L p × Circle, ℂ)).normalizeToCircle
          (fun q => sub_ne_zero.mpr (q.1.property ⟨i, q.2⟩))

/-- The integral index of a point of the complement, summing all original
oriented component circles (F l.1189–1195). -/
def regionIndex (y : ProjectionComplement L p) : ℤ :=
  ∑ i, ((componentDirections L p i).curry y).circleDegree

/-- The index is continuous with values in the discrete integers. This uses
the degree of the actual circle maps, not a supplied region decomposition
(F l.1189–1195). -/
theorem continuous_regionIndex : Continuous (regionIndex L p) := by
  have hc (i : Fin (SphericalLinkCircles.count L)) :
      Continuous (fun y => ((componentDirections L p i).curry y).circleDegree) :=
    ContinuousMap.continuous_circleDegree.comp (componentDirections L p i).curry.continuous
  unfold regionIndex
  fun_prop

/-- The integral winding index is locally constant throughout the actual
complement (F l.1189–1195). -/
theorem isLocallyConstant_regionIndex : IsLocallyConstant (regionIndex L p) :=
  (IsLocallyConstant.iff_continuous _).mpr (continuous_regionIndex L p)

/-- Parity of the total winding index; the exterior color will be zero
(F l.1189–1195). -/
def regionParity (y : ProjectionComplement L p) : ZMod 2 := regionIndex L p y

/-- Winding parity is locally constant on the actual complement
(F l.1189–1195). -/
theorem isLocallyConstant_regionParity : IsLocallyConstant (regionParity L p) :=
  (isLocallyConstant_regionIndex L p).comp (fun n : ℤ => (n : ZMod 2))

/-- Every connected region has one integral index (F l.1189–1195). -/
theorem regionIndex_eq_of_mem_connectedComponent {y z : ProjectionComplement L p}
    (hz : z ∈ connectedComponent y) : regionIndex L p z = regionIndex L p y :=
  (isLocallyConstant_regionIndex L p).apply_eq_of_isPreconnected
    isPreconnected_connectedComponent hz mem_connectedComponent

/-- Consequently winding parity is constant on each connected region of
the actual projected link complement (F l.1189–1195). -/
theorem regionParity_eq_of_mem_connectedComponent {y z : ProjectionComplement L p}
    (hz : z ∈ connectedComponent y) : regionParity L p z = regionParity L p y :=
  congrArg (fun n : ℤ => (n : ZMod 2)) (regionIndex_eq_of_mem_connectedComponent L p hz)

/-- Each component has index zero at a point beyond its entire trace.
The proof compares its actual direction loop with the constant direction
of the negative basepoint (F l.1189–1195). -/
theorem componentIndex_zero_of_norm_lt (i : Fin (SphericalLinkCircles.count L))
    (y : ProjectionComplement L p)
    (h : ∀ z, ‖complexPoint L p ⟨i, z⟩‖ < ‖y.val‖) :
    ((componentDirections L p i).curry y).circleDegree = 0 := by
  have hy : -y.val ≠ 0 := neg_ne_zero.mpr (norm_pos_iff.mp
    ((norm_nonneg _).trans_lt (h 1)))
  let c := (ContinuousMap.const Circle (-y.val)).normalizeToCircle (fun _ => hy) 1
  have hd := Circle.degree_eq_of_norm_sub_lt
    ((componentDirections L p i).curry y).toBasedLoop (Path.refl c)
    (z := fun t => complexPoint L p ⟨i, unitToCircle t⟩ - y.val)
    (w := fun _ => -y.val)
    (fun t => by
      rw [ContinuousMap.toBasedLoop_apply, ContinuousMap.curry_apply]
      exact ContinuousMap.coe_normalizeToCircle_apply _ _ _)
    (fun t => by
      rw [Path.refl_apply]
      dsimp only [c]
      simpa only [ContinuousMap.const_apply, norm_neg] using
        ContinuousMap.coe_normalizeToCircle_apply (ContinuousMap.const Circle (-y.val))
          (fun _ => hy) (1 : Circle))
    (fun t => by simpa only [sub_neg_eq_add, sub_add_cancel, norm_neg] using h (unitToCircle t))
  simpa only [Circle.degree_toBasedLoop, Circle.degree_refl] using hd

/-- The whole winding index vanishes outside any disk containing the
actual projected link (F l.1189–1195). -/
theorem regionIndex_zero_of_norm_lt (y : ProjectionComplement L p)
    (h : ∀ x, ‖complexPoint L p x‖ < ‖y.val‖) : regionIndex L p y = 0 :=
  Finset.sum_eq_zero fun i _ => componentIndex_zero_of_norm_lt L p i y (fun z => h ⟨i, z⟩)

/-- There is a single radius beyond which every point belongs to the
actual complement and has index and winding parity zero. Compactness of the
entire original circle family gives the radius (F l.1189–1195). -/
theorem exists_exterior_radius : ∃ r : ℝ, 0 < r ∧ ∀ y : ℂ, r < ‖y‖ →
    ∃ hy : ∀ x : Parameter L, complexPoint L p x ≠ y,
      regionIndex L p ⟨y, hy⟩ = 0 ∧ regionParity L p ⟨y, hy⟩ = 0 := by
  have hc : Continuous (complexPoint L p) := continuous_sigma fun i => continuous_complexPoint L p i
  obtain ⟨r, hr⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max r 0 + 1, by positivity, fun y hy => ?_⟩
  have hlt (x : Parameter L) : ‖complexPoint L p x‖ < ‖y‖ :=
    (hr x (mem_univ x)).trans_lt ((by linarith [le_max_left r 0] : r < max r 0 + 1).trans hy)
  have havoid (x : Parameter L) : complexPoint L p x ≠ y :=
    fun heq => (hlt x).ne (congrArg norm heq)
  refine ⟨havoid, regionIndex_zero_of_norm_lt L p ⟨y, havoid⟩ hlt, ?_⟩
  simp only [regionParity, regionIndex_zero_of_norm_lt L p ⟨y, havoid⟩ hlt, Int.cast_zero]

end ExoticS4.Movie.SmoothSphericalCrossings
