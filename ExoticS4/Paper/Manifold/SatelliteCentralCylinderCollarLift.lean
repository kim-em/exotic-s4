import ExoticS4.Paper.Manifold.SatellitePeriodicSmoothingCylinderDescent

/-!
# Real lifts of smooth central-fixing cylinder collars

Lift the displacement of the output angle from the input angle, using the
principal argument of their quotient. This quotient is one on the central
circle, so compactness supplies a uniform strip where its real part is
positive. Local smooth inversion of the cylinder projection then gives
joint smoothness of the lift (X, lines 652–656 and 864–883).
-/

open TauCeti Set Filter Topology Manifold
open scoped ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.SignedDepth

private abbrev Cylinder := Circle × ℝ
private abbrev CylinderModel := (𝓡 1).prod 𝓘(ℝ)
private abbrev Plane := 𝓘(ℝ, ℝ × ℝ)

open private cylinderProjection_translate
  from ExoticS4.Paper.Manifold.SatellitePeriodicSmoothingCylinderDescent

private def relativePhase (K : Cylinder → Cylinder) (q : Cylinder) : Circle :=
  (K q).1 * q.1⁻¹

private theorem relativePhase_continuousAt {K : Cylinder → Cylinder} {q : Cylinder}
    (hK : ContinuousAt K q) :
    ContinuousAt (fun z ↦ (relativePhase K z : ℂ)) q :=
  continuous_subtypeVal.continuousAt.comp (hK.fst.mul continuous_fst.continuousAt.inv)

/-- The lifted angle is the original lift plus the principal argument of
the relative phase, in turns. The signed depth is the actual output depth
(X, lines 652–656 and 864–883). -/
def centralCylinderCollarLift (K : Cylinder → Cylinder) (p : ℝ × ℝ) : ℝ × ℝ :=
  let q := cylinderProjection p
  (p.1 + (relativePhase K q : ℂ).arg / (2 * Real.pi), (K q).2)

/-- The explicit lift projects exactly to the given cylinder map
(X, lines 652–656 and 864–883). -/
theorem centralCylinderCollarLift_projection (K : Cylinder → Cylinder) (p : ℝ × ℝ) :
    cylinderProjection (centralCylinderCollarLift K p) = K (cylinderProjection p) := by
  let q := cylinderProjection p
  let w := relativePhase K q
  refine Prod.ext ?_ rfl
  change Circle.exp (2 * Real.pi * (p.1 + (w : ℂ).arg / (2 * Real.pi))) = (K q).1
  have hc : (2 * Real.pi) ≠ 0 := by positivity
  rw [mul_add, mul_div_cancel₀ _ hc, Circle.exp_add, Circle.exp_arg]
  change q.1 * ((K q).1 * q.1⁻¹) = (K q).1
  simp

private theorem centralCylinderCollarLift_deck (K : Cylinder → Cylinder) (x t : ℝ) :
    centralCylinderCollarLift K (x + 1, t) = centralCylinderCollarLift K (x, t) + (1, 0) := by
  have he : cylinderProjection (x + 1, t) = cylinderProjection (x, t) := by
    simpa using cylinderProjection_translate (x, t) (1 : ℤ)
  simp only [centralCylinderCollarLift, he, Prod.mk_add_mk, add_zero]
  exact Prod.ext (by ring) rfl

private theorem centralCylinderCollarLift_center {K : Cylinder → Cylinder}
    (hcenter : ∀ w : Circle, K (w, 0) = (w, 0)) (x : ℝ) :
    centralCylinderCollarLift K (x, 0) = (x, 0) := by
  let w := Circle.exp (2 * Real.pi * x)
  change (x + (relativePhase K (w, 0) : ℂ).arg / (2 * Real.pi), (K (w, 0)).2) = _
  simp [relativePhase, hcenter w]

private theorem centralCylinderCollarLift_local {K : Cylinder → Cylinder} (p : ℝ × ℝ)
    (hK : IsLocalDiffeomorphAt CylinderModel CylinderModel ∞ K (cylinderProjection p))
    (hpos : 0 < (relativePhase K (cylinderProjection p) : ℂ).re) :
    IsLocalDiffeomorphAt Plane Plane ∞ (centralCylinderCollarLift K) p := by
  have hproj := (cylinderProjection_local p).contMDiffAt.continuousAt
  have hcont := hK.contMDiffAt.continuousAt
  have hrel : ContinuousAt (fun z ↦ (relativePhase K (cylinderProjection z) : ℂ)) p :=
    (relativePhase_continuousAt hcont).comp hproj
  have ha : ContinuousAt Complex.arg (relativePhase K (cylinderProjection p) : ℂ) :=
    Complex.continuousAt_arg (Or.inl hpos)
  have harg : ContinuousAt (fun z ↦ (relativePhase K (cylinderProjection z) : ℂ).arg) p :=
    ha.comp' (f := fun z : ℝ × ℝ ↦ (relativePhase K (cylinderProjection z) : ℂ)) hrel
  have hF : ContinuousAt (centralCylinderCollarLift K) p :=
    (continuous_fst.continuousAt.add (harg.div_const (2 * Real.pi))).prodMk
      (hcont.comp hproj).snd
  have he : cylinderProjection ∘ centralCylinderCollarLift K = K ∘ cylinderProjection :=
    funext (centralCylinderCollarLift_projection K)
  have hc : IsLocalDiffeomorphAt Plane CylinderModel ∞
      (cylinderProjection ∘ centralCylinderCollarLift K) p :=
    he.symm ▸ (cylinderProjection_local p).comp (hg := hK)
  exact IsLocalDiffeomorphAt.of_comp_left (f := cylinderProjection) hc
    (cylinderProjection_local (centralCylinderCollarLift K p)) hF

private theorem centralCylinderCollarLift_normal_pos {K : Cylinder → Cylinder} (x : ℝ)
    (hd : DifferentiableAt ℝ (centralCylinderCollarLift K) (x, 0))
    (hpos : ∀ w : Circle, 0 < deriv (fun t : ℝ ↦ (K (w, t)).2) 0) :
    0 < ((fderiv ℝ (centralCylinderCollarLift K) (x, 0)) (0, 1)).2 := by
  let w := Circle.exp (2 * Real.pi * x)
  have hline : HasDerivAt (fun t : ℝ ↦ (x, t)) ((0, 1) : ℝ × ℝ) 0 :=
    (hasDerivAt_const (0 : ℝ) x).prodMk (hasDerivAt_id 0)
  have hcomp := hd.hasFDerivAt.comp_hasDerivAt 0 hline
  have hdepth := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hcomp
  change HasDerivAt (fun t : ℝ ↦ (K (w, t)).2)
    ((fderiv ℝ (centralCylinderCollarLift K) (x, 0)) (0, 1)).2 0 at hdepth
  rw [← hdepth.deriv]
  exact hpos w

/-- A smooth local cylinder collar fixing the central circle pointwise and
increasing signed depth there has a regular real lift on a uniform strip.
The strip can be arbitrarily thin and the descended lift agrees exactly
with the original map there (X, lines 652–656 and 864–883). -/
theorem exists_regularLift_of_centralCylinderCollar {K : Cylinder → Cylinder}
    (hK : ∀ w : Circle, IsLocalDiffeomorphAt CylinderModel CylinderModel ∞ K (w, 0))
    (hcenter : ∀ w : Circle, K (w, 0) = (w, 0))
    (hpos : ∀ w : Circle, 0 < deriv (fun t : ℝ ↦ (K (w, t)).2) 0)
    {R : ℝ} (hR : 0 < R) :
    ∃ r : ℝ, 0 < r ∧ r < R ∧
      RegularLift (Ioo (-r) r) (centralCylinderCollarLift K) ∧
      EqOn (cylinderDescent (centralCylinderCollarLift K)) K (Prod.snd ⁻¹' Ioo (-r) r) := by
  let V : Set Cylinder := {q | IsLocalDiffeomorphAt CylinderModel CylinderModel ∞ K q ∧
    0 < (relativePhase K q : ℂ).re}
  have hzero : (univ : Set Circle) ×ˢ ({0} : Set ℝ) ⊆ interior V := by
    rintro ⟨w, t⟩ ⟨_, ht⟩
    have ht' : t = 0 := Set.mem_singleton_iff.mp ht
    subst t
    have hc := (hK w).contMDiffAt.continuousAt
    have hr := Complex.continuous_re.continuousAt.comp (relativePhase_continuousAt hc)
    have hpos' : 0 < (relativePhase K (w, 0) : ℂ).re := by
      simp [relativePhase, hcenter w]
    apply mem_interior_iff_mem_nhds.mpr
    exact (hK w).eventually.and (hr.eventually (lt_mem_nhds hpos'))
  obtain ⟨U, J, _, hJ, hU, h0J, hUJ⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton isOpen_interior hzero
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hJ (0 : ℝ) (h0J (by simp))
  let r := min (δ / 2) (R / 2)
  have hr : 0 < r := lt_min (half_pos hδ) (half_pos hR)
  have hrR : r < R := (min_le_right _ _).trans_lt (half_lt_self hR)
  have hband (q : Cylinder) (hq : q.2 ∈ Ioo (-r) r) : q ∈ V := by
    apply interior_subset
    apply hUJ
    refine ⟨hU (mem_univ _), hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact (abs_lt.mpr hq).trans ((min_le_left _ _).trans_lt (half_lt_self hδ))
  have hl (p : ℝ × ℝ) (hp : p.2 ∈ Ioo (-r) r) :
      IsLocalDiffeomorphAt Plane Plane ∞ (centralCylinderCollarLift K) p := by
    obtain ⟨hl, hp'⟩ := hband (cylinderProjection p) hp
    exact centralCylinderCollarLift_local p hl hp'
  refine ⟨r, hr, hrR, ⟨?_, fun x t _ ↦ centralCylinderCollarLift_deck K x t,
    centralCylinderCollarLift_center hcenter, ?_⟩, ?_⟩
  · intro p hp
    exact (hl p hp).contMDiffAt.contDiffAt.contDiffWithinAt
  · intro x
    have hx : (0 : ℝ) ∈ Ioo (-r) r := ⟨neg_lt_zero.mpr hr, hr⟩
    exact centralCylinderCollarLift_normal_pos x
      (((hl (x, 0) hx).contMDiffAt.contDiffAt).differentiableAt (by simp)) hpos
  · exact cylinderDescent_eqOn (fun p _ ↦ (centralCylinderCollarLift_projection K p).symm)

end ExoticS4.KnotBar.SignedDepth
